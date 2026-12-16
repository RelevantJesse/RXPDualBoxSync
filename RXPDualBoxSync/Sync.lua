-- RXP DualBox Sync :: Sync.lua (v1.2.5)
-- Update-safe dual-box sync HUD for RestedXP on WoW Forever (Interface 16001)
-- Features:
--   1. Shared-Guide Quest Intersection (only syncs quests present in BOTH partners' compiled guides — auto-ignores race/class exclusives like Orc/Troll vs Tauren!)
--   2. Future-Step Guard (never flags a quest as "Missing" if its .accept step hasn't been reached yet in the guide!)
--   3. Syncs completed guide quest IDs so already-finished quests never trigger false "Missing" alerts
--   4. Race & Class-Invariant Sync (GUID self-filter + monotonic relStepId mapping + 1-click [Ign])
--   5. Zygor-style Magnetic Hold (Soft visual banner or optional Hard step-hold toggle) with 2.5s grace
--   6. Zero-spam delta comms + XP Parity Delta & Forever Buff Watch (Well Fed / Sleeping Bag)

local ADDON_NAME = ...
if _G.RXPDualBoxSync then return end
local PREFIX = "RXPDBS1"
local MAX_CHUNK = 195
local SYNC_DEBOUNCE = 0.40
local KEEPALIVE_INTERVAL = 6.0
local PEER_TIMEOUT = 40.0
local TRANSITION_GRACE = 2.5
local HUB_STEP_GRACE = 6.0
local SOUND_COOLDOWN = 12.0

local Sync = {}
_G.RXPDualBoxSync = Sync

local defaults = {
  enabled = true,
  guideOnly = true,       -- ONLY sync quests belonging to the currently loaded RXP guide!
  magneticHard = false,
  soundEnabled = false,   -- Silent visual HUD by default (1-click toggle if audio wanted)
  arrowTint = true,       -- Tint RXP waypoint arrow RED (HOLD / wait for buddy) or GREEN (GO / catch up)
  docked = true,
  detailsOpen = false,
  manualPartner = nil,
  ignoredQuests = {},
  pos = { point = "TOP", relativePoint = "TOP", x = 0, y = -120 },
}

local db
local rxpAddon = nil
local origSetStep = nil
local magneticBypassUntil = 0
local lastSoundAt = 0
local alertedKeys = {}
local pendingSince = {}
local syncPending = false
local lastSentPayload = ""
local lastSentSig = ""
local lastObservedStep = 0
local lastObservedGuide = ""
local lastAutoPingAt = 0
local nextMsgId = 0
local chunkBuffers = {}

-- Cached set of quest IDs + earliest .accept step + relStepId/stepSig maps for the active RXP guide
local cachedGuideName = nil
local cachedGuideId = 0
local cachedGuideQuests = {}      -- [qid] = true (all quests in OUR compiled guide)
local cachedQuestAcceptStep = {}  -- [qid] = earliest local step index with .accept qid (0 if carried over from prior guide)
local cachedRelIdToIdx = {}       -- [relStepId] = localStepIndex
local cachedIdxToRelId = {}       -- [localStepIndex] = relStepId (monotonically increasing)
local cachedStepSigToIdx = {}     -- [stepSig] = localStepIndex

local localState = {
  guid = "",
  name = "",
  classFile = "",
  level = 1,
  xp = 0,
  xpMax = 1,
  rested = 0,
  group = "",
  guide = "",
  step = 0,
  relStepId = 0,
  stepSig = "",
  stepTotal = 0,
  stepClassOnly = false,
  stepComplete = false,
  stepSummary = "",
  hasWellFed = false,
  hasSleepBag = false,
  sleepStacks = 0,
  quests = {},
  recentTurnins = {},
  completedGuideQuests = {}, -- [qid] = true (only for quests in cachedGuideQuests)
}

local peerState = nil
local lastPeerTime = 0
local currentIssues = {}
local currentInProgress = {}
local currentStatus = "DISCONNECTED"

local PERSONAL_QUEST_KEYWORDS = {
  "paladin", "warlock", "mage", "warrior", "priest", "rogue", "hunter", "druid", "shaman",
  "voidwalker", "succubus", "felhunter", "infernal", "doomguard", "dreadsteed", "felsteed",
  "verigan", "redemption", "tome of valor", "tome of divinity", "tome of nobility", "charger",
  "camping 101", "mining", "herbalism", "skinning", "alchemy", "blacksmithing",
  "engineering", "leatherworking", "tailoring", "enchanting", "cooking", "first aid", "fishing",
  "artisan ", "expert ", "journeyman ", "master ",
}

local CLASS_NAMES = {
  "Paladin", "Warlock", "Warrior", "Mage", "Priest", "Rogue", "Hunter", "Druid", "Shaman"
}

local SEVERITY_RANK = {
  SYNCED = 0,
  IN_PROGRESS = 1,
  STEP_BEHIND = 2,
  COLLECTION_HOLD = 3,
  MISSED_ACCEPT = 4,
  FORGOTTEN_TURNIN = 5,
  GUIDE_MISMATCH = 6,
}

-- ============================================================================
-- Forever 16001 + Classic API Compatibility Wrappers
-- ============================================================================

local function RegisterPrefix(prefix)
  if C_ChatInfo and C_ChatInfo.RegisterAddonMessagePrefix then
    return C_ChatInfo.RegisterAddonMessagePrefix(prefix)
  elseif RegisterAddonMessagePrefix then
    return RegisterAddonMessagePrefix(prefix)
  end
  return false
end

local function SendAddonMsg(prefix, msg, channel, target)
  if C_ChatInfo and C_ChatInfo.SendAddonMessage then
    return C_ChatInfo.SendAddonMessage(prefix, msg, channel, target)
  elseif SendAddonMessage then
    return SendAddonMessage(prefix, msg, channel, target)
  end
  return false
end

local function IsQuestCompleted(qid)
  if not qid then return false end
  if C_QuestLog and C_QuestLog.IsQuestFlaggedCompleted then
    return C_QuestLog.IsQuestFlaggedCompleted(qid) and true or false
  elseif IsQuestFlaggedCompleted then
    return IsQuestFlaggedCompleted(qid) and true or false
  end
  return false
end

local function GetShortName(fullName)
  if not fullName then return "" end
  return (fullName:match("^([^%-]+)")) or fullName
end

local function GetSelfGUID()
  return (UnitGUID and UnitGUID("player")) or ""
end

local function GetSelfName()
  return GetShortName(UnitName("player") or "")
end

local function GetSelfFullNameForever()
  if UnitNameUnmodified then
    local ok, n, s = pcall(UnitNameUnmodified, "player")
    if ok and n and n ~= "" then
      if s and s ~= "" then
        return n .. " " .. s
      end
      return n
    end
  end
  return GetSelfName()
end

local function IsSelfSender(sender)
  local sShort = GetShortName(sender):lower()
  if sShort == "" then return false end
  local selfShort = GetSelfName():lower()
  if selfShort ~= "" and sShort == selfShort then return true end
  local selfFull = GetSelfFullNameForever():lower()
  if selfFull ~= "" and sShort == selfFull then return true end
  return false
end

local function Sanitize(str)
  if not str then return "" end
  str = tostring(str)
  str = str:gsub("[|\n\r;~^]", " ")
  str = str:gsub("%s+", " ")
  return str:match("^%s*(.-)%s*$") or ""
end

-- If both Forever characters share the same first name (e.g. "Relevant Blaster" & "Relevant Moonras"),
-- display the distinct surname ("Blaster" / "Moonras") so the compact bar never truncates to "Relevant..."!
local function GetDistinctPeerName(peerFullName)
  local p = Sanitize(peerFullName or "Partner")
  local me = Sanitize(localState.name or "")
  local pFirst, pRest = p:match("^(%S+)%s+(.+)$")
  local mFirst = me:match("^(%S+)")
  if pFirst and pRest and mFirst and pFirst:lower() == mFirst:lower() then
    return pRest
  end
  return p
end

local function GetGroupChannel()
  if IsInGroup and LE_PARTY_CATEGORY_INSTANCE and IsInGroup(LE_PARTY_CATEGORY_INSTANCE) then
    return "INSTANCE_CHAT"
  elseif IsInRaid and IsInRaid() then
    return "RAID"
  elseif IsInGroup and IsInGroup() then
    return "PARTY"
  end
  return nil
end

local function GetRXPAddon()
  if rxpAddon then return rxpAddon end
  if LibStub then
    local ace = LibStub("AceAddon-3.0", true)
    if ace then
      local ok, a = pcall(ace.GetAddon, ace, "RXPGuides", true)
      if ok and a then
        rxpAddon = a
        return rxpAddon
      end
    end
  end
  return nil
end

local function FormatXP(n)
  local absn = math.abs(n or 0)
  if absn >= 1000 then
    return string.format("%.1fk", absn / 1000)
  end
  return tostring(math.floor(absn + 0.5))
end

local function IsSingleClassApplies(appliesStr)
  if type(appliesStr) ~= "string" or appliesStr == "" then return false end
  if appliesStr:find("!", 1, true) then return false end
  for _, cls in ipairs(CLASS_NAMES) do
    if appliesStr:find(cls, 1, true) then
      return true
    end
  end
  return false
end

local function ComputeStepSignature(st)
  if not st or not st.elements then return "" end
  local parts = {}
  local seen = {}
  for _, el in ipairs(st.elements) do
    if el and el.tag and el.questId then
      local tok = el.tag .. ":" .. tostring(math.abs(tonumber(el.questId) or 0))
      if not seen[tok] then
        seen[tok] = true
        parts[#parts + 1] = tok
      end
    end
  end
  if #parts > 0 then
    table.sort(parts)
    return table.concat(parts, ",")
  end
  return ""
end

local function RefreshGuideQuestCache()
  local rxp = GetRXPAddon()
  local curGuide = rxp and rxp.currentGuide
  local gName = (curGuide and curGuide.name) or (RXPCData and RXPCData.currentGuideName) or ""
  local gId = (curGuide and tonumber(curGuide.guideId)) or 0
  if gName == cachedGuideName and gId == cachedGuideId and next(cachedRelIdToIdx) ~= nil then
    return cachedGuideQuests
  end

  cachedGuideName = gName
  cachedGuideId = gId
  cachedGuideQuests = {}
  cachedQuestAcceptStep = {}
  cachedRelIdToIdx = {}
  cachedIdxToRelId = {}
  cachedStepSigToIdx = {}

  if curGuide and curGuide.steps then
    for idx, st in ipairs(curGuide.steps) do
      if st then
        local rawId = tonumber(st.stepId) or 0
        local relId = (rawId > 0 and gId > 0 and rawId >= gId) and (rawId - gId) or rawId
        if relId > 0 then
          cachedRelIdToIdx[relId] = idx
          cachedIdxToRelId[idx] = relId
        end
        local sig = ComputeStepSignature(st)
        if sig ~= "" and not cachedStepSigToIdx[sig] then
          cachedStepSigToIdx[sig] = idx
        end
        if not IsSingleClassApplies(st.applies) and st.elements then
          for _, el in ipairs(st.elements) do
            if el and el.questId and not IsSingleClassApplies(el.applies) then
              local qid = math.abs(tonumber(el.questId) or 0)
              if qid > 0 then
                cachedGuideQuests[qid] = true
                if el.tag == "accept" then
                  if not cachedQuestAcceptStep[qid] or idx < cachedQuestAcceptStep[qid] then
                    cachedQuestAcceptStep[qid] = idx
                  end
                end
              end
            end
          end
        end
      end
    end
  end

  return cachedGuideQuests
end

-- Maps a partner's guide-relative source line (relStepId) or stepSig onto OUR compiled guide's step index.
-- Handles race/class-exclusive steps (e.g. << Tauren vs << !Tauren) via monotonic source-line ordering!
local function ResolvePeerLocalStep(peerRelId, peerStepSig, localRelId, localStepIdx, totalSteps)
  if peerRelId and peerRelId > 0 and cachedRelIdToIdx[peerRelId] then
    return cachedRelIdToIdx[peerRelId], true
  end
  if peerStepSig and peerStepSig ~= "" and cachedStepSigToIdx[peerStepSig] then
    return cachedStepSigToIdx[peerStepSig], true
  end
  if not peerRelId or peerRelId <= 0 or not localRelId or localRelId <= 0 or (totalSteps or 0) <= 0 then
    return nil, false
  end

  if peerRelId < localRelId then
    -- Partner is at an earlier source line in the guide (e.g. a race-variant step stripped from our guide).
    -- Find the first local step at or after partner's line; if it equals our current step, we're on the parallel variant (synced!).
    for idx = 1, totalSteps do
      local r = cachedIdxToRelId[idx]
      if r and r >= peerRelId then
        return idx, false
      end
    end
    return localStepIdx, false
  elseif peerRelId > localRelId then
    -- Partner is at a later source line in the guide.
    -- Find the last local step at or before partner's line; if it equals our current step, we're on the parallel variant (synced!).
    for idx = totalSteps, 1, -1 do
      local r = cachedIdxToRelId[idx]
      if r and r <= peerRelId then
        return idx, false
      end
    end
    return localStepIdx, false
  end
  return localStepIdx, true
end

local function ShouldTrackQuest(qid, title)
  if not qid or qid <= 0 then return false end
  if db and db.ignoredQuests and db.ignoredQuests[qid] then
    return false
  end
  -- Guide-scoped mode: ONLY track quests present in OUR active RXP guide AND (when on the same guide)
  -- ALSO present in PARTNER's compiled guide! Automatically ignores race/class-exclusive quests
  -- (e.g. Meats to Orgrimmar << Orc/Troll when paired with a Tauren or Undead!).
  if db and db.guideOnly and next(cachedGuideQuests) ~= nil then
    if not cachedGuideQuests[qid] then
      return false
    end
    if peerState and localState.guide ~= "" and peerState.guide == localState.guide
       and peerState.guideQuests and next(peerState.guideQuests) ~= nil then
      if not peerState.guideQuests[qid] then
        return false
      end
    end
  end
  if title then
    local low = title:lower()
    for _, kw in ipairs(PERSONAL_QUEST_KEYWORDS) do
      if low:find(kw, 1, true) then
        return false
      end
    end
  end
  return true
end

-- Returns true if a quest's .accept step is still in the FUTURE in our current guide
-- (so having it early on one character doesn't falsely flag the other character as out of sync).
local function IsFutureAcceptQuest(qid)
  if not db or not db.guideOnly then return false end
  local accStep = cachedQuestAcceptStep[qid]
  if accStep and accStep > 0 and localState.step > 0 and accStep > localState.step then
    return true
  end
  return false
end

-- ============================================================================
-- Local State Collection
-- ============================================================================

local function ScanLocalBuffs()
  if InCombatLockdown and InCombatLockdown() then
    return false
  end
  if C_Secrets and C_Secrets.ShouldAurasBeSecret and C_Secrets.ShouldAurasBeSecret() then
    return false
  end

  local wellFed = false
  local sleepBag = false
  local sleepStacks = 0

  for i = 1, 40 do
    local name, stacks, spellId
    if C_UnitAuras and C_UnitAuras.GetAuraDataByIndex then
      local ok, aura = pcall(C_UnitAuras.GetAuraDataByIndex, "player", i, "HELPFUL")
      if not ok or not aura then break end
      name = aura.name
      stacks = aura.applications or 0
      spellId = aura.spellId
    elseif UnitAura then
      local n, _, cnt, _, _, _, _, _, _, sid = UnitAura("player", i, "HELPFUL")
      if not n then break end
      name = n
      stacks = cnt or 0
      spellId = sid
    else
      break
    end

    if spellId == 429959 or (name and name == "Well-Rested") then
      sleepBag = true
      sleepStacks = (stacks and stacks > 0) and stacks or 1
    elseif name and (name == "Well Fed" or name:find("Well Fed", 1, true)) then
      wellFed = true
    end
  end

  local changed = (wellFed ~= localState.hasWellFed)
    or (sleepBag ~= localState.hasSleepBag)
    or (sleepStacks ~= localState.sleepStacks)

  localState.hasWellFed = wellFed
  localState.hasSleepBag = sleepBag
  localState.sleepStacks = sleepStacks
  return changed
end

local function ScanLocalQuests()
  local quests = {}
  local numEntries = 0
  if C_QuestLog and C_QuestLog.GetNumQuestLogEntries then
    numEntries = C_QuestLog.GetNumQuestLogEntries() or 0
  elseif GetNumQuestLogEntries then
    numEntries = GetNumQuestLogEntries() or 0
  end

  for i = 1, numEntries do
    local title, isHeader, isComplete, qid
    if C_QuestLog and C_QuestLog.GetInfo then
      local info = C_QuestLog.GetInfo(i)
      if info and not info.isHeader and info.questID and info.questID > 0 then
        title = info.title
        isHeader = info.isHeader
        qid = info.questID
        if C_QuestLog.IsComplete then
          isComplete = C_QuestLog.IsComplete(qid) and true or false
        end
      end
    elseif GetQuestLogTitle then
      local t, _, _, hdr, _, comp, _, id = GetQuestLogTitle(i)
      if t and not hdr and id and id > 0 then
        title = t
        isHeader = hdr
        qid = id
        isComplete = (comp == 1 or comp == true)
      end
    end

    if qid and not isHeader then
      local doneSum, totalSum = 0, 0
      if C_QuestLog and C_QuestLog.GetQuestObjectives then
        local olist = C_QuestLog.GetQuestObjectives(qid)
        if olist then
          for oi = 1, #olist do
            local o = olist[oi]
            doneSum = doneSum + (o.numFulfilled or (o.finished and 1 or 0))
            totalSum = totalSum + (o.numRequired or 1)
          end
        end
      elseif GetNumQuestLeaderBoards and GetQuestLogLeaderBoard then
        local numObj = GetNumQuestLeaderBoards(i) or 0
        for oi = 1, numObj do
          local desc, _, finished = GetQuestLogLeaderBoard(oi, i)
          local d, tot
          if desc then
            local a, b = desc:match("(%d+)%s*/%s*(%d+)")
            if a and b then d, tot = tonumber(a), tonumber(b) end
          end
          if not d then d, tot = (finished and 1 or 0), 1 end
          doneSum = doneSum + d
          totalSum = totalSum + tot
        end
      end

      if isComplete == nil then
        isComplete = (totalSum > 0 and doneSum >= totalSum)
      end

      local cleanTitle = Sanitize(title or ("Quest " .. qid))
      quests[qid] = {
        id = qid,
        logIndex = i,
        title = cleanTitle,
        complete = isComplete and true or false,
        doneSum = doneSum,
        totalSum = totalSum,
      }
    end
  end

  localState.quests = quests

  -- Track which quests from the current guide are already completed on this character
  local compGuide = {}
  for qid in pairs(cachedGuideQuests) do
    if IsQuestCompleted(qid) then
      compGuide[qid] = true
    end
  end
  localState.completedGuideQuests = compGuide
end

local function InspectRXPStep()
  RefreshGuideQuestCache()

  local group = (RXPCData and RXPCData.currentGuideGroup) or ""
  local guideName = (RXPCData and RXPCData.currentGuideName) or ""
  local stepNum = (RXPCData and RXPCData.currentStep) or 0
  local stepTotal = 0
  local stepClassOnly = false
  local stepComplete = false
  local summary = ""

  local rxp = GetRXPAddon()
  local curGuide = rxp and rxp.currentGuide
  local gId = (curGuide and tonumber(curGuide.guideId)) or 0
  local rawStepId = (RXPCData and RXPCData.currentStepId) or 0
  local stepSig = ""
  if curGuide and curGuide.steps then
    stepTotal = #curGuide.steps
    local st = curGuide.steps[stepNum]
    if st then
      if st.stepId then rawStepId = tonumber(st.stepId) or rawStepId end
      stepSig = ComputeStepSignature(st)
      stepComplete = st.completed and true or false
      stepClassOnly = IsSingleClassApplies(st.applies)
      if st.elements then
        for _, el in ipairs(st.elements) do
          if not el.completed and not el.skip then
            if el.tag == "turnin" and el.questId then
              local t = el.text or ("Q" .. el.questId)
              summary = t:match("^[Tt]urn%s+[Ii]n") and t or ("Turn in " .. t)
              break
            elseif el.tag == "accept" and el.questId then
              local t = el.text or ("Q" .. el.questId)
              summary = t:match("^[Aa]ccept") and t or ("Accept " .. t)
              break
            elseif el.tag == "complete" and el.questId then
              summary = el.text or ("Complete Q" .. el.questId)
              break
            elseif el.text and el.text ~= "" and not el.textOnly then
              summary = el.text
              break
            end
          end
        end
      end
    end
  end

  local relStepId = (rawStepId > 0 and gId > 0 and rawStepId >= gId) and (rawStepId - gId) or rawStepId

  summary = summary:gsub("|T.-|t", ""):gsub("|c%x%x%x%x%x%x%x%x", ""):gsub("|r", "")
  summary = Sanitize(summary):sub(1, 52)

  localState.group = Sanitize(group)
  localState.guide = Sanitize(guideName)
  localState.step = tonumber(stepNum) or 0
  localState.relStepId = tonumber(relStepId) or 0
  localState.stepSig = Sanitize(stepSig)
  localState.stepTotal = tonumber(stepTotal) or 0
  localState.stepClassOnly = stepClassOnly
  localState.stepComplete = stepComplete
  localState.stepSummary = summary
end

local function RefreshLocalState()
  localState.guid = GetSelfGUID()
  localState.name = GetSelfFullNameForever()
  local _, cls = UnitClass("player")
  localState.classFile = cls or ""
  localState.level = UnitLevel("player") or 1
  localState.xp = UnitXP("player") or 0
  localState.xpMax = math.max(1, UnitXPMax("player") or 1)
  localState.rested = GetXPExhaustion() or 0
  InspectRXPStep()
  ScanLocalBuffs()
  ScanLocalQuests()
end

-- ============================================================================
-- Deterministic Serialization & Delta-Only Chunked Messaging
-- ============================================================================

local function SerializeState()
  local hdr = table.concat({
    "S5",
    Sanitize(localState.guid),
    Sanitize(localState.name),
    localState.classFile,
    localState.level,
    localState.xp,
    localState.xpMax,
    localState.rested,
    localState.group,
    localState.guide,
    localState.step,
    localState.stepTotal,
    localState.stepClassOnly and 1 or 0,
    localState.stepComplete and 1 or 0,
    localState.hasWellFed and 1 or 0,
    localState.hasSleepBag and 1 or 0,
    localState.sleepStacks,
    localState.stepSummary,
    localState.relStepId,
    localState.stepSig,
  }, "|")

  local qids = {}
  local hasGuideSet = (db and db.guideOnly and next(cachedGuideQuests) ~= nil)
  for qid in pairs(localState.quests) do
    if not hasGuideSet or cachedGuideQuests[qid] then
      qids[#qids + 1] = qid
    end
  end
  table.sort(qids)

  local qparts = {}
  for _, qid in ipairs(qids) do
    local q = localState.quests[qid]
    qparts[#qparts + 1] = string.format("%d^%d^%d^%d^%s",
      qid, q.complete and 1 or 0, q.doneSum or 0, q.totalSum or 0, q.title:sub(1, 22))
  end

  local now = GetTime()
  local tids = {}
  for qid, info in pairs(localState.recentTurnins) do
    if now - info.time <= 180 then
      tids[#tids + 1] = qid
    else
      localState.recentTurnins[qid] = nil
    end
  end
  table.sort(tids)

  local tparts = {}
  for _, qid in ipairs(tids) do
    tparts[#tparts + 1] = string.format("%d^%s", qid, Sanitize(localState.recentTurnins[qid].title):sub(1, 32))
  end

  local cids = {}
  for qid in pairs(localState.completedGuideQuests) do cids[#cids + 1] = qid end
  table.sort(cids)
  local cparts = {}
  for _, qid in ipairs(cids) do cparts[#cparts + 1] = tostring(qid) end

  local gids = {}
  for qid in pairs(cachedGuideQuests) do gids[#gids + 1] = qid end
  table.sort(gids)
  local gparts = {}
  for _, qid in ipairs(gids) do gparts[#gparts + 1] = tostring(qid) end

  return hdr .. "~" .. table.concat(qparts, ";") .. "~" .. table.concat(tparts, ";") .. "~" .. table.concat(cparts, ",") .. "~" .. table.concat(gparts, ",")
end

local function DeserializeState(payload, sender)
  local seg1, seg2, seg3, seg4, seg5 = payload:match("^([^~]*)~([^~]*)~([^~]*)~([^~]*)~(.*)$")
  if not seg1 then return nil end
  local f = {}
  for part in (seg1 .. "|"):gmatch("([^|]*)|") do
    f[#f + 1] = part
  end
  if f[1] ~= "S5" then return nil end

  local st = {
    sender = sender,
    guid = f[2] or "",
    name = (f[3] and f[3] ~= "") and f[3] or GetShortName(sender),
    classFile = f[4] or "",
    level = tonumber(f[5]) or 1,
    xp = tonumber(f[6]) or 0,
    xpMax = math.max(1, tonumber(f[7]) or 1),
    rested = tonumber(f[8]) or 0,
    group = f[9] or "",
    guide = f[10] or "",
    step = tonumber(f[11]) or 0,
    stepTotal = tonumber(f[12]) or 0,
    stepClassOnly = (f[13] == "1"),
    stepComplete = (f[14] == "1"),
    hasWellFed = (f[15] == "1"),
    hasSleepBag = (f[16] == "1"),
    sleepStacks = tonumber(f[17]) or 0,
    stepSummary = f[18] or "",
    relStepId = tonumber(f[19]) or 0,
    stepSig = f[20] or "",
    quests = {},
    recentTurnins = {},
    completedGuideQuests = {},
    guideQuests = {},
  }

  if seg2 and seg2 ~= "" then
    for entry in seg2:gmatch("[^;]+") do
      local qid, comp, d, tot, title = entry:match("^(%d+)%^(%d)%^(%d+)%^(%d+)%^(.*)$")
      if qid then
        local id = tonumber(qid)
        st.quests[id] = {
          id = id,
          complete = (comp == "1"),
          doneSum = tonumber(d) or 0,
          totalSum = tonumber(tot) or 0,
          title = title or ("Quest " .. id),
        }
      end
    end
  end

  if seg3 and seg3 ~= "" then
    for entry in seg3:gmatch("[^;]+") do
      local qid, title = entry:match("^(%d+)%^(.*)$")
      if qid then
        st.recentTurnins[tonumber(qid)] = { title = title or ("Quest " .. qid) }
      end
    end
  end

  if seg4 and seg4 ~= "" then
    for qid in seg4:gmatch("%d+") do
      st.completedGuideQuests[tonumber(qid)] = true
    end
  end

  if seg5 and seg5 ~= "" then
    for qid in seg5:gmatch("%d+") do
      st.guideQuests[tonumber(qid)] = true
    end
  end

  st.stateSig = string.format("%d:%s:%d", st.step, tostring(st.relStepId), #payload)
  return st
end

local function GetCommRoute()
  local channel = GetGroupChannel()
  local target = nil
  if not channel and db and db.manualPartner and db.manualPartner ~= "" then
    channel = "WHISPER"
    target = db.manualPartner
  end
  return channel, target
end

local function SendPayload(payload)
  local channel, target = GetCommRoute()
  if not channel then return end

  nextMsgId = (nextMsgId % 9999) + 1
  local total = math.max(1, math.ceil(#payload / MAX_CHUNK))
  for idx = 1, total do
    local piece = payload:sub((idx - 1) * MAX_CHUNK + 1, idx * MAX_CHUNK)
    local frame = string.format("C:%d:%d:%d:%s", nextMsgId, idx, total, piece)
    if idx == 1 then
      SendAddonMsg(PREFIX, frame, channel, target)
    else
      local f, c, t = frame, channel, target
      C_Timer.After((idx - 1) * 0.10, function()
        SendAddonMsg(PREFIX, f, c, t)
      end)
    end
  end
end

function Sync:BroadcastState(force)
  if not db or not db.enabled then return end
  RefreshLocalState()
  lastObservedStep = localState.step
  lastObservedGuide = localState.guide
  local payload = SerializeState()
  local sig = string.format("%d:%s:%d", localState.step, tostring(localState.relStepId), #payload)
  if not force and payload == lastSentPayload then
    local ch, tgt = GetCommRoute()
    if ch then SendAddonMsg(PREFIX, "ALIVE:" .. GetSelfGUID() .. ":" .. sig, ch, tgt) end
    return
  end
  lastSentPayload = payload
  lastSentSig = sig
  SendPayload(payload)
end

function Sync:SendPing()
  local ch, tgt = GetCommRoute()
  if ch then
    SendAddonMsg(PREFIX, "PING:" .. GetSelfGUID(), ch, tgt)
  end
  self:BroadcastState(true)
end

local function ScheduleBroadcast()
  if syncPending then return end
  syncPending = true
  C_Timer.After(SYNC_DEBOUNCE, function()
    syncPending = false
    Sync:BroadcastState(false)
    Sync:EvaluateAndRender()
  end)
end

-- ============================================================================
-- Sync Diff Engine (Guide-Scoped, Sorted, Hysteresis-Protected)
-- ============================================================================

local function ComputeIssues()
  local issues = {}
  local inProgress = {}
  local activeKeys = {}
  local now = GetTime()

  if not peerState or (now - lastPeerTime > PEER_TIMEOUT) then
    pendingSince = {}
    return "DISCONNECTED", issues, inProgress
  end

  local pName = GetDistinctPeerName(peerState.name)
  local sameGroup = (localState.group == peerState.group) or (localState.group == "") or (peerState.group == "")
  local sameGuide = (localState.guide ~= "" and peerState.guide ~= "" and localState.guide == peerState.guide and sameGroup)

  local function isMature(key, graceSeconds)
    activeKeys[key] = true
    if not pendingSince[key] then
      pendingSince[key] = now
      return graceSeconds <= 0
    end
    return (now - pendingSince[key]) >= graceSeconds
  end

  -- 1. Guide or Category mismatch
  if localState.guide ~= "" and peerState.guide ~= "" and not sameGuide then
    local k = "GUIDE:" .. (peerState.group or "") .. ":" .. peerState.guide
    activeKeys[k] = true
    local peerLabel = (peerState.group ~= "" and peerState.group ~= localState.group)
      and (peerState.group .. " / " .. peerState.guide)
      or peerState.guide
    issues[#issues + 1] = {
      key = k,
      kind = "GUIDE_MISMATCH",
      role = "HOLD",
      rank = SEVERITY_RANK.GUIDE_MISMATCH,
      qid = 0,
      color = "|cffff5555",
      text = string.format("Guide mismatch: %s on '%s' (Step %d)", pName, peerLabel, peerState.step),
      action = "SYNC_GUIDE",
      actionLabel = "Load Guide",
    }
  end

  -- 2. Forgotten Turn-Ins (only for tracked guide quests!)
  for qid, _ in pairs(localState.recentTurnins) do
    local pq = peerState.quests[qid]
    if pq and ShouldTrackQuest(qid, pq.title) then
      local k = "TURNIN_PEER:" .. qid
      if isMature(k, TRANSITION_GRACE) then
        issues[#issues + 1] = {
          key = k,
          kind = "FORGOTTEN_TURNIN",
          role = "HOLD",
          rank = SEVERITY_RANK.FORGOTTEN_TURNIN,
          qid = qid,
          color = "|cffff4444",
          text = string.format("TURN-IN: %s still has '%s'%s!", pName, pq.title, pq.complete and " (READY)" or ""),
          canIgnore = true,
        }
      end
    end
  end
  for qid, _ in pairs(peerState.recentTurnins) do
    local lq = localState.quests[qid]
    if lq and ShouldTrackQuest(qid, lq.title) then
      local k = "TURNIN_SELF:" .. qid
      if isMature(k, TRANSITION_GRACE) then
        issues[#issues + 1] = {
          key = k,
          kind = "FORGOTTEN_TURNIN",
          role = "GO",
          rank = SEVERITY_RANK.FORGOTTEN_TURNIN,
          qid = qid,
          color = "|cffff4444",
          text = string.format("TURN-IN: YOU still have '%s' (%s turned it in)!", lq.title, pName),
          canIgnore = true,
        }
      end
    end
  end

  -- 3. Active Quest Log Diff (scoped strictly to current guide when guideOnly == true!)
  for qid, lq in pairs(localState.quests) do
    if ShouldTrackQuest(qid, lq.title) then
      local pq = peerState.quests[qid]
      if not pq then
        -- Skip if partner ALREADY completed this quest earlier OR its .accept step is still ahead of us in the guide!
        if not peerState.recentTurnins[qid] and not peerState.completedGuideQuests[qid] and not IsFutureAcceptQuest(qid) then
          local k = "MISS_PEER:" .. qid
          if isMature(k, TRANSITION_GRACE) then
            issues[#issues + 1] = {
              key = k,
              kind = "MISSED_ACCEPT",
              role = nil, -- Quest-log diff shows on the Sync Bar only (never freezes the waypoint arrow RED when on the same step!)
              rank = SEVERITY_RANK.MISSED_ACCEPT,
              qid = qid,
              logIndex = lq.logIndex,
              color = "|cffff9933",
              text = string.format("MISSING: %s doesn't have '%s'", pName, lq.title),
              action = "SHARE_QUEST",
              actionLabel = "Share",
              canIgnore = true,
            }
          end
        end
      else
        if lq.complete ~= pq.complete then
          local k = "COL_HOLD:" .. qid
          activeKeys[k] = true
          if lq.complete and not pq.complete then
            issues[#issues + 1] = {
              key = k,
              kind = "COLLECTION_HOLD",
              role = "HOLD",
              rank = SEVERITY_RANK.COLLECTION_HOLD,
              qid = qid,
              color = "|cffffcc33",
              text = string.format("HOLD '%s': You DONE | %s %d/%d", lq.title, pName, pq.doneSum, math.max(1, pq.totalSum)),
              canIgnore = true,
            }
          else
            issues[#issues + 1] = {
              key = k,
              kind = "COLLECTION_HOLD",
              role = "GO",
              rank = SEVERITY_RANK.COLLECTION_HOLD,
              qid = qid,
              color = "|cffffcc33",
              text = string.format("HOLD '%s': You %d/%d | %s DONE", lq.title, lq.doneSum, math.max(1, lq.totalSum), pName),
              canIgnore = true,
            }
          end
        elseif not lq.complete and lq.totalSum > 0 and lq.doneSum ~= pq.doneSum then
          inProgress[#inProgress + 1] = {
            qid = qid,
            text = string.format("%s: You %d/%d | %s %d/%d", lq.title, lq.doneSum, lq.totalSum, pName, pq.doneSum, pq.totalSum),
          }
        end
      end
    end
  end

  for qid, pq in pairs(peerState.quests) do
    if not localState.quests[qid] and ShouldTrackQuest(qid, pq.title)
       and not localState.recentTurnins[qid] and not IsQuestCompleted(qid)
       and not IsFutureAcceptQuest(qid) then
      local k = "MISS_SELF:" .. qid
      if isMature(k, TRANSITION_GRACE) then
        issues[#issues + 1] = {
          key = k,
          kind = "MISSED_ACCEPT",
          role = nil, -- Quest-log diff shows on the Sync Bar only (arrow stays reserved for active Step/Collection/Turn-In holds!)
          rank = SEVERITY_RANK.MISSED_ACCEPT,
          qid = qid,
          color = "|cffff9933",
          text = string.format("MISSING: YOU don't have '%s' (%s has it)", pq.title, pName),
          canIgnore = true,
        }
      end
    end
  end

  -- 4. Race & Class-Invariant RXP Step Delta (compares guide-relative source line relStepId + monotonic mapping!)
  if sameGuide and localState.step > 0 and peerState.step > 0 then
    local sameLogicalStep =
      (localState.relStepId > 0 and peerState.relStepId > 0 and localState.relStepId == peerState.relStepId)
      or (localState.stepSig ~= "" and peerState.stepSig ~= "" and localState.stepSig == peerState.stepSig)

    if not sameLogicalStep then
      local peerLocalIdx = ResolvePeerLocalStep(
        peerState.relStepId, peerState.stepSig,
        localState.relStepId, localState.step, localState.stepTotal
      )

      if peerLocalIdx and peerLocalIdx ~= localState.step then
        local diff = localState.step - peerLocalIdx
        -- Allow 1-step grace if either player is briefly on a class-exclusive step right next to the partner
        if not ((localState.stepClassOnly or peerState.stepClassOnly) and math.abs(diff) <= 1) then
          local k = "STEP:" .. localState.relStepId .. ":" .. peerState.relStepId
          local grace = (math.abs(diff) == 1) and HUB_STEP_GRACE or TRANSITION_GRACE
          if isMature(k, grace) then
            if diff > 0 then
              local detail = (peerState.stepSummary ~= "") and (" — " .. peerState.stepSummary) or ""
              issues[#issues + 1] = {
                key = k,
                kind = "STEP_BEHIND",
                role = "HOLD",
                rank = SEVERITY_RANK.STEP_BEHIND,
                qid = 0,
                color = "|cffffcc33",
                text = string.format("HOLD: %s %d step%s behind (Step %d%s)", pName, diff, diff == 1 and "" or "s", peerState.step, detail),
                action = "SYNC_STEP",
                actionLabel = "Jump",
                targetStep = peerLocalIdx,
              }
            else
              local adiff = -diff
              issues[#issues + 1] = {
                key = k,
                kind = "STEP_BEHIND",
                role = "GO",
                rank = SEVERITY_RANK.STEP_BEHIND,
                qid = 0,
                color = "|cff66ccff",
                text = string.format("You are %d step%s behind %s (Step %d -> %d)", adiff, adiff == 1 and "" or "s", pName, localState.step, peerLocalIdx),
                action = "SYNC_STEP",
                actionLabel = "Catch Up",
                targetStep = peerLocalIdx,
              }
            end
          end
        end
      end
    end
  end

  for k in pairs(pendingSince) do
    if not activeKeys[k] then pendingSince[k] = nil end
  end
  for k in pairs(alertedKeys) do
    if not activeKeys[k] then alertedKeys[k] = nil end
  end

  table.sort(issues, function(a, b)
    if a.rank ~= b.rank then return a.rank > b.rank end
    return (a.qid or 0) < (b.qid or 0)
  end)
  table.sort(inProgress, function(a, b) return a.qid < b.qid end)

  local topStatus = (#issues > 0) and issues[1].kind or "SYNCED"
  return topStatus, issues, inProgress
end

-- ============================================================================
-- Magnetic Hold Hook on RXPGuides.SetStep
-- ============================================================================

local ApplyArrowSyncTint

local function InstallMagneticHook()
  local rxp = GetRXPAddon()
  if not rxp then return end
  if rxp.arrowFrame and not rxp.arrowFrame._rxpDbSyncHooked and type(rxp.arrowFrame.UpdateSubTheme) == "function" then
    rxp.arrowFrame._rxpDbSyncHooked = true
    hooksecurefunc(rxp.arrowFrame, "UpdateSubTheme", function()
      local saved = lastArrowRole
      lastArrowRole = "__FORCE__"
      ApplyArrowSyncTint(saved)
    end)
  end
  if type(rxp.SetStep) ~= "function" or origSetStep then return end
  origSetStep = rxp.SetStep

  rxp.SetStep = function(n, n2, loopback)
    local targetStep = (type(n) == "table") and n2 or n
    if db and db.enabled and db.magneticHard and GetTime() > magneticBypassUntil
       and peerState and (GetTime() - lastPeerTime <= PEER_TIMEOUT)
       and type(targetStep) == "number"
       and localState.guide ~= "" and localState.guide == peerState.guide
       and not localState.stepClassOnly and not peerState.stepClassOnly
       and not peerState.stepComplete then
      local peerLocalIdx = ResolvePeerLocalStep(
        peerState.relStepId, peerState.stepSig,
        localState.relStepId, localState.step, localState.stepTotal
      )
      if peerLocalIdx and targetStep > peerLocalIdx and targetStep == (localState.step + 1) then
        Sync:EvaluateAndRender()
        return
      end
    end
    local ok = pcall(origSetStep, n, n2, loopback)
    ScheduleBroadcast()
    if not ok then return end
  end
end

-- ============================================================================
-- Compact Docked HUD + Expandable Detail Panel
-- ============================================================================

local barFrame, detailFrame
local catText, catDivider
local statusDot, statusText, xpText, wfBadge, sbBadge, expandBtn
local detailHeader, detailRows = nil, {}
local arrowBadge = nil
local lastArrowRole = nil

-- Tints RXP's waypoint arrow (_G.RXPG_ARROW) RED when you should HOLD/wait for your buddy,
-- GREEN when you should GO/catch up, and restores default RXP appearance when SYNCED!
ApplyArrowSyncTint = function(role)
  local rxp = GetRXPAddon()
  local af = (rxp and rxp.arrowFrame) or _G.RXPG_ARROW
  if not af or not af.texture then return end

  local effectiveRole = (db and db.enabled and db.arrowTint) and role or nil
  if effectiveRole == lastArrowRole then return end
  lastArrowRole = effectiveRole

  if not arrowBadge then
    arrowBadge = af:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
    arrowBadge:SetPoint("BOTTOM", af, "TOP", 0, 3)
    arrowBadge:SetJustifyH("CENTER")
  end

  if effectiveRole == "HOLD" then
    if af.texture.SetDesaturated then af.texture:SetDesaturated(true) end
    af.texture:SetVertexColor(1.0, 0.16, 0.16, 1.0)
    if af.text then af.text:SetTextColor(1.0, 0.35, 0.35, 1.0) end
    arrowBadge:SetText("|cffff3333HOLD|r")
    arrowBadge:Show()
  elseif effectiveRole == "GO" then
    if af.texture.SetDesaturated then af.texture:SetDesaturated(true) end
    af.texture:SetVertexColor(0.20, 1.0, 0.32, 1.0)
    if af.text then af.text:SetTextColor(0.35, 1.0, 0.45, 1.0) end
    arrowBadge:SetText("|cff33ff55GO|r")
    arrowBadge:Show()
  else
    if af.texture.SetDesaturated then af.texture:SetDesaturated(false) end
    af.texture:SetVertexColor(1.0, 1.0, 1.0, 1.0)
    if af.text then
      local tc = rxp and rxp.activeTheme and rxp.activeTheme.textColor
      if tc then
        af.text:SetTextColor(unpack(tc))
      else
        af.text:SetTextColor(1.0, 1.0, 1.0, 1.0)
      end
    end
    arrowBadge:Hide()
  end
end

local function GetRXPAnchorFrame()
  local rxp = GetRXPAddon()
  if rxp and rxp.v2 and type(rxp.v2.IsEnabled) == "function" and rxp.v2:IsEnabled() then
    if type(rxp.v2.GetGuideWindowAnchorFrame) == "function" then
      local v2f = rxp.v2:GetGuideWindowAnchorFrame()
      if v2f then return v2f, true, 0 end
    end
    if _G.RXPV2GuideWindow and _G.RXPV2GuideWindow.frame then
      return _G.RXPV2GuideWindow.frame, true, 0
    end
  end
  local legacy = _G.RXPFrame
  if not legacy then return nil, false, 0 end
  local csf = legacy.CurrentStepFrame
  if csf and csf.anchor == "BOTTOM" and csf:IsShown() and (csf:GetHeight() or 0) > 4 then
    return csf, false, 0
  end
  if legacy.Footer and legacy.Footer:IsShown() then
    return legacy.Footer, false, 0
  end
  return legacy, false, 3
end

local ApplyBarPosition

local function EnsureAnchorHooked(anchor)
  if not anchor or anchor._rxpDbDockHooked or type(anchor.HookScript) ~= "function" then return end
  anchor._rxpDbDockHooked = true
  anchor:HookScript("OnShow", function()
    if db and db.enabled then
      ApplyBarPosition()
      barFrame:Show()
    end
  end)
  anchor:HookScript("OnHide", function()
    if db and db.docked then
      if barFrame then barFrame:Hide() end
      if detailFrame then detailFrame:Hide() end
    end
  end)
end

ApplyBarPosition = function()
  if not barFrame then return end
  barFrame:ClearAllPoints()
  local anchor, isV2, hInset = GetRXPAnchorFrame()
  local rootRXP = isV2 and anchor or _G.RXPFrame
  EnsureAnchorHooked(rootRXP)
  EnsureAnchorHooked(anchor)
  if db.docked then
    if anchor and anchor:IsShown() and (not rootRXP or rootRXP:IsShown()) then
      local targetScale = (rootRXP and rootRXP.GetScale and rootRXP:GetScale()) or 1
      if barFrame:GetScale() ~= targetScale then
        barFrame:SetScale(targetScale)
      end
      -- Dock cleanly BELOW RXP guide window footer (or CurrentStepFrame when bottom-anchored in V1)
      barFrame:SetPoint("TOPLEFT", anchor, "BOTTOMLEFT", hInset or 0, -3)
      barFrame:SetPoint("TOPRIGHT", anchor, "BOTTOMRIGHT", -(hInset or 0), -3)
    else
      barFrame:Hide()
      if detailFrame then detailFrame:Hide() end
      return
    end
  else
    if barFrame:GetScale() ~= 1 then barFrame:SetScale(1) end
    barFrame:SetWidth(275)
    local p = db.pos or defaults.pos
    barFrame:SetPoint(p.point, UIParent, p.relativePoint, p.x, p.y)
  end
  if detailFrame then
    detailFrame:ClearAllPoints()
    local bottom = (barFrame:GetBottom() or 300) * (barFrame:GetEffectiveScale() or 1) / (UIParent:GetEffectiveScale() or 1)
    if bottom < 220 then
      detailFrame:SetPoint("BOTTOMLEFT", barFrame, "TOPLEFT", 0, 3)
    else
      detailFrame:SetPoint("TOPLEFT", barFrame, "BOTTOMLEFT", 0, -3)
    end
  end
end

local function ShareQuestByLogIndex(logIndex, qid)
  if not logIndex then return end
  if C_QuestLog and C_QuestLog.SetSelectedQuest and qid then
    pcall(C_QuestLog.SetSelectedQuest, qid)
  elseif SelectQuestLogEntry then
    pcall(SelectQuestLogEntry, logIndex)
  end
  if QuestLogPushQuest then
    pcall(QuestLogPushQuest)
  end
end

local function RunIssueAction(issue)
  if not issue or not issue.action then return end
  local rxp = GetRXPAddon()
  if issue.action == "SYNC_GUIDE" and rxp and peerState and peerState.guide ~= "" then
    magneticBypassUntil = GetTime() + 5
    if rxp.LoadGuideTable then
      pcall(rxp.LoadGuideTable, rxp, peerState.group, peerState.guide)
    end
    C_Timer.After(0.4, function()
      if rxp.SetStep and peerState.step > 0 then
        pcall(rxp.SetStep, peerState.step)
      end
      ScheduleBroadcast()
    end)
  elseif issue.action == "SYNC_STEP" and rxp and issue.targetStep then
    magneticBypassUntil = GetTime() + 5
    if rxp.SetStep then
      pcall(rxp.SetStep, issue.targetStep)
    end
    ScheduleBroadcast()
  elseif issue.action == "SHARE_QUEST" then
    ShareQuestByLogIndex(issue.logIndex, issue.qid)
  end
end

local function IgnoreQuest(qid, title)
  if not qid or qid <= 0 then return end
  db.ignoredQuests[qid] = true
  print(string.format("|cff66ccff[RXP DualBox Sync]|r Ignored quest #%d (%s). Use /rxpsync unignore to reset.", qid, title or ""))
  Sync:BroadcastState(true)
  Sync:EvaluateAndRender()
end

local function CreateUI()
  if barFrame then return end

  barFrame = CreateFrame("Frame", "RXPDualBoxSyncBar", UIParent, BackdropTemplateMixin and "BackdropTemplate" or nil)
  barFrame:SetHeight(40)
  barFrame:SetWidth(275)
  barFrame:SetFrameStrata("MEDIUM")
  barFrame:SetClampedToScreen(true)
  barFrame:SetMovable(true)
  barFrame:EnableMouse(true)
  barFrame:RegisterForDrag("LeftButton")

  if barFrame.SetBackdrop then
    barFrame:SetBackdrop({
      bgFile = "Interface\\Buttons\\WHITE8X8",
      edgeFile = "Interface\\Buttons\\WHITE8X8",
      edgeSize = 1,
    })
    barFrame:SetBackdropColor(0.08, 0.09, 0.12, 0.92)
    barFrame:SetBackdropBorderColor(0.25, 0.28, 0.35, 0.95)
  end

  barFrame:SetScript("OnDragStart", function(self)
    if not db.docked then self:StartMoving() end
  end)
  barFrame:SetScript("OnDragStop", function(self)
    self:StopMovingOrSizing()
    local point, _, relPoint, x, y = self:GetPoint()
    db.pos = { point = point, relativePoint = relPoint, x = math.floor(x + 0.5), y = math.floor(y + 0.5) }
  end)
  barFrame:SetScript("OnMouseUp", function(_, btn)
    if btn == "LeftButton" then
      db.detailsOpen = not db.detailsOpen
      Sync:EvaluateAndRender()
    elseif btn == "RightButton" then
      Sync:SendPing()
    end
  end)
  barFrame:SetScript("OnEnter", function(self)
    GameTooltip:SetOwner(self, "ANCHOR_TOP")
    GameTooltip:ClearLines()
    GameTooltip:AddDoubleLine("RXP DualBox Sync", db.guideOnly and "|cff55ee77Guide Quests Only|r" or "|cffffcc33All Quests|r", 0.4, 0.85, 1.0, 1, 1, 1)
    if localState.group and localState.group ~= "" then
      local isDualBoxCat = string.find(string.lower(localState.group), "dualbox", 1, true) ~= nil
      GameTooltip:AddDoubleLine("Guide Category:", localState.group, 0.75, 0.8, 0.9, isDualBoxCat and 0.35 or 1.0, isDualBoxCat and 0.95 or 0.78, isDualBoxCat and 0.55 or 0.25)
    end
    if peerState and (GetTime() - lastPeerTime <= PEER_TIMEOUT) then
      local xpDiff = (localState.level == peerState.level) and (localState.xp - peerState.xp) or 0
      GameTooltip:AddDoubleLine("You:", string.format("L%d • Step %d • %s", localState.level, localState.step, localState.guide), 1, 1, 1, 0.85, 0.85, 0.85)
      if peerState.group and peerState.group ~= "" and peerState.group ~= localState.group then
        GameTooltip:AddDoubleLine(peerState.name .. " Cat:", peerState.group, 1, 0.55, 0.55, 1, 0.45, 0.45)
      end
      local mappedNote = ""
      if localState.guide ~= "" and localState.guide == peerState.guide then
        local mappedIdx = ResolvePeerLocalStep(
          peerState.relStepId, peerState.stepSig,
          localState.relStepId, localState.step, localState.stepTotal
        )
        if mappedIdx and mappedIdx ~= peerState.step then
          mappedNote = string.format(" (=your %d)", mappedIdx)
        end
      end
      GameTooltip:AddDoubleLine(peerState.name .. ":", string.format("L%d • Step %d%s • %s", peerState.level, peerState.step, mappedNote, peerState.guide), 1, 1, 1, 0.85, 0.85, 0.85)
      GameTooltip:AddDoubleLine("Well Fed:",
        string.format("You %s | %s %s", localState.hasWellFed and "|cff44ee66ON|r" or "|cffff5555OFF|r", peerState.name, peerState.hasWellFed and "|cff44ee66ON|r" or "|cffff5555OFF|r"), 0.8, 0.8, 0.8, 1, 1, 1)
      GameTooltip:AddDoubleLine("Sleep Bag:",
        string.format("You %s | %s %s", localState.hasSleepBag and ("|cff44ee66+" .. localState.sleepStacks .. "%|r") or "|cff888899OFF|r", peerState.name, peerState.hasSleepBag and ("|cff44ee66+" .. peerState.sleepStacks .. "%|r") or "|cff888899OFF|r"), 0.8, 0.8, 0.8, 1, 1, 1)
      if localState.level == peerState.level then
        GameTooltip:AddDoubleLine("XP Delta:", string.format("%s%s XP", xpDiff >= 0 and "+" or "-", FormatXP(xpDiff)), 0.8, 0.8, 0.8, 1, 0.9, 0.4)
      else
        GameTooltip:AddDoubleLine("Levels:", string.format("You L%d vs %s L%d", localState.level, peerState.name, peerState.level), 0.8, 0.8, 0.8, 1, 0.7, 0.4)
      end
      if #currentIssues > 0 then
        GameTooltip:AddLine(" ")
        GameTooltip:AddLine("Sync Alerts:", 1, 0.65, 0.2)
        for i = 1, math.min(#currentIssues, 6) do
          GameTooltip:AddLine("  • " .. currentIssues[i].color .. currentIssues[i].text .. "|r", 1, 1, 1, true)
        end
      end
      if #currentInProgress > 0 then
        GameTooltip:AddLine(" ")
        GameTooltip:AddLine("Guide Quest Progress (Info):", 0.65, 0.85, 1.0)
        for i = 1, math.min(#currentInProgress, 6) do
          GameTooltip:AddLine("  • |cffbbbbcc" .. currentInProgress[i].text .. "|r", 1, 1, 1, true)
        end
      end
    else
      GameTooltip:AddLine("Waiting for partner in party...", 0.7, 0.7, 0.7)
    end
    GameTooltip:AddLine(" ")
    GameTooltip:AddLine("Left-click: Details/Ignore | Right-click: Ping | /rxpsync", 0.55, 0.75, 0.95)
    GameTooltip:Show()
  end)
  barFrame:SetScript("OnLeave", function() GameTooltip:Hide() end)

  -- Top strip: always-visible Guide Category indicator (useful even when solo!)
  catText = barFrame:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
  catText:SetPoint("TOPLEFT", barFrame, "TOPLEFT", 7, -3)
  catText:SetPoint("TOPRIGHT", barFrame, "TOPRIGHT", -7, -3)
  catText:SetJustifyH("LEFT")
  catText:SetWordWrap(false)
  catText:SetText("|cff8899aaCategory: (none)|r")

  catDivider = barFrame:CreateTexture(nil, "ARTWORK")
  catDivider:SetHeight(1)
  catDivider:SetPoint("TOPLEFT", barFrame, "TOPLEFT", 4, -17)
  catDivider:SetPoint("TOPRIGHT", barFrame, "TOPRIGHT", -4, -17)
  catDivider:SetColorTexture(0.25, 0.30, 0.40, 0.65)

  statusDot = barFrame:CreateTexture(nil, "OVERLAY")
  statusDot:SetSize(8, 8)
  statusDot:SetPoint("BOTTOMLEFT", barFrame, "BOTTOMLEFT", 7, 7)
  statusDot:SetColorTexture(0.5, 0.5, 0.5, 1)

  expandBtn = barFrame:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
  expandBtn:SetPoint("BOTTOMRIGHT", barFrame, "BOTTOMRIGHT", -6, 6)
  expandBtn:SetText("v")
  expandBtn:SetTextColor(0.7, 0.75, 0.85)

  sbBadge = barFrame:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
  sbBadge:SetPoint("RIGHT", expandBtn, "LEFT", -6, 0)
  sbBadge:SetText("SB")

  wfBadge = barFrame:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
  wfBadge:SetPoint("RIGHT", sbBadge, "LEFT", -5, 0)
  wfBadge:SetText("WF")

  xpText = barFrame:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
  xpText:SetPoint("RIGHT", wfBadge, "LEFT", -6, 0)
  xpText:SetText("")

  statusText = barFrame:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
  statusText:SetPoint("LEFT", statusDot, "RIGHT", 6, 0)
  statusText:SetPoint("RIGHT", xpText, "LEFT", -6, 0)
  statusText:SetJustifyH("LEFT")
  statusText:SetWordWrap(false)

  -- Expandable Detail Panel
  detailFrame = CreateFrame("Frame", "RXPDualBoxSyncDetail", UIParent, BackdropTemplateMixin and "BackdropTemplate" or nil)
  detailFrame:SetWidth(360)
  detailFrame:SetHeight(160)
  detailFrame:SetPoint("BOTTOMLEFT", barFrame, "TOPLEFT", 0, 3)
  detailFrame:SetFrameStrata("DIALOG")
  detailFrame:SetClampedToScreen(true)
  detailFrame:Hide()
  if detailFrame.SetBackdrop then
    detailFrame:SetBackdrop({
      bgFile = "Interface\\Buttons\\WHITE8X8",
      edgeFile = "Interface\\Buttons\\WHITE8X8",
      edgeSize = 1,
    })
    detailFrame:SetBackdropColor(0.06, 0.07, 0.10, 0.96)
    detailFrame:SetBackdropBorderColor(0.30, 0.35, 0.45, 1.0)
  end

  detailHeader = detailFrame:CreateFontString(nil, "OVERLAY", "GameFontNormalSmall")
  detailHeader:SetPoint("TOPLEFT", detailFrame, "TOPLEFT", 8, -7)
  detailHeader:SetPoint("TOPRIGHT", detailFrame, "TOPRIGHT", -8, -7)
  detailHeader:SetJustifyH("LEFT")

  local function MakeBtn(label, width, xOff, onClick)
    local b = CreateFrame("Button", nil, detailFrame, "UIPanelButtonTemplate")
    b:SetSize(width, 20)
    b:SetPoint("BOTTOMLEFT", detailFrame, "BOTTOMLEFT", xOff, 6)
    b:SetText(label)
    b:GetFontString():SetFontObject("GameFontNormalSmall")
    b:SetScript("OnClick", onClick)
    return b
  end

  MakeBtn("Ping", 42, 8, function() Sync:SendPing() end)

  local scopeBtn
  scopeBtn = MakeBtn("GuideOnly", 72, 54, function()
    db.guideOnly = not db.guideOnly
    scopeBtn:SetText(db.guideOnly and "GuideOnly" or "AllQuests")
    Sync:EvaluateAndRender()
  end)
  detailFrame.scopeBtn = scopeBtn

  local magBtn
  magBtn = MakeBtn("Mag:Soft", 66, 130, function()
    db.magneticHard = not db.magneticHard
    magBtn:SetText(db.magneticHard and "Mag:HARD" or "Mag:Soft")
    Sync:EvaluateAndRender()
  end)
  detailFrame.magBtn = magBtn

  local sndBtn
  sndBtn = MakeBtn("Snd:Off", 58, 200, function()
    db.soundEnabled = not db.soundEnabled
    sndBtn:SetText(db.soundEnabled and "Snd:On" or "Snd:Off")
  end)
  detailFrame.sndBtn = sndBtn

  MakeBtn("Step ->", 58, 262, function()
    magneticBypassUntil = GetTime() + 6
    local rxp = GetRXPAddon()
    if rxp and rxp.SetStep and localState.step > 0 then
      pcall(rxp.SetStep, localState.step + 1)
    end
    ScheduleBroadcast()
  end)

  for i = 1, 7 do
    local row = CreateFrame("Frame", nil, detailFrame)
    row:SetHeight(20)
    row:SetPoint("TOPLEFT", detailFrame, "TOPLEFT", 8, -26 - (i - 1) * 21)
    row:SetPoint("TOPRIGHT", detailFrame, "TOPRIGHT", -8, -26 - (i - 1) * 21)

    local ignBtn = CreateFrame("Button", nil, row, "UIPanelButtonTemplate")
    ignBtn:SetSize(40, 18)
    ignBtn:SetPoint("RIGHT", row, "RIGHT", 0, 0)
    ignBtn:SetText("Ign")
    ignBtn:GetFontString():SetFontObject("GameFontNormalSmall")
    ignBtn:Hide()

    local actBtn = CreateFrame("Button", nil, row, "UIPanelButtonTemplate")
    actBtn:SetSize(56, 18)
    actBtn:SetPoint("RIGHT", ignBtn, "LEFT", -3, 0)
    actBtn:GetFontString():SetFontObject("GameFontNormalSmall")
    actBtn:Hide()

    local txt = row:CreateFontString(nil, "OVERLAY", "GameFontHighlightSmall")
    txt:SetPoint("LEFT", row, "LEFT", 0, 0)
    txt:SetPoint("RIGHT", actBtn, "LEFT", -4, 0)
    txt:SetJustifyH("LEFT")
    txt:SetWordWrap(false)

    row.txt = txt
    row.btn = actBtn
    row.ignBtn = ignBtn
    row:Hide()
    detailRows[i] = row
  end

  EnsureAnchorHooked(GetRXPAnchorFrame())
end

function Sync:EvaluateAndRender()
  if not db or not barFrame then return end
  if not db.enabled then
    barFrame:Hide()
    detailFrame:Hide()
    ApplyArrowSyncTint(nil)
    return
  end

  RefreshLocalState()
  ApplyBarPosition()
  local anchor = GetRXPAnchorFrame()
  if not db.docked or (anchor and anchor:IsShown()) then
    barFrame:Show()
  else
    barFrame:Hide()
    if detailFrame then detailFrame:Hide() end
  end

  local status, issues, inProgress = ComputeIssues()
  currentStatus = status
  currentIssues = issues
  currentInProgress = inProgress

  -- Determine Red (HOLD) vs Green (GO) arrow tint ONLY from active movement/progress holds
  -- (Step Behind, Collection Hold, Forgotten Turn-In, Guide Mismatch).
  -- If this character has ANY "GO" catch-up task, prefer GREEN ("GO") so both windows can NEVER deadlock on RED!
  local hasHold, hasGo = false, false
  for i = 1, #issues do
    if issues[i].role == "HOLD" then
      hasHold = true
    elseif issues[i].role == "GO" then
      hasGo = true
    end
  end
  local arrowRole = nil
  if hasGo then
    arrowRole = "GO"
  elseif hasHold then
    arrowRole = "HOLD"
  end
  ApplyArrowSyncTint(arrowRole)

  local function SetBorder(r, g, b, a)
    if barFrame.SetBackdropBorderColor then
      barFrame:SetBackdropBorderColor(r, g, b, a)
    end
  end

  -- Always render active RestedXP guide category on the top strip (solo or duo!)
  if catText then
    local grp = localState.group or ""
    if grp == "" then
      catText:SetText("|cff778899Guide Category:|r |cff667788(none)|r")
    else
      local isDualBoxCat = string.find(string.lower(grp), "dualbox", 1, true) ~= nil
      if isDualBoxCat then
        catText:SetText("|cff7dd3fcCat:|r |cff4ade80" .. grp .. "|r")
      else
        catText:SetText("|cfffbbf24Cat:|r |cfffbbf24" .. grp .. "|r")
      end
    end
  end

  if status == "DISCONNECTED" then
    statusDot:SetColorTexture(0.5, 0.5, 0.55, 1)
    SetBorder(0.25, 0.28, 0.35, 0.95)
    local narrow = (barFrame:GetWidth() or 275) < 252
    statusText:SetText(narrow and "|cff9999aaWaiting for party...|r" or "|cff9999aaDualBox Sync: Waiting for party...|r")
    xpText:SetText("")
  elseif status == "SYNCED" then
    statusDot:SetColorTexture(0.2, 0.85, 0.35, 1)
    SetBorder(0.2, 0.65, 0.3, 0.95)
    statusText:SetText(string.format("|cff55ee77SYNCED|r • %s (Step %d)", GetDistinctPeerName(peerState.name), peerState.step))
  elseif status == "GUIDE_MISMATCH" then
    statusDot:SetColorTexture(0.95, 0.25, 0.25, 1)
    SetBorder(0.9, 0.25, 0.25, 1)
    local mmLabel = (peerState.group and peerState.group ~= "" and peerState.group ~= localState.group)
      and (peerState.group .. " / " .. peerState.guide)
      or peerState.guide
    statusText:SetText("|cffff5555GUIDE MISMATCH:|r " .. mmLabel)
  elseif status == "FORGOTTEN_TURNIN" then
    statusDot:SetColorTexture(1.0, 0.2, 0.2, 1)
    SetBorder(1.0, 0.25, 0.25, 1)
    statusText:SetText(issues[1].color .. issues[1].text .. "|r")
  elseif status == "MISSED_ACCEPT" then
    statusDot:SetColorTexture(1.0, 0.55, 0.15, 1)
    SetBorder(0.95, 0.55, 0.15, 1)
    statusText:SetText(issues[1].color .. issues[1].text .. "|r")
  elseif status == "COLLECTION_HOLD" or status == "STEP_BEHIND" then
    statusDot:SetColorTexture(1.0, 0.8, 0.2, 1)
    SetBorder(0.95, 0.75, 0.2, 1)
    statusText:SetText(issues[1].color .. issues[1].text .. "|r")
  end

  -- Play sound AT MOST ONCE per distinct unresolved critical issue (only if user opted in)
  if db.soundEnabled and #issues > 0 then
    local top = issues[1]
    if (top.kind == "FORGOTTEN_TURNIN" or top.kind == "MISSED_ACCEPT" or top.kind == "GUIDE_MISMATCH")
       and not alertedKeys[top.key] and (GetTime() - lastSoundAt > SOUND_COOLDOWN) then
      alertedKeys[top.key] = true
      lastSoundAt = GetTime()
      if PlaySound then pcall(PlaySound, 8959) end
    end
  end

  -- Buff badges & XP delta
  local bothWF = localState.hasWellFed and (not peerState or peerState.hasWellFed)
  local anyWF = localState.hasWellFed or (peerState and peerState.hasWellFed)
  wfBadge:SetText(bothWF and "|cff44ee66WF|r" or (anyWF and "|cffffcc33WF|r" or "|cffff5555WF|r"))

  local bothSB = localState.hasSleepBag and (not peerState or peerState.hasSleepBag)
  local anySB = localState.hasSleepBag or (peerState and peerState.hasSleepBag)
  sbBadge:SetText(bothSB and "|cff44ee66SB|r" or (anySB and "|cffffcc33SB|r" or "|cff777788SB|r"))

  if peerState and status ~= "DISCONNECTED" then
    if localState.level == peerState.level then
      local diff = localState.xp - peerState.xp
      local col = math.abs(diff) > (localState.xpMax * 0.12) and "|cffff9933" or "|cffaaaaaa"
      xpText:SetText(string.format("%s%s%s|r", col, diff >= 0 and "+" or "-", FormatXP(diff)))
    else
      xpText:SetText(string.format("|cffffcc66L%d/%d|r", localState.level, peerState.level))
    end
  end

  expandBtn:SetText(db.detailsOpen and "^" or "v")

  if db.detailsOpen and barFrame:IsShown() then
    detailFrame:Show()
    detailFrame.scopeBtn:SetText(db.guideOnly and "GuideOnly" or "AllQuests")
    detailFrame.magBtn:SetText(db.magneticHard and "Mag:HARD" or "Mag:Soft")
    detailFrame.sndBtn:SetText(db.soundEnabled and "Snd:On" or "Snd:Off")

    if peerState and status ~= "DISCONNECTED" then
      detailHeader:SetText(string.format("|cff66ccff%s|r L%d (Step %d/%d)  vs  |cffffcc66%s|r L%d (Step %d/%d)",
        localState.name, localState.level, localState.step, localState.stepTotal,
        peerState.name, peerState.level, peerState.step, peerState.stepTotal))
    else
      detailHeader:SetText("|cff9999aaGroup with your other account running RXP DualBox Sync.|r")
    end

    local shown = 0
    for i = 1, #detailRows do
      local row = detailRows[i]
      local iss = issues[i]
      if iss then
        shown = shown + 1
        row.txt:SetText(iss.color .. "• " .. iss.text .. "|r")
        if iss.action then
          row.btn:SetText(iss.actionLabel or "Fix")
          row.btn:SetScript("OnClick", function() RunIssueAction(iss) end)
          row.btn:Show()
        else
          row.btn:Hide()
        end
        if iss.canIgnore and iss.qid and iss.qid > 0 then
          row.ignBtn:SetScript("OnClick", function() IgnoreQuest(iss.qid, iss.text) end)
          row.ignBtn:Show()
        else
          row.ignBtn:Hide()
        end
        row:Show()
      else
        row:Hide()
      end
    end

    if shown == 0 then
      detailRows[1].txt:SetText(status == "SYNCED" and "|cff55ee77All guide quests & steps are in sync!|r" or "|cff888899No active partner detected yet.|r")
      detailRows[1].btn:Hide()
      detailRows[1].ignBtn:Hide()
      detailRows[1]:Show()
      shown = 1
    end

    detailFrame:SetHeight(62 + shown * 21)
  else
    detailFrame:Hide()
  end
end

-- ============================================================================
-- Events & Slash Commands
-- ============================================================================

local evtFrame = CreateFrame("Frame")
evtFrame:RegisterEvent("ADDON_LOADED")
evtFrame:RegisterEvent("PLAYER_ENTERING_WORLD")
evtFrame:RegisterEvent("CHAT_MSG_ADDON")
evtFrame:RegisterEvent("GROUP_ROSTER_UPDATE")
evtFrame:RegisterEvent("QUEST_LOG_UPDATE")
evtFrame:RegisterEvent("QUEST_ACCEPTED")
evtFrame:RegisterEvent("QUEST_TURNED_IN")
evtFrame:RegisterEvent("PLAYER_XP_UPDATE")
evtFrame:RegisterEvent("PLAYER_LEVEL_UP")
evtFrame:RegisterEvent("UNIT_AURA")
evtFrame:RegisterEvent("ZONE_CHANGED_NEW_AREA")

evtFrame:SetScript("OnEvent", function(_, event, arg1, arg2, arg3, arg4)
  if event == "ADDON_LOADED" and arg1 == ADDON_NAME then
    RXPDualBoxSyncDB = RXPDualBoxSyncDB or {}
    for k, v in pairs(defaults) do
      if RXPDualBoxSyncDB[k] == nil then
        RXPDualBoxSyncDB[k] = (type(v) == "table") and {} or v
      end
    end
    -- Migrate v1.2.0/1.2.1 users to silent default once
    if not RXPDualBoxSyncDB.migrated122 then
      RXPDualBoxSyncDB.soundEnabled = false
      RXPDualBoxSyncDB.guideOnly = true
      RXPDualBoxSyncDB.migrated122 = true
    end
    if not RXPDualBoxSyncDB.pos or not RXPDualBoxSyncDB.pos.point then
      RXPDualBoxSyncDB.pos = { point = "TOP", relativePoint = "TOP", x = 0, y = -120 }
    end
    db = RXPDualBoxSyncDB
    RegisterPrefix(PREFIX)
    CreateUI()
    C_Timer.After(1.5, function()
      InstallMagneticHook()
      Sync:EvaluateAndRender()
      Sync:SendPing()
    end)
    C_Timer.NewTicker(KEEPALIVE_INTERVAL, function()
      if not db or not db.enabled then return end
      local now = GetTime()
      for sender, byId in pairs(chunkBuffers) do
        for mid, buf in pairs(byId) do
          if now - (buf.t or 0) > 20 then byId[mid] = nil end
        end
      end
      Sync:BroadcastState(false)
      Sync:EvaluateAndRender()
    end)
    C_Timer.NewTicker(1.0, function()
      if not db or not db.enabled then return end
      local curStep = (RXPCData and RXPCData.currentStep) or 0
      local curGuide = (RXPCData and RXPCData.currentGuideName) or ""
      if curStep ~= lastObservedStep or curGuide ~= lastObservedGuide then
        lastObservedStep = curStep
        lastObservedGuide = curGuide
        ScheduleBroadcast()
      elseif next(pendingSince) ~= nil then
        Sync:EvaluateAndRender()
      end
    end)
    return
  end

  if not db then return end

  if event == "CHAT_MSG_ADDON" then
    local prefix, msg, _, sender = arg1, arg2, arg3, arg4
    if prefix ~= PREFIX or not msg then return end
    if IsSelfSender(sender) then return end
    local sShort = GetShortName(sender)
    local myGUID = GetSelfGUID()

    local pingGuid = msg:match("^PING:(.*)$")
    if msg == "PING" or pingGuid then
      if pingGuid and pingGuid ~= "" and pingGuid == myGUID then return end
      Sync:BroadcastState(true)
      return
    end
    local aliveGuid, aliveSig = msg:match("^ALIVE:([^:]+):?(.*)$")
    if msg == "ALIVE" or aliveGuid then
      if aliveGuid and aliveGuid ~= "" and aliveGuid == myGUID then return end
      if peerState then
        lastPeerTime = GetTime()
        -- Self-healing: if partner's state signature changed (a chunk was dropped), request immediate resync!
        if aliveSig and aliveSig ~= "" and peerState.stateSig ~= aliveSig and (GetTime() - lastAutoPingAt > 4.0) then
          lastAutoPingAt = GetTime()
          local ch, tgt = GetCommRoute()
          if ch then SendAddonMsg(PREFIX, "PING:" .. myGUID, ch, tgt) end
        end
      elseif (GetTime() - lastAutoPingAt > 4.0) then
        lastAutoPingAt = GetTime()
        local ch, tgt = GetCommRoute()
        if ch then SendAddonMsg(PREFIX, "PING:" .. myGUID, ch, tgt) end
      end
      return
    end

    local msgId, idx, total, piece = msg:match("^C:(%d+):(%d+):(%d+):(.*)$")
    if msgId then
      idx, total = tonumber(idx), tonumber(total)
      chunkBuffers[sShort] = chunkBuffers[sShort] or {}
      local buf = chunkBuffers[sShort][msgId]
      if not buf then
        buf = { total = total, received = 0, parts = {}, t = GetTime() }
        chunkBuffers[sShort][msgId] = buf
      end
      if not buf.parts[idx] then
        buf.parts[idx] = piece
        buf.received = buf.received + 1
      end
      if buf.received >= buf.total then
        local full = table.concat(buf.parts)
        chunkBuffers[sShort][msgId] = nil
        local decoded = DeserializeState(full, sender)
        if decoded then
          -- Authoritative self-echo guard: never accept packets carrying our own UnitGUID!
          if decoded.guid and decoded.guid ~= "" and myGUID ~= "" and decoded.guid == myGUID then
            return
          end
          peerState = decoded
          lastPeerTime = GetTime()
          Sync:EvaluateAndRender()
        end
      end
    end
  elseif event == "QUEST_TURNED_IN" then
    local qid = tonumber(arg1)
    if qid then
      local q = localState.quests[qid]
      local title = (q and q.title) or ("Quest " .. qid)
      localState.recentTurnins[qid] = { title = title, time = GetTime() }
    end
    ScheduleBroadcast()
  elseif event == "UNIT_AURA" then
    if arg1 == "player" and ScanLocalBuffs() then
      ScheduleBroadcast()
    end
  elseif event == "GROUP_ROSTER_UPDATE" or event == "PLAYER_ENTERING_WORLD" then
    C_Timer.After(0.8, function()
      InstallMagneticHook()
      Sync:SendPing()
      Sync:EvaluateAndRender()
    end)
  else
    ScheduleBroadcast()
  end
end)

SLASH_RXPDBSYNC1 = "/rxpsync"
SlashCmdList["RXPDBSYNC"] = function(msg)
  local cmd, rest = (msg or ""):match("^%s*(%S*)%s*(.-)%s*$")
  cmd = (cmd or ""):lower()
  if cmd == "toggle" then
    db.enabled = not db.enabled
    print("|cff66ccff[RXP DualBox Sync]|r " .. (db.enabled and "Enabled" or "Disabled"))
    Sync:EvaluateAndRender()
  elseif cmd == "scope" then
    db.guideOnly = not db.guideOnly
    print("|cff66ccff[RXP DualBox Sync]|r Scope: " .. (db.guideOnly and "|cff55ee77Guide Quests Only|r" or "|cffffcc33All Quests|r"))
    Sync:EvaluateAndRender()
  elseif cmd == "magnetic" or cmd == "mag" then
    db.magneticHard = not db.magneticHard
    print("|cff66ccff[RXP DualBox Sync]|r Magnetic Hold: " .. (db.magneticHard and "|cffff9933HARD|r" or "|cff55ee77SOFT|r"))
    Sync:EvaluateAndRender()
  elseif cmd == "sound" then
    db.soundEnabled = not db.soundEnabled
    print("|cff66ccff[RXP DualBox Sync]|r Alert sound: " .. (db.soundEnabled and "ON" or "OFF"))
  elseif cmd == "arrow" then
    db.arrowTint = not db.arrowTint
    lastArrowRole = "__FORCE__"
    print("|cff66ccff[RXP DualBox Sync]|r Hold Arrow Tint (Red/Green): " .. (db.arrowTint and "|cff55ee77ON|r" or "|cffaaaaaaOFF|r"))
    Sync:EvaluateAndRender()
  elseif cmd == "detach" then
    db.docked = false
    ApplyBarPosition()
    print("|cff66ccff[RXP DualBox Sync]|r Detached — drag the bar anywhere.")
  elseif cmd == "dock" then
    db.docked = true
    ApplyBarPosition()
    print("|cff66ccff[RXP DualBox Sync]|r Docked to RXPFrame.")
  elseif cmd == "details" then
    db.detailsOpen = not db.detailsOpen
    Sync:EvaluateAndRender()
  elseif cmd == "ping" then
    Sync:SendPing()
    print("|cff66ccff[RXP DualBox Sync]|r Pinged partner.")
  elseif cmd == "unignore" then
    db.ignoredQuests = {}
    print("|cff66ccff[RXP DualBox Sync]|r Cleared all ignored quests.")
    Sync:BroadcastState(true)
    Sync:EvaluateAndRender()
  elseif cmd == "partner" then
    db.manualPartner = (rest ~= "") and rest or nil
    print("|cff66ccff[RXP DualBox Sync]|r Manual whisper partner: " .. (db.manualPartner or "cleared"))
    Sync:SendPing()
  else
    print("|cff66ccff[RXP DualBox Sync]|r Commands: /rxpsync toggle | scope | details | arrow | magnetic | sound | ping | dock | detach | unignore | partner <Name>")
  end
end
