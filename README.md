# RXP DualBox Sync

A lightweight dual-box companion HUD for **RestedXP Guides** (WoW Forever, Classic Era, and TBC Anniversary) that keeps two characters synchronized while leveling together — **zero edits to RestedXP required** and **no guide routes bundled**.

Requires [RestedXP Guides](https://www.curseforge.com/wow/addons/restedxp-guide). Pairs cleanly with [`RXPSmartSkip`](https://github.com/RelevantJesse/RXPSmartSkip).

## Features

- **Shared-Guide Quest Intersection & Future-Step Guard**
  - Compares only quests present in *both* characters' compiled RestedXP guides, automatically ignoring race/class-exclusive quests and quests whose `.accept` step hasn't been reached yet.
- **Live Quest Parity, Step Sync & Collection Holds**
  - Flags missing quests (with 1-click **Share**), forgotten turn-ins, step-behind deltas, and collection mismatches (`You DONE | Partner 3/6`).
- **Red (`HOLD`) / Green (`GO`) Waypoint Arrow Tint**
  - Tints RestedXP's arrow **RED** when you should wait for your partner or **GREEN** when you need to catch up (prioritizing `GO` so both windows never deadlock on red).
- **Optional Magnetic Hold**
  - Visual soft warning by default (`SOFT`), or optional hard step-lock (`HARD`) with transition grace so neither character races ahead.
- **XP Parity Delta & WoW Forever Buff Watch**
  - Tracks live XP gap between both characters plus Well Fed (`WF`) and Cozy Sleeping Bag (`SB`) buff status.
- **Zero-Spam Delta Comms & Race/Class-Invariant Step Mapping**
  - Syncs over party addon messages (or whisper fallback via `/rxpsync partner <Name>`).

## Slash Commands

- `/rxpsync` — Show command help
- `/rxpsync toggle` — Enable / disable the Sync HUD
- `/rxpsync scope` — Toggle `Guide Quests Only` vs `All Quests`
- `/rxpsync details` — Toggle the details drawer
- `/rxpsync arrow` — Toggle Red/Green hold arrow tinting
- `/rxpsync magnetic` — Toggle `SOFT` vs `HARD` step-hold mode
- `/rxpsync sound` — Toggle sound alerts
- `/rxpsync ping` — Send a manual sync ping to your partner
- `/rxpsync dock` / `detach` — Dock under `RXPFrame` or drag freely
- `/rxpsync unignore` — Clear all ignored quest alerts
- `/rxpsync partner <Name>` — Set or clear a manual whisper sync partner
