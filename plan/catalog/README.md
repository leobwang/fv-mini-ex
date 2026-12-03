# Catalog

Generated 2026-12-02 by a catalog run: per topic, one agent drafted the problem list and probed every feature at the pinned toolchains, an independent reviewer revised it, then a per-language integration pass removed cross-topic duplicates. Edited by hand from then on (each file has a change log).

| File | Easy | Medium | Hard |
|---|---|---|---|
| [lean.md](lean.md) | 66 | 217 | 120 |
| [dafny.md](dafny.md) | 145 | 286 | 161 |
| [verus.md](verus.md) | 152 | 284 | 160 |

Lean counts are new problems only (topics 11–28 plus the two topic-07 additions). Dafny/Verus counts are the full tracks after v3, existing problems included.

[shared.md](shared.md): 49 shared problems.

## Known inconsistencies

These entries have a time estimate outside their tier's band (DESIGN §2): easy 1–3 min, medium
5–20 min, hard 30 min–2 h. Fix the tier or the estimate when the topic is built, and log it in the
change log:

- Lean H124 (hard, 15–20 min)
- Dafny H018 (hard, 15–20 min)
- Dafny H073 (hard, 15–20 min)
- Dafny M138 (medium, 2–3 min)
- Dafny M222 (medium, 60–90 min)
- Dafny M235 (medium, 40–75 min)
- Verus M060 (medium, 30–60 min)
- Verus H049 (hard, 15–20 min)
- Verus M203 (medium, 40–70 min)

## How to use

- **Topic files.** Read `<lang>.md` for the index, then one topic file at a time, e.g.
  `dafny/11_distributed_protocols.md`. Each topic file is 40–70 KB: search for its `#### <ID>`
  heading rather than reading it whole.
- **Shared-problem cells.** In `shared.md`:
  - `existing Hnnn` means a Lean problem that already exists and only needs the `[Rnn]` tag;
  - `old Mnn` means an existing Dafny/Verus problem: use its new ID from the old → new table;
  - `NEW: re-add …` means the integration pass removed that entry as a near-duplicate, and the
    shared set needs it back.
- **Probe names.** Features-checked tables and notes cite probe files (`p01_…`, `r1_…`, some with
  `/private/tmp/…/scratchpad/…` paths). They were the catalog run's scratch files on the planning
  machine and are not in the repo. Treat each as a record of what was checked, and re-probe at the
  topic pilot (BUILD_SPEC §8.1).
