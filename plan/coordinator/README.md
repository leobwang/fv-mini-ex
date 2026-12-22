# Coordinator scripts

The scripts and workflow definitions the v3 build (plan/BUILD_SPEC.md) was run with, so a new
session can continue the same way. They are coordinator tools, not part of the learner-facing
repo. Python scripts find the repo root from their own location; scratch files go in
`/tmp/fv-mini-ex-scratch` (workflow arg `scratch`), never in the repo.

| File | What it does |
|---|---|
| `topic_args.sh <lang> <NN_topic> [limit]` | prints the `build-topic` workflow args (the catalog entries of a topic that have no folder yet) |
| `topic_entries.py <lang> <NN_topic>` | the same entries as JSON, with which already exist |
| `build-topic.workflow.js` | one topic: pilot (warm-ups + first medium + learner run + topic conventions), then per problem writer → worktree review → fix → learner (hards) → fix (BUILD_SPEC §8, Appendix A). Run it with the Workflow tool (`scriptPath`) and the args from `topic_args.sh`; Lean uses limit 6, Dafny/Verus 8 |
| `topic_state.py <lang> <NN_topic> <scratch> <runId>[,…] [--output FILE]` | after every build-topic run (finished or stopped): reads the journals of all the topic's runs, prints the args for a run that continues at each problem's first unfinished stage, and writes the merged result for `process_topic.py`. Use it instead of `resumeFromRunId`, which reruns finished agents |
| `process_topic.py <merged output.json> [--commit]` | after `topic_state.py` reports a topic finished: summary, reruns every §12 check for the built IDs, and with `--commit` (only if all pass) writes the conventions block into the catalog topic file, the change-log rows for reshaped/dropped entries, SYLLABUS statuses, stages the folders plus only these IDs' specs.json keys, and commits |
| `stage_specs.py <lang> ID…` | stages `<lang>/specs.json` = HEAD + just these IDs' entries (other workflows may have frozen in-flight IDs) |
| `set_status.py <lang> <STATUS> ID…` | SYLLABUS status column |
| `put_conventions.py <topic file> <conventions.md>` | replaces the catalog topic file's placeholder with the conventions section |
| `changelog.py <lang> 'ID\|change\|reason'…` | appends catalog change-log rows |
| `gen_syllabus.py` | generated the per-problem SYLLABUS tables from the catalog (Phase 0 B2; one-shot) |
| `convert-guides.workflow.js` | Phase 1: converted the 198 existing Dafny/Verus problems (writer → audit → fix) |
| `spec-fixes.workflow.js` | applied the user-approved spec changes to existing problems (fixer → review → refix) |
| `annotation-effects.workflow.js` | Phase 1 step 6: ANNOTATION_EFFECTS rows, each verified by probe |
| `journal_extract.py <journal.jsonl>` | pulls spec requests and quality findings out of a workflow journal |

Never trust an agent's "passes": `process_topic.py` reruns the checks itself and refuses to commit
on any failure.
