export const meta = {
  name: 'annotation-effects',
  description: 'Extend dafny/verus ANNOTATION_EFFECTS.md from the conversion suggestions; verify every new row by probe',
  phases: [{ title: 'Draft' }, { title: 'Verify' }, { title: 'Apply' }],
}
const REPO = args.repo || '/home/leobwang/code/learn/fv-mini-ex'
const SCRATCH = args.scratch || '/tmp/fv-mini-ex-scratch'  // per-agent probe files; never inside the repo
const VERIFY = {
  dafny: `${REPO}/.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`,
  verus: `${REPO}/.toolchain/verus/verus --crate-type=lib --no-cheating --rlimit 10 --expand-errors <file>`,
}
const ROWS = {
  type: 'object',
  properties: {
    rows: { type: 'array', items: { type: 'object', properties: {
      section: { type: 'string', description: 'existing or new section heading of ANNOTATION_EFFECTS.md' },
      annotation: { type: 'string' }, changes: { type: 'string', description: 'context / goal / goal list / (blank)' },
      effect: { type: 'string' }, evidence: { type: 'string', description: 'probe file path and the verifier line it printed' },
    }, required: ['section', 'annotation', 'changes', 'effect', 'evidence'] } },
  },
  required: ['rows'],
}
const VERDICTS = {
  type: 'object',
  properties: { verdicts: { type: 'array', items: { type: 'object', properties: {
    annotation: { type: 'string' }, ok: { type: 'boolean' }, correction: { type: 'string' }, evidence: { type: 'string' } },
    required: ['annotation', 'ok', 'correction', 'evidence'] } } },
  required: ['verdicts'],
}
const langs = ['dafny', 'verus']
const results = await pipeline(langs,
  (L) => agent(`You extend ${L}/ANNOTATION_EFFECTS.md in the fv-mini-ex repository (${REPO}): the shared page every ${L} guide cites for what a generic annotation changes (context / goal / goal list). Read it, DESIGN.md §13, and plan/BUILD_SPEC.md §6 step 6 and §14.
The guide writers of the Phase 1 conversion and the Phase 2 tour reported annotations their guides rely on that the page lacks: ${SCRATCH}/effects-${L}.txt (one per line, prefixed with the problem that reported it; many duplicates and near-duplicates).
${L === 'dafny' ? 'Required: a row for `{:induction false}` (BUILD_SPEC §3 item 10: a spec lemma Dafny would prove by automatic induction carries it so the stub fails; a guide lemma whose step is a recursive call needs it too, or the step is not necessary).' : ''}
Dedupe and generalize into rows for GENERIC annotations and constructs (not problem-specific facts), grouped under the page's existing sections or a few new ones. Keep the page's table format and voice. Also add, where they belong, error-message rows the suggestions mention that the page lacks. Measure every row you add with a small probe file in ${SCRATCH}/effects-${L}/ (create it), run with: ${VERIFY[L]}. Never claim an effect you did not observe at the pin. Do NOT edit any file; return the rows.`,
    { label: `draft ${L}`, phase: 'Draft', schema: ROWS }),
  (draft, L) => agent(`You adversarially verify proposed new rows for ${L}/ANNOTATION_EFFECTS.md in ${REPO}. Assume each row may be wrong or overstated. For EACH row below, write your own probe in ${SCRATCH}/effects-verify-${L}/ (create it) and run it with: ${VERIFY[L]}. Check the claimed effect, the claimed change kind (context/goal/goal list), and any quoted error text. Return a verdict per row, with a corrected effect text when it is wrong or imprecise.
Rows:
${JSON.stringify(draft.rows, null, 1)}`,
    { label: `verify ${L}`, phase: 'Verify', schema: VERDICTS }).then(v => ({ draft, v })),
  (r, L) => agent(`Apply verified rows to ${REPO}/${L}/ANNOTATION_EFFECTS.md (edit only that file). Rows (draft) and verdicts (from an independent verifier) follow. Add a row only if its verdict is ok, or use the verdict's correction when one is given and evidence supports it; drop rows the verifier refuted. Keep the page's existing structure, table format and style; put rows under the given section (create a new section only when needed). Do not repeat what the page already says. Return a short summary of what you added.
Draft: ${JSON.stringify(r.draft.rows)}
Verdicts: ${JSON.stringify(r.v.verdicts)}`,
    { label: `apply ${L}`, phase: 'Apply' }),
)
return results
