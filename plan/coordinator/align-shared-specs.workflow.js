export const meta = {
  name: 'align-shared-specs',
  description: 'Fix nine shared rows whose specs do not match across languages, each fix reviewed independently',
  phases: [{ title: 'Fix' }, { title: 'Review' }, { title: 'Refix' }],
}
const REPO = '/home/leobwang/code/learn/fv-mini-ex'
const S = args.scratch  // required: a scratch directory
const T = [
  ['verus', 'H061', 'R28', 'Freeze the rank clause: add a frozen `spec fn ranked(&self) -> bool` (a non-root has a smaller rank than its parent; max_rank bounds every rank, if the solution uses it so) and ensure it in new, find, link and union. wf() stays the learner\'s hole.'],
  ['dafny', 'H067', 'R34', 'Freeze "network = sequential scan": move the statement of SkIsScan into the spec region with a hole as its body. State associativity of the combine operator there too, as a frozen lemma with an empty body if Dafny proves it by itself (a check, not an exercise).'],
  ['verus', 'H071', 'R34', 'Freeze "the network computes the same prefixes as the sequential scan": add a frozen sequential-scan spec fn over (g, p) pairs and a frozen statement that the Kogge-Stone network output equals it (the existing milestone ks_span is close). State associativity of comb there too, as a frozen proof fn with an empty body if it is automatic.'],
  ['verus', 'M210', 'R35', 'Freeze the forwarding clause in load\'s ensures: either some i has stores[i] == (a, r) with no later store to a, or no store goes to a and r == mem[a]. Keep r == view()[a]. See Dafny M291 for the shape.'],
  ['verus', 'H086', 'R40', 'Freeze the converse of search: `forall|v: u64| #[trigger] flat(*self).contains((k, v)) ==> r == Some(v)`, so the contract is a full equivalence.'],
  ['verus', 'M163', 'R41', 'Freeze "the filter of a key set is the union of single-key filters": add to wf the converse conjunct that every set bit is a hash of some inserted key. Then a filter with all bits set must fail.'],
  ['verus', 'M189', 'R52', 'Freeze "adding a rule to a layer never revokes access" for the whole stack: a frozen proof fn with allowed(stack with the layer) implies allowed(the same stack with one more rule in that layer).'],
  ['dafny', 'M182', 'R54', 'Freeze "an early-exit compare leaks": a frozen ghost early-exit compare that returns its access trace, and a lemma giving two inputs of equal public length with the same answer and different traces. Keep it short.'],
  ['verus', 'M180', 'R54', 'Freeze "an early-exit compare leaks": a frozen spec early-exit compare trace and a proof fn giving two inputs of equal public length with the same answer and different traces. Keep it short.'],
  ['dafny', 'M191', 'R60', 'Freeze the buy side: lemma BuyKeepsLedger (a buy appends a lot and keeps cash == realized - Cost(lots), Pos grows by qty, Live is kept), as a hole.'],
  ['dafny', 'H150', 'R69', 'Make Extract\'s contract say that the path is the parent walk (or at least that its points are tree nodes linked by parent), if that keeps the problem within its time band; otherwise add to the GOAL the sentence Verus H149 has, that the contract does not say the points are nodes of the tree, and say which you did.'],
  ['verus', 'H160', 'R64', 'Freeze "the queue stays sorted": add `final(self).q.wf(),` to the ensures of run_until, right after `final(self).wf(),` (Queue::wf already says sorted), and to Sim::schedule for symmetry if the solution still verifies there. Say it in the GOAL. Tested before on a scratch copy for run_until: no change to the proofs. Recheck every SKELETON checkpoint, since leaving part 1 out of wf() now fails on the new clause too.'],
  ['dafny', 'H157', 'R67', 'Freeze "when every prediction was right, the current state equals the authoritative state", also for frames not confirmed yet: a frozen lemma PredictedRight(step, s0, b, k, rem) that requires IsBehavior(step, s0, b), k < |b|, WF(b[k]) and rem == b[k].R + b[k].P (the true remote inputs are the predicted ones) and ensures b[k].cur == Sim(step, s0, b[k].L, rem), as a hole. Keep the existing clauses. Its statement hints at one conjunct of the learner\'s Inv: choose names, place and wording so that it reads as a goal, not as a hint, and adjust the HINTS and SKELETON so the hard part (finding the rest of Inv) stays with the learner. Lean H235 predicted_correct shows the shape.'],
].filter(t => !args.only || args.only.includes(`${t[0]} ${t[1]}`))
let active = 0; const q = []
const next = () => { if (active < (args.limit || 2) && q.length) { active++; const { f, ok, no } = q.shift(); f().then(ok, no).finally(() => { active--; next() }) } }
const slot = f => new Promise((ok, no) => { q.push({ f, ok, no }); next() })
const RULES = `Never run a recursive delete (rm -r, rm -rf, find -delete): it can stop the session. Never commit. Memory is tight: run one check at a time with -j 1, and if a command says it was not started because of memory, wait and retry.`
const FIX = { type: 'object', required: ['id', 'changed', 'all_pass', 'check_lines', 'notes'], properties: { id: { type: 'string' }, changed: { type: 'string', description: 'the exact frozen text added or changed, and the time estimate if changed' }, all_pass: { type: 'boolean' }, check_lines: { type: 'array', items: { type: 'string' } }, notes: { type: 'string' } } }
const REV = { type: 'object', required: ['id', 'findings'], properties: { id: { type: 'string' }, findings: { type: 'array', items: { type: 'object', required: ['severity', 'text'], properties: { severity: { type: 'string', enum: ['spec', 'major', 'minor'] }, text: { type: 'string' } } } } } }
const fixPrompt = ([l, id, row, what], issues) => `Fix the frozen spec of ${l} ${id} in the fv-mini-ex repository (${REPO}, branch main, work in this checkout; other agents edit other folders). It is a v3 problem, so its spec may change. Shared row ${row} in plan/catalog/shared.md requires the same language-neutral statement in all three languages, and this problem misses a clause.
Change: ${what}
Read the row, DESIGN.md §4, §5, §7, §9, §13 (§12 for Lean), the problem's four files and the sibling problems of the row in the other languages. Make the smallest change that states the clause; keep everything else, the tier and its time band. Add no hole that automation closes unless it is meant as a frozen check. Edit only this problem's folder, plus ./check --freeze ${l} ${id}. Never write a problem ID inside a spec region. Then bring GOAL, SKELETON checkpoints, hints, guide, cheatsheet and solution in line, and re-measure every checkpoint or row you touch on the real tools.
Finish with: ./check --freeze ${l} ${id}; ./check ${l} ${id} -> TODO; ./check --stubs ${l} ${id} -> PASS; ./check --solutions ${l} ${id} -> PASS; python3 tools/guide_sync.py ${l} ${id} -> OK. Scratch files go in ${S}/align-${l}-${id}/. ${RULES}${issues ? `\n\nTHIS IS A SECOND PASS. An independent reviewer found:\n${issues}\nFix every real point; if one is wrong, say why in notes.` : ''}`
const revPrompt = ([l, id, row, what], f) => `Review a spec change to ${l} ${id} (shared row ${row}) in ${REPO}. You did not write it; assume it has a flaw. Do not edit the repo. Compare with git: \`git diff HEAD -- ${l}\` for its folder. Intended change: ${what}\nThe author reports: ${f.changed}
Work on copies in ${S}/align-review-${l}-${id}/ (create it) with ./check --scratch <file> (Lean: cd lean && lake env lean <file>). Check: (1) the clause of the row in plan/catalog/shared.md is now stated and not vacuous; (2) a solution that violates the clause fails, while the problem's reference solution passes; (3) each new hole left as its stub fails, unless it is a frozen check; (4) every SKELETON checkpoint, cheatsheet row, hint and GOAL sentence that the change touches is true; (5) nothing else in the frozen spec changed or got weaker; (6) the tier and time are still honest. Report only real findings with evidence. ${RULES}`
return await parallel(T.map(t => async () => {
  const n = `${t[0]} ${t[1]}`
  // args.fixed: problems whose fix pass is finished (plan/shared-spec-fixes.json); they start at the review
  const f = args && args.fixed && args.fixed.includes(n)
    ? { all_pass: true, changed: `see the entry "${n}" in ${REPO}/plan/shared-spec-fixes.json`, notes: '' }
    : await slot(() => agent(fixPrompt(t), { label: `fix ${n}`, phase: 'Fix', schema: FIX }))
  if (!f) return { t: n, stage: 'fix did not finish' }
  const r = await slot(() => agent(revPrompt(t, f), { label: `review ${n}`, phase: 'Review', schema: REV }))
  if (!r) return { t: n, stage: 'review did not finish', f }
  let g = null
  if (r.findings.length || !f.all_pass) g = await slot(() => agent(fixPrompt(t, (f.all_pass ? '' : 'The checks did not all pass.\n') + r.findings.map((x, i) => `${i + 1}. [${x.severity}] ${x.text}`).join('\n')), { label: `refix ${n}`, phase: 'Refix', schema: FIX }))
  return { t: n, row: t[2], stage: (r.findings.length || !f.all_pass) && !g ? 'refix did not finish' : 'done', pass: (g || f).all_pass, changed: f.changed, severities: r.findings.map(x => x.severity), refix: g && g.changed, notes: [f.notes, g && g.notes] }
}))