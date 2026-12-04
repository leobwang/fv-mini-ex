export const meta = {
  name: 'spec-fixes',
  description: 'Apply user-approved spec/BANNED changes to existing Dafny/Verus problems, then adversarially confirm each weakness is closed',
  phases: [{ title: 'Fix' }, { title: 'Review' }, { title: 'Refix' }],
}
const REPO = args.repo || '/home/leobwang/code/learn/fv-mini-ex'
const SCRATCH = args.scratch || '/tmp/fv-mini-ex-scratch'  // per-agent probe files; never inside the repo
const EXT = { dafny: '.dfy', verus: '.rs' }
const VERIFY = {
  dafny: `${REPO}/.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`,
  verus: `${REPO}/.toolchain/verus/verus --crate-type=lib --no-cheating --rlimit 10 --expand-errors <file>`,
}
const FIX_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' }, all_pass: { type: 'boolean' },
    change: { type: 'string', description: 'one-line summary of the spec/BANNED change, for the catalog change log' },
    shortcut_closed: { type: 'string', description: 'the shortcut that used to pass and the verifier line now' },
    check_lines: { type: 'array', items: { type: 'string' } }, notes: { type: 'string' },
  },
  required: ['id', 'all_pass', 'change', 'shortcut_closed', 'check_lines', 'notes'],
}
const REVIEW_SCHEMA = {
  type: 'object',
  properties: { id: { type: 'string' }, findings: { type: 'array', items: { type: 'object', properties: {
    severity: { type: 'string', enum: ['spec', 'major', 'minor'] }, text: { type: 'string' } }, required: ['severity', 'text'] } } },
  required: ['id', 'findings'],
}
function fixPrompt(it, issues) {
  return `The user APPROVED a spec change to an existing problem of the fv-mini-ex repository (${REPO}, branch main): ${it.lang} ${it.id} at ${it.folder}/. Approved change: ${it.change}
Background: the problem's audit notes are in plan/phase1-findings.md (search for "${it.lang} ${it.id}") and its catalog entry is "#### ${it.id} " in ${it.catalog || 'plan/catalog/' + it.lang + '.md'}. Read DESIGN.md §4, §5, §9 and §13, plan/BUILD_SPEC.md §3, §12 and §14, and all four files of the folder.
Do:
1. Make the change in problem${EXT[it.lang]} AND solution${EXT[it.lang]} so their spec regions stay byte-identical to each other. Keep the solution passing at the strict limit. Never put a problem ID inside a spec region.
2. Update GOAL, SKELETON (re-measure every checkpoint you touch), HINTS, guide${EXT[it.lang]} and cheatsheet.md wherever they mention what changed. Keep the guide's experiments valid (guide_sync checks every row).
3. Run: ./check --freeze ${it.lang} ${it.id}   (per-ID, locked; the only file outside the folder you may change)
   then ./check ${it.lang} ${it.id} (TODO), ./check --stubs ${it.lang} ${it.id} (PASS), ./check --solutions ${it.lang} ${it.id} (PASS), python3 tools/guide_sync.py ${it.lang} ${it.id} (OK).
4. Show that the weakness is closed: run the shortcut that used to pass (from the audit notes) against the new spec, in a scratch copy under ${SCRATCH}/specfix-${it.lang}-${it.id}/ (verifier: ${VERIFY[it.lang]}; for BANNED changes, confirm ./check reports the banned name on a problem copy in a git worktree, or call check.banned_hits from python).
Edit nothing else in the repo (other agents work in this checkout). If the approved change cannot work at the pinned version, make the closest change that closes the same weakness and explain it.${issues ? `\n\nFIX PASS: an independent reviewer found these issues with your change; fix every real one and rerun every check:\n${issues}` : ''}`
}
function reviewPrompt(it) {
  const wt = `${REPO}/../wt-specrev-${it.lang}-${it.id}`
  return `You adversarially review a just-made spec change to ${it.lang} ${it.id} (${it.folder}/) in the fv-mini-ex repository (${REPO}). Approved change: ${it.change}. Audit notes: plan/phase1-findings.md ("${it.lang} ${it.id}"). Assume the change is incomplete.
Work in your own worktree (others work in the main checkout):
  cd ${REPO} && git worktree add ${wt} HEAD  (retry on a lock)
  ln -s ${REPO}/.toolchain ${wt}/.toolchain
  rm -rf ${wt}/${it.folder} && cp -r ${REPO}/${it.folder} ${wt}/${it.folder} && cp ${REPO}/${it.lang}/specs.json ${wt}/${it.lang}/specs.json
Afterwards: cd ${REPO} && git worktree remove --force ${wt}
1. Rerun ./check, --stubs, --solutions and tools/guide_sync.py for ${it.id} in the worktree.
2. Retry the old shortcut and at least two other wrong or trivial solutions in the worktree's problem${EXT[it.lang]}; each must fail ./check (or be reported as banned).
3. Tier honesty (BUILD_SPEC §12 items 6 and 6a).
4. Read GOAL, SKELETON, hints and cheatsheet: anything now false or inconsistent with the new spec?
Return findings with evidence; severity "spec" if a wrong solution still passes.`
}
const items = args.items
const out = await pipeline(items,
  (it) => agent(fixPrompt(it, null), { label: `fix ${it.lang} ${it.id}`, phase: 'Fix', schema: FIX_SCHEMA }),
  (f, it) => agent(reviewPrompt(it), { label: `review ${it.lang} ${it.id}`, phase: 'Review', schema: REVIEW_SCHEMA }).then(r => ({ f, r })),
  async (x, it) => {
    const real = (x.r ? x.r.findings : []).filter(g => g.severity !== 'minor')
    if (!real.length && x.f && x.f.all_pass) return { it, f: x.f, r: x.r, refix: null }
    const issues = real.map((g, i) => `${i + 1}. [${g.severity}] ${g.text}`).join('\n') || 'Your checks did not all pass; make them pass.'
    const refix = await agent(fixPrompt(it, issues), { label: `refix ${it.lang} ${it.id}`, phase: 'Refix', schema: FIX_SCHEMA })
    return { it, f: x.f, r: x.r, refix }
  })
return out.filter(Boolean).map(o => ({ lang: o.it.lang, id: o.it.id, change: (o.refix || o.f || {}).change, all_pass: (o.refix || o.f || {}).all_pass, shortcut: (o.refix || o.f || {}).shortcut_closed, review: o.r ? o.r.findings : null, refixed: !!o.refix }))
