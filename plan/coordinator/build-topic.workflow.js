export const meta = {
  name: 'build-topic',
  description: 'Build one catalog topic: pilot (warm-ups + first medium + learner + conventions), then writer/review/fix/learner batches',
  phases: [{ title: 'Pilot' }, { title: 'Conventions' }, { title: 'Write' }, { title: 'Review' }, { title: 'Fix' }, { title: 'Learner' }],
}

const REPO = args.repo || '/home/leobwang/code/learn/fv-mini-ex'
const SCRATCH = args.scratch || '/tmp/fv-mini-ex-scratch'  // per-agent probe files; never inside the repo
const L = args.lang
const EXT = { lean: '.lean', dafny: '.dfy', verus: '.rs' }[L]
const EXAMPLE = {
  lean: 'lean/medium/08_quantum_computing/M126_hadamard_gate',
  dafny: 'dafny/medium/02_arrays_search_sort_partition/M020_prefix_sums',
  verus: 'verus/medium/03_vec_and_slice_algorithms/M037_prefix_sums',
}[L]
const DESIGN_FMT = L === 'lean' ? '§12' : '§13'
const EFFECTS = L === 'lean' ? 'lean/TACTIC_STATES.md' : `${L}/ANNOTATION_EFFECTS.md`
const LIMIT = args.limit || (L === 'lean' ? 6 : 12)
const tierNo = { easy: 0, medium: 1, hard: 2 }

function limiter(n) {
  let active = 0
  const q = []
  const next = () => {
    if (active >= n || q.length === 0) return
    active++
    const { f, res, rej } = q.shift()
    f().then(res, rej).finally(() => { active--; next() })
  }
  return (f) => new Promise((res, rej) => { q.push({ f, res, rej }); next() })
}
const slot = limiter(LIMIT)
// A usage limit fails every further call: after 4 failures in a row stop starting agents, so the journal
// stays clean. topic_state.py then computes what is left (args.entries[].have) for the next run.
let nulls = 0
const run = (prompt, opts) => slot(async () => {
  if (nulls >= 4) return null
  const r = await agent(prompt, opts)
  if (r == null) { nulls++; if (nulls === 4) log('4 agents failed in a row: not starting more') } else nulls = 0
  return r
})

// One run may hold entries of several topics (the shared-row problems): an entry's own topic and catalog win.
const topicOf = (e) => e.topic || args.topic
const catalogOf = (e) => e.catalog || args.catalog
const folderOf = (e) => e.tier === 'easy' ? `${L}/easy/${e.id}_${e.slug}` : `${L}/${e.tier}/${topicOf(e)}/${e.id}_${e.slug}`

const VERIFY = {
  lean: `cd ${REPO}/lean && lake env lean <file>   (any path works; put probe files in your scratch dir)`,
  dafny: `cd ${REPO} && ./check --scratch <file> (learner settings, verifier only; any path). Learner-facing text (guide HOW TO USE, cheatsheet, SKELETON) tells the learner to try checkpoints on a copy with \`tools/check-file <copy>\` (same as \`./check --scratch <copy>\`), never a raw dafny/verus command line`,
  verus: `cd ${REPO} && ./check --scratch <file> (learner settings, verifier only; any path). Learner-facing text (guide HOW TO USE, cheatsheet, SKELETON) tells the learner to try checkpoints on a copy with \`tools/check-file <copy>\` (same as \`./check --scratch <copy>\`), never a raw dafny/verus command line`,
}[L]

// A recursive delete can stop the whole session at a permission prompt.
const NO_RM = 'Never run a recursive delete (rm -r, rm -rf, find -delete, or the same through a script): it can stop the session until the user answers. For a clean start use a new folder name (mktemp -d in your scratch dir), and leave old scratch files where they are.'

const LANG_RULES = {
  lean: `Lean specifics: every spec declaration is named; the problem lives in \`namespace <ID>\` (outside spec regions) and the guide in \`namespace <ID>Guide\`. Core-only problems must not import Mathlib; Mathlib problems import Mathlib (or the specific modules) and the header tags include \`mathlib\` (\`physlib\` when importing physlib, and every physlib constant a spec mentions must be sorry-free by #print axioms). No set_option maxHeartbeats/maxRecDepth anywhere. Use an \`AXIOMS:\` line only when the problem must be constructive. TIER HONESTY (DESIGN §11) is mandatory for medium/hard BEFORE writing the solution: in a probe file in your scratch dir that does not contain the solution, try each of simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, fun_prop, exact? and try? on every main spec theorem (only those that exist for a core file; aesop etc. need Mathlib). If one closes it: strengthen the spec, move it to easy, or (only when the manual technique is the point) put the closing automation on a BANNED: line. A SKELETON goes before every spec theorem with a hole and every spec def whose body is a hole. cheatsheet ⊢ cells must be states Lean reaches in guide.lean (guide_sync checks).`,
  dafny: `Dafny specifics: no standard library (define your own Option etc.); warnings are errors. A spec lemma that Dafny proves by automatic induction carries {:induction false} so the stub fails (explain it in one GOAL clause and a Traps bullet). Guide: \`module <ID>Guide\`; experiments with necessary \`// ◀ Rk\` steps and \`// ? \` probes, every one with a cheatsheet row (DESIGN §13). TIER HONESTY (§12 item 6) for medium/hard: replacing each hole with the shortest code that type-checks (empty body, or the solution's loop with all invariants/asserts removed) must NOT verify; item 6a: every spec region fails on its own.`,
  verus: `Verus specifics: files start with \`use vstd::prelude::*;\` and put everything in \`verus! { }\`; import named items only (never a glob such as vstd::thread::*); never #[cfg]. Guide: first line \`/* Guide for <ID> (<title>).\`, the problem's use lines, a verus! block; experiments with necessary \`// ◀ Rk\` steps and \`// ? \` probes, every one with a cheatsheet row (DESIGN §13). TIER HONESTY (§12 item 6) for medium/hard: replacing each hole with the shortest code that type-checks (typed placeholder, or the solution's loop with all invariants/asserts removed) must NOT verify; item 6a: every spec region fails on its own.`,
}[L]

function writerPrompt(e, conventions, fixIssues) {
  const folder = folderOf(e)
  const conv = conventions
    ? `\nTOPIC CONVENTIONS (fixed by the topic pilot; follow them):\n${conventions}\n`
    : `\nYou are part of the TOPIC PILOT: no topic conventions exist yet. Follow the catalog file's Scope and Modeling rules closely and keep choices simple and reusable; your problem fixes the conventions for the rest of the topic.\n`
  const fix = fixIssues ? `\n\nTHIS IS A FIX PASS: the folder already exists. An independent reviewer/learner reported the issues below. Fix every real one (you may change this NEW problem's spec, then refreeze only your ID with ./check --freeze ${L} ${e.id}); re-measure anything you change; rerun every check. If a finding is wrong, say why in notes.\n${fixIssues}` : ''
  return `You write one problem for the fv-mini-ex repository (${REPO}, branch main; work in this checkout): ${L} ${e.id} "${e.title}" (${e.tier}, ${e.time}), in ${folder}/.
Read first: DESIGN.md §4–§5, §9, §11 and ${DESIGN_FMT}; plan/BUILD_SPEC.md §3, §12, §13 and §14; the top of ${catalogOf(e)} (Scope, Libraries and features, Modeling rules, Features checked, and its Topic conventions block if it has one) and the entry "#### ${e.id} " in it (that is your catalog entry); plan/catalog/shared.md (search for "${topicOf(e).slice(0, 2)}/${e.slug}" or the title: if this problem is a shared row, tag its header [Rnn] and match the row's language-neutral spec); ${EFFECTS}; and all four files of ${EXAMPLE}/. Copy that example's format exactly (no REFERENCE card, no NOTE: line).${conv}
Rules:
- ${NO_RM}
- Edit only files inside ${folder}/ (create it with: python3 tools/new_problem.py ${L} ${e.tier} ${e.tier === 'easy' ? '""' : topicOf(e)} ${e.id} ${e.slug} --title "${e.title}"). The one exception: ./check --freeze ${L} ${e.id} (a locked per-ID merge into specs.json). Never edit SYLLABUS.md, INDEX.md, the catalog, PROGRESS.md, REFERENCE.md or ${EFFECTS}. Scratch and probe files go in ${SCRATCH}/build-${L}-${e.id}/ (create it), never in the repo: a stray problem-named file there breaks ./check for everyone.
- Never write a problem ID inside a BEGIN/END SPEC region. Write the solution by copying the finished stub, so spec regions are byte-identical; then fill the holes.
- Measure every SKELETON checkpoint, cheatsheet row and proof state on the real tools (${VERIFY}); never guess.
- Header: DESIGN §4 line 1 (ID | Title | time within the tier band: easy 1-3 min, medium 5-20 min, hard 30 min-2 h | tags [Rnn]), then GOAL (define every symbol at first use), BANNED:/AXIOMS: lines if needed, then the GUIDE block. HINTS H1→H3 climb and name guide entries.
- Hard problems: 2-5 helpers marked \`MILESTONE (optional: change or delete)\` outside the spec regions, each a hole in the problem and proved in the solution, named in the SKELETON. Protocol problems follow BUILD_SPEC §3.7 (medium: frozen Inv; hard: Inv outside the spec as a hole).
- ${LANG_RULES}
- The catalog entry is a plan, not a contract: you may reshape it if the reshaped version teaches the same thing (report the change). If it cannot work at the pinned versions after two serious attempts, or turns out trivial for the verifier, stop and report status "drop" with the reason; do not pad.

Finish with all of these passing (run from ${REPO}):
  ./check --freeze ${L} ${e.id}
  ./check ${L} ${e.id}                -> TODO
  ./check --stubs ${L} ${e.id}        -> PASS
  ./check --solutions ${L} ${e.id}    -> PASS
  python3 tools/guide_sync.py ${L} ${e.id}   -> OK ...
Then check by hand: cheatsheet sections in DESIGN ${DESIGN_FMT} order; each SKELETON checkpoint reproduced by deleting that step from a copy of the solution; the guide imports nothing the problem doesn't.${fix}

Return the structured result: the last line of each check, entry changes for the catalog change log, and in effects_needed every generic ${L === 'lean' ? 'tactic' : 'annotation'} your guide relies on that ${EFFECTS} does not cover yet (one line each: construct — what it changes — effect).`
}

const WRITER_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' },
    status: { type: 'string', enum: ['built', 'reshaped', 'drop'] },
    folder: { type: 'string' },
    all_pass: { type: 'boolean' },
    check_lines: { type: 'object', properties: { todo: { type: 'string' }, stubs: { type: 'string' }, solutions: { type: 'string' }, guide: { type: 'string' } } },
    shared_tag: { type: 'string', description: 'Rnn or empty' },
    changes: { type: 'array', items: { type: 'string' }, description: 'changes from the catalog entry, for the change log' },
    tier_honesty: { type: 'string', description: 'what the tier-honesty check found' },
    effects_needed: { type: 'array', items: { type: 'string' } },
    notes: { type: 'string' },
  },
  required: ['id', 'status', 'folder', 'all_pass', 'check_lines', 'changes', 'tier_honesty', 'effects_needed', 'notes'],
}

function worktreeSetup(e, kind) {
  const wt = `${REPO}/../wt-b-${kind}-${L}-${e.id}`
  const folder = folderOf(e)
  return { wt, text: `Work in your own git worktree, never in the main checkout (other agents work there):
  cd ${REPO} && git worktree add ${wt} HEAD    (retry after a few seconds if git reports a lock; if ${wt} already exists, it is left over from another run: leave it alone and use ${wt}-2, then -3, ... as your path everywhere below)
  ln -s ${REPO}/.toolchain ${wt}/.toolchain${L === 'lean' ? `\n  ln -s ${REPO}/lean/.lake ${wt}/lean/.lake` : ''}
  mkdir -p ${wt}/${folder} && cp -r ${REPO}/${folder}/. ${wt}/${folder}/
  cp ${REPO}/${L}/specs.json ${wt}/${L}/specs.json
${NO_RM}
Run everything inside ${wt}. When done, remove the worktree you created (only that one): cd ${REPO} && git worktree remove --force ${wt}` }
}

function reviewPrompt(e) {
  const { wt, text } = worktreeSetup(e, 'review')
  const folder = folderOf(e)
  const wrong = L === 'lean'
    ? `If the problem has learner-written defs, write at least two wrong defs (a constant, the identity, an off-by-one, a version that skips the hard case) and try to prove the spec theorems with them: if a theorem still holds for a wrong def, that is a spec bug. For theorem-only problems: show the hypotheses are satisfiable (an instance), that the statement says what the GOAL says, and run the DESIGN §11 automation battery (simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, fun_prop, exact?, try?) on each main theorem in a probe file: anything that closes it is a finding unless that tactic is BANNED.`
    : `Write at least two wrong solutions that a weak spec would accept, in your worktree's problem${EXT} (return a constant or an empty sequence; skip the hard case; an off-by-one; a sort that returns a sorted sequence of the wrong elements; for protocols, an Inv of true/false or a trivial Abs), and run ./check ${L} ${e.id} on each. Each must fail; report any that passes (spec bug).`
  return `You review ${L} ${e.id} at ${folder}/ in the fv-mini-ex repository (${REPO}). You did not write it; assume it has a flaw. Read DESIGN.md §9, §11–§13 and plan/BUILD_SPEC.md §12 and §13, and the topic's catalog entry "#### ${e.id} " in ${catalogOf(e)}.
${text}

1. ${wrong}
2. Tier honesty (§12 items 6 and 6a).
3. Reproduce each SKELETON checkpoint by removing that step from a copy of the solution.
4. Read GOAL, SKELETON, cheatsheet and hints as a learner who knows only ${L} basics: anything false, undefined or misleading? Is every symbol defined at first use? Does the problem really state a fact about its domain (DESIGN §11)? Is the time estimate honest for the tier?
5. Rerun ./check --stubs, ./check --solutions and python3 tools/guide_sync.py for ${e.id} in the worktree.

Return findings with evidence (command and output), each with a severity: "spec" (the spec accepts a wrong solution, is vacuous, or is closed by automation), "major" (a check fails, a checkpoint or row is wrong, misleading text), or "minor". Do not fix anything in the main checkout.`
}

const REVIEW_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' },
    findings: { type: 'array', items: { type: 'object', properties: { severity: { type: 'string', enum: ['spec', 'major', 'minor'] }, text: { type: 'string' } }, required: ['severity', 'text'] } },
  },
  required: ['id', 'findings'],
}

function learnerPrompt(e) {
  const { wt, text } = worktreeSetup(e, 'learn')
  const folder = folderOf(e)
  const basics = L === 'lean' ? 'Lean basics (the syntax tour E001–E033)' : `${L} basics (methods/fns, contracts, loops with invariants)`
  return `You are a learner who knows only ${basics}. Solve ${L} ${e.id} using only the folder's problem${EXT}, guide${EXT} and cheatsheet.md, plus ${EFFECTS}.
${text}
Then, in the worktree, before reading anything else:
  rm ${wt}/${folder}/solution${EXT}
  move the HINTS block (from its "HINTS (spoilers" line to the end of that block) out of ${wt}/${folder}/problem${EXT} into ${wt}-hints.txt with a script that prints nothing. Do not cat, tail, grep or open the problem file before that: the hints would spoil the run.
Open ${wt}-hints.txt only when stuck, and say when and why. Do not look at the main checkout's solution or at any other copy of it. Run ./check ${L} ${e.id} and the guide experiments as often as you like, and COUNT your verifier runs: every invocation of ./check, lake env lean, dafny or verus counts, on any file (scratch copies included). Report also how long you estimate the problem took you as a learner.

Return: solved or not; the verifier-run count; whether you used hints and which; every checkpoint, cheatsheet row or statement that was wrong or misled you, quoted, with what actually happened; and what you were missing.`
}

const LEARNER_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' },
    solved: { type: 'boolean' },
    verifier_runs: { type: 'number' },
    hints_used: { type: 'string' },
    misleading: { type: 'array', items: { type: 'string' } },
    missing: { type: 'string' },
  },
  required: ['id', 'solved', 'verifier_runs', 'hints_used', 'misleading', 'missing'],
}

function conventionsPrompt(pilotResults, learner) {
  return `You write the "Topic conventions" block for ${L} topic ${args.topic} of the fv-mini-ex repository (${REPO}). The topic pilot just built these problems (read all four files of each): ${pilotResults.map(r => r.folder).join(', ')}. Also read the top of ${args.catalog} (Scope, Modeling rules) and BUILD_SPEC.md §8.1 and §13.
Learner simulation on the pilot medium: ${JSON.stringify(learner)}.
Write the conventions the rest of the topic must follow, as concise Markdown bullets (at most ~25 lines): the state-machine / data / semantics shape actually used (with exact names that later problems repeat verbatim), how the channel/crash/leakage model is written, file layout and imports, namespace and naming, how SKELETONs and checkpoints are phrased, the guide's placeholder objects (what the guide uses instead of the problem's objects), recurring traps and the measured facts later writers need (e.g. which automation closes what), and anything the learner found confusing that later problems should avoid. Do not edit any file. Return only the Markdown text.`
}

const entries = args.entries.filter(e => !e.exists)
const ordered = [...entries].sort((a, b) => tierNo[a.tier] - tierNo[b.tier] || a.id.localeCompare(b.id))
let conventions = args.conventions || (args.conventionsFile ? `Read them in ${args.conventionsFile} before anything else.` : null)
const out = []

// e.have (from topic_state.py): the stages already finished in earlier runs; each is skipped. Reports of
// finished reviews and learner runs are files.
async function buildOne(e, conv, withLearner) {
  const have = e.have || {}
  const r = { e, w: null, review: null, fix: null, learner: null, fix2: null }
  if (!have.write) {
    r.w = await run(writerPrompt(e, conv, null), { label: `write ${e.id}`, phase: 'Write', schema: WRITER_SCHEMA })
    if (!r.w || r.w.status === 'drop') return r
  }
  const passed = !r.w || r.w.all_pass
  const own = passed ? '' : 'Your own checks did not all pass; make them pass.\n'
  if (e.tier === 'easy') {
    if (!passed) r.fix = await run(writerPrompt(e, conv, own), { label: `fix ${e.id}`, phase: 'Fix', schema: WRITER_SCHEMA })
  } else if (!have.fix) {
    let issues = null
    if (have.review) issues = have.findings ? `Read the reviewer's findings in ${have.review}.` : ''
    else {
      r.review = await run(reviewPrompt(e), { label: `review ${e.id}`, phase: 'Review', schema: REVIEW_SCHEMA })
      if (!r.review) return r
      issues = r.review.findings.map((f, i) => `${i + 1}. [${f.severity}] ${f.text}`).join('\n')
    }
    if (issues || own) {
      r.fix = await run(writerPrompt(e, conv, own + issues), { label: `fix ${e.id}`, phase: 'Fix', schema: WRITER_SCHEMA })
      if (!r.fix) return r
    }
  }
  if (withLearner && !have.learnerFix) {
    let issues = null
    if (have.learner) issues = have.needFix ? `Read the learner simulation's report (it knows only the basics; it had problem, guide, cheatsheet) in ${have.learner}.` : null
    else {
      const l = r.learner = await run(learnerPrompt(e), { label: `learner ${e.id}`, phase: 'Learner', schema: LEARNER_SCHEMA })
      if (l && (l.misleading.length || !l.solved || l.verifier_runs > 40)) issues = `A learner simulation (knows only the basics; had problem, guide, cheatsheet) reported: solved=${l.solved}, verifier runs=${l.verifier_runs}, hints used: ${l.hints_used}. Misleading or wrong: ${l.misleading.map((m, i) => `\n${i + 1}. ${m}`).join('')}\nMissing: ${l.missing}${l.verifier_runs > 40 && e.tier === 'hard' ? '\nMore than 40 verifier runs: add milestones or narrow the spec (BUILD_SPEC §8.4).' : ''}`
    }
    if (issues) r.fix2 = await run(writerPrompt(e, conv, issues), { label: `fix-learner ${e.id}`, phase: 'Fix', schema: WRITER_SCHEMA })
  }
  return r
}

if (!conventions) {
  phase('Pilot')
  const warm = ordered.filter(e => e.tier === 'easy')
  const firstMed = ordered.find(e => e.tier === 'medium')
  const pilotItems = [...warm, ...(firstMed ? [firstMed] : [])]
  log(`pilot: ${pilotItems.map(e => e.id).join(', ')}`)
  const pilot = await parallel(pilotItems.map(e => () => buildOne(e, null, e === firstMed)))
  out.push(...pilot.filter(Boolean))
  phase('Conventions')
  const learner = pilot.filter(Boolean).find(r => r.learner)
  const earlier = firstMed && firstMed.have && firstMed.have.learner
  conventions = await run(conventionsPrompt(pilot.filter(Boolean).map(r => ({ folder: folderOf(r.e) })), learner ? learner.learner : earlier ? `the report in ${earlier}` : null), { label: 'conventions', phase: 'Conventions' })
  if (!conventions) return { stopped: 'no conventions', done: [] }
  log('conventions drafted')
}

const done = new Set(out.map(r => r.e.id))
const rest = ordered.filter(e => !done.has(e.id))
const built = await parallel(rest.map(e => () => buildOne(e, conventions, e.tier === 'hard')))
out.push(...built.filter(Boolean))

// The full result of every agent is in this run's journal. topic_state.py merges the journals of all runs of
// the topic into the file process_topic.py reads, so only a summary is returned here.
return {
  stopped: nulls >= 4,
  results: out.map(r => [r.e.id, ...['w', 'review', 'fix', 'learner', 'fix2'].filter(k => r[k])].join(' ')),
}
