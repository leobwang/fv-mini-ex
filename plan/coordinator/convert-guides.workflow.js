export const meta = {
  name: 'convert-guides',
  description: 'Convert migrated Dafny/Verus problems to the folder-and-guide format (writer, audit, fix)',
  phases: [{ title: 'Convert' }, { title: 'Audit' }, { title: 'Fix' }],
}

const REPO = args.repo || '/home/leobwang/code/learn/fv-mini-ex'
const SCRATCH = args.scratch || '/tmp/fv-mini-ex-scratch'  // per-agent probe files; never inside the repo
const PILOT = {
  dafny: 'dafny/medium/02_arrays_search_sort_partition/M020_prefix_sums',
  verus: 'verus/medium/03_vec_and_slice_algorithms/M037_prefix_sums',
}
const EXT = { dafny: '.dfy', verus: '.rs' }
const VERIFY = {
  dafny: '.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 FILE',
  verus: '.toolchain/verus/verus --crate-type=lib --no-cheating --rlimit 10 --expand-errors FILE',
}
const NOTES = {
  'dafny M012': 'Cross-reference to fix (BUILD_SPEC §6 step 4): its HINTS say "same shape as M054 / E007"; M054 now comes LATER in the track. Reword so it does not rely on M054 (e.g. "see also M054"), or drop it.',
  'verus E077': 'This was old medium M19 and is now the easy warm-up E077 of topic 01. The catalog says: its GOAL and guide must make reveal_with_fuel the point, cross-referencing E009 ("Unfold pow2 by hand"). Its time in the header may be adjusted to the easy band (1-3 min) only if honest; the spec region must not change.',
  'verus E007': 'Its spec region has a comment mentioning E16 (stale old ID, now E016). Leave it: spec regions never change.',
  'verus E018': 'Its spec region has a comment mentioning E10 (stale old ID, now E010). Leave it: spec regions never change.',
}

const COMMON = (it) => `Repository: ${REPO} (git main; work in this checkout). Problem: ${it.lang} ${it.id} (was ${it.old} before the v3 renumber), tier ${it.tier}, folder ${it.folder}/.
Hard rules:
- Edit ONLY files inside ${it.folder}/. Never create files anywhere else in the repo (a stray *${EXT[it.lang]} file named like a problem breaks ./check for everyone). Scratch files go in ${SCRATCH}/conv-${it.lang}-${it.id}/ (create it).
- Every BEGIN SPEC ... END SPEC region (marker lines included) in problem${EXT[it.lang]} and solution${EXT[it.lang]} stays byte-identical. Never run ./check --freeze; never edit specs.json, SYLLABUS.md, INDEX.md, REFERENCE.md or ANNOTATION_EFFECTS.md.
- Never use assume / {:axiom} / external_body / admit or other forbidden constructs (DESIGN §5), in any file.
- Measure, never guess: every SKELETON checkpoint and every cheatsheet row must be a result you observed. To measure a checkpoint, copy solution${EXT[it.lang]} into your scratch dir, delete the step, and run from the repo root: ${VERIFY[it.lang].replace('FILE', '<copy>')}`

function writerPrompt(it, issues) {
  const note = NOTES[`${it.lang} ${it.id}`] ? `\nSpecial note for this problem: ${NOTES[`${it.lang} ${it.id}`]}` : ''
  const fix = issues ? `\n\nTHIS IS A FIX PASS. The folder was already converted; an independent audit found these problems. Fix every one (re-measure what you change), then rerun all four checks:\n${issues}` : ''
  return `You convert one existing problem of the fv-mini-ex repository to the folder-and-guide format of DESIGN.md §13.
${COMMON(it)}${note}

Read first: DESIGN.md §4, §5, §9 and §13; plan/BUILD_SPEC.md §3 (items 9 and 10), §6 step 5, §12 and §14 (the ${it.lang} toolchain facts); ${it.lang}/ANNOTATION_EFFECTS.md; and all four files of the pilot ${PILOT[it.lang]}/ (problem, solution, guide, cheatsheet.md). Copy the pilot's format exactly.${it.catalog ? ` The catalog entry for ${it.id} (search for "#### ${it.id} " in ${it.catalog}) may carry notes; follow those that need no spec change, and only REPORT any that would change a spec region, a BANNED line, or the tier.` : ''}

The folder holds problem${EXT[it.lang]} and solution${EXT[it.lang]}, moved from single files; their header still has the old REFERENCE card. Do:
1. problem${EXT[it.lang]} and solution${EXT[it.lang]} (the same header edits in both): keep the header line, GOAL and any BANNED: line; replace the REFERENCE card and any NOTE: line with the GUIDE block in the pilot's exact form ("Entries R1–Rn" with the real n). A NOTE's content becomes a Traps bullet in cheatsheet.md. Where DESIGN §5 put an explanation on the card ({:induction false}, {:trigger}), give it one GOAL clause and a Traps bullet. Add a SKELETON comment (/* SKELETON · <name> ... */) before the BEGIN SPEC of every spec region with a hole, naming the method/fn/lemma whose body is the hole: numbered steps with the entries each uses; give each invariant's role and shape, leaving the exact formula to H3 when it is the whole point; end with measured checkpoints. Rewrite HINTS H1–H3 to name the entries (H1 nudge, H2 strategy, H3 key line, never the whole solution). Do not change solution bodies unless a check forces it.
2. guide${EXT[it.lang]}: ${it.lang === 'dafny' ? `\`module ${it.id}Guide { ... }\`` : `first line \`/* Guide for ${it.id} (<title>).\`, then the problem's use lines and a verus! block`}, with the pilot's HOW TO USE header (paths updated to this folder). The guide's own objects (never the problem's spec functions, never a restated spec declaration or spec line), then Part R: one entry per construct the solution needs (the old REFERENCE card is a good starting list; a generic construct fully covered by ANNOTATION_EFFECTS.md needs no entry unless the problem leans on it in an unusual way), each its own small method/lemma/fn with at least one step line ending in \`// ◀ Rk\` and probes \`// ? <code>\`. EVERY STEP MUST BE NECESSARY: commenting it out must make the guide fail. Under SMT automation many steps are silently redundant; if so, build the entry on a setting where the construct is needed (e.g. a lemma that needs induction). Then Part W: worked combinations on other objects, in the order the SKELETON uses the entries (optional for easy problems; one or two entries is normal there). No entry may be the exercise's own code with a part removed: teach on different objects, so the guide shows the construct without handing over a part of the solution.
3. cheatsheet.md: the pilot's sections in order: title, links (ANNOTATION_EFFECTS.md is ${it.tier === 'easy' ? '../../' : '../../../'}ANNOTATION_EFFECTS.md from this folder), Assumed / New here, How to read an entry, Reading the verifier output (error message → meaning → usual fix), one "## Part k · \`name\`" per hole with its entries and their experiment tables, Traps, and the final Cheatsheet table (Need · Write · Entry). Every step and probe of the guide needs exactly one matching row, written as in DESIGN §13 (\`| off Rk \`code\` | ✗ kind \`clause\` · … |\`, \`| probe \`code\` | ✓ known |\`). Write | inside a cell as \\|.
4. Run, from ${REPO}, and fix until all pass:
   ./check ${it.lang} ${it.id}               -> must print TODO
   ./check --stubs ${it.lang} ${it.id}       -> PASS
   ./check --solutions ${it.lang} ${it.id}   -> PASS
   python3 tools/guide_sync.py ${it.lang} ${it.id}   -> OK ... (use -v to see every experiment's result)
   guide_sync reports exactly which row or step is wrong; trust it over your expectations.
If you cannot make all four pass after two serious attempts, stop and report why.${fix}

Return the structured result. In annotations_needed, list every annotation or construct your guide entries rely on generically (so that ${it.lang}/ANNOTATION_EFFECTS.md should describe it) that ANNOTATION_EFFECTS.md does not cover yet, each as "construct: what it changes (context/goal/goal list) and its effect" in one line. In spec_change_requests list anything (from the catalog notes or what you observed) that would need a spec, BANNED or tier change; do not make those changes.`
}

const WRITER_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' },
    all_pass: { type: 'boolean' },
    check_lines: { type: 'object', properties: { todo: { type: 'string' }, stubs: { type: 'string' }, solutions: { type: 'string' }, guide: { type: 'string' } }, required: ['todo', 'stubs', 'solutions', 'guide'] },
    entries: { type: 'array', items: { type: 'string' }, description: 'R1.. and W1.. entry titles' },
    annotations_needed: { type: 'array', items: { type: 'string' } },
    spec_change_requests: { type: 'array', items: { type: 'string' } },
    notes: { type: 'string' },
  },
  required: ['id', 'all_pass', 'check_lines', 'entries', 'annotations_needed', 'spec_change_requests', 'notes'],
}

function auditPrompt(it) {
  const wt = `${REPO}/../wt-audit-${it.lang}-${it.id}`
  return `You audit one problem of the fv-mini-ex repository that was just converted to the folder-and-guide format: ${it.lang} ${it.id}, folder ${it.folder}/ in ${REPO}. You did not write it; assume it has flaws. Read DESIGN.md §9 and §13 and plan/BUILD_SPEC.md §12 first, and the pilot ${PILOT[it.lang]}/ for the expected format.

Work in your own git worktree, never in the main checkout (other agents are working there):
  cd ${REPO} && git worktree add ${wt} HEAD   (retry after a few seconds if git reports a lock)
  ln -s ${REPO}/.toolchain ${wt}/.toolchain
  rm -rf ${wt}/${it.folder} && cp -r ${REPO}/${it.folder} ${wt}/${it.folder}
Run everything inside ${wt}. When done: cd ${REPO} && git worktree remove --force ${wt}

Check, with evidence (command + the line it printed):
A. Mechanical (BUILD_SPEC §12 items 1–4, 7, 8), all in the worktree: ./check ${it.lang} ${it.id} prints TODO; ./check --stubs ${it.lang} ${it.id} PASS; ./check --solutions ${it.lang} ${it.id} PASS; python3 tools/guide_sync.py ${it.lang} ${it.id} OK. By hand: cheatsheet sections are in DESIGN §13 order; reproduce EVERY SKELETON checkpoint by deleting that step from a copy of solution${EXT[it.lang]} and verifying it (${VERIFY[it.lang]}): the error and its location must match what the checkpoint says; the guide imports/uses nothing the problem doesn't; no REFERENCE card or NOTE: line; HINTS name entries and climb H1→H3; every symbol in GOAL/cheatsheet is defined at first use; anything false, undefined or misleading in GOAL, SKELETON, cheatsheet or hints when read as a learner who knows only ${it.lang} basics.
B. Quality, logged only (fixing these would change a spec, so do NOT propose spec edits as mechanical issues): ${it.tier === 'easy' ? 'easy problem: just report whether the stub could already pass with a trivially short body, and whether the time estimate fits 1-3 min.' : `tier honesty (§12 item 6): replace each hole with the shortest code that type-checks (an empty body, or the solution's loop with every invariant and assert removed) and verify; it must NOT verify. Item 6a: fill all other holes from the solution, leave one hole, and the file must still fail; do this for each spec region with a hole. Also: does the time estimate fit the tier band (medium 5-20 min, hard 30 min-2 h); are there 2-5 MILESTONE helpers for a hard problem?`}

Do NOT report bookkeeping that the coordinator does after the batch (SYLLABUS.md status, INDEX.md, ANNOTATION_EFFECTS.md rows, REFERENCE.md). Return mechanical issues (each one must be fixable inside the folder without touching a spec region, BANNED line or tier) and quality findings separately. Do not modify anything in the main checkout.`
}

const AUDIT_SCHEMA = {
  type: 'object',
  properties: {
    id: { type: 'string' },
    checks_pass: { type: 'boolean', description: 'all four ./check / guide_sync commands gave the expected line in the worktree' },
    mechanical: { type: 'array', items: { type: 'string' }, description: 'issues that must be fixed (with evidence)' },
    quality: { type: 'array', items: { type: 'string' }, description: 'tier honesty / quality bar findings needing a spec change (log only)' },
  },
  required: ['id', 'checks_pass', 'mechanical', 'quality'],
}

const items = (args.items || []).map(x => Array.isArray(x) ? { lang: x[0], id: x[1], old: x[2], tier: x[3], folder: x[4], catalog: x[5] } : x)
const results = await pipeline(
  items,
  (it) => agent(writerPrompt(it, null), { label: `convert ${it.lang} ${it.id}`, phase: 'Convert', schema: WRITER_SCHEMA }),
  (w, it) => agent(auditPrompt(it), { label: `audit ${it.lang} ${it.id}`, phase: 'Audit', schema: AUDIT_SCHEMA }).then(a => ({ w, a })),
  async (r, it) => {
    if (!r || !r.a) return { it, w: r && r.w, a: null, fix: null }
    if (r.a.mechanical.length === 0 && r.a.checks_pass) return { it, w: r.w, a: r.a, fix: null }
    const issues = r.a.mechanical.map((m, i) => `${i + 1}. ${m}`).join('\n') || 'The audit could not reproduce all four checks passing; rerun them and fix.'
    const fix = await agent(writerPrompt(it, issues), { label: `fix ${it.lang} ${it.id}`, phase: 'Fix', schema: WRITER_SCHEMA })
    return { it, w: r.w, a: r.a, fix }
  },
)
return results.filter(Boolean).map(r => ({
  lang: r.it.lang, id: r.it.id,
  writer_pass: r.w ? r.w.all_pass : null,
  fixed: r.fix ? r.fix.all_pass : null,
  mechanical: r.a ? r.a.mechanical : ['no audit'],
  quality: r.a ? r.a.quality : [],
  annotations: [...((r.w && r.w.annotations_needed) || []), ...((r.fix && r.fix.annotations_needed) || [])],
  spec_requests: [...((r.w && r.w.spec_change_requests) || []), ...((r.fix && r.fix.spec_change_requests) || [])],
  notes: (r.w ? r.w.notes : '') + (r.fix ? ' | fix: ' + r.fix.notes : ''),
}))
