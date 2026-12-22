# M197 · Write-back simulates write-through: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, function or lemma
whose name starts with **Rn** there, or the one named here (R1 is `Twin` with `R1_twin` and
`R1_alone`; R2 is `R2_Rel` with `R2_step`; R3 is `R3_maps`; R4 is `R4_run`; W1 is `W1_Rel` with
`W1_sim`; W2 is `W2_start`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, maps, sets and sequences, ghost predicates and functions, `if` in a lemma body.
**New here:** a simulation relation between two machines, written as a ghost predicate whose
frozen lemmas have empty bodies; a conjunct about one machine alone that keeps the relation
through a step; map key sets `m.Keys` and key removal `m - {k}`; a quantifier over a subset type;
an induction over a run (a recursive lemma call with `decreases |ops|`), stated for every related
pair rather than only the start states.

**Symbols.** Memory has 16 word-sized addresses: `Addr` is the subset type of ints `0..15`, and a
line holds one int. A memory is a `map<Addr, int>` that holds every address (`Full(m)`). Each
machine has its **own** memory and its own cache, a partial map from `Addr` with at most `CAP = 4`
entries; the two memories differ while the write-back cache holds dirty lines. Both machines take
the same labelled operations `Op`:

| Op | Enabled when (`keys`: the cached addresses) | Write-back `WB(mem, cache)` | Write-through `WT(mem, cache)` | Returns |
|---|---|---|---|---|
| `Read(a)` | `a in keys` (a hit) | nothing changes | nothing changes | `Some(` the cached value `)` |
| `Write(a, v)` | `a in keys` | the line becomes `Line(v, true)` (dirty) | cache and memory get `v` | `None` |
| `Fill(a)` | `a !in keys && \|keys\| < CAP` | loads `Line(mem[a], false)` (clean) | loads `mem[a]` | `None` |
| `Evict(a)` | `a in keys` (the victim is named in the label) | drops the line; a dirty line is first written to memory | drops the line | `None` |

`NextWB`/`NextWT` give the next state and `OutWB`/`OutWT` what a step returns (`Option` is the
file's own `None | Some(val)`; there is no standard library). A run applies a sequence `ops` in
order: `RunsWB(s, ops)` says every op is enabled where it runs, and `OutsWB(s, ops)` is the
sequence of values returned (`RunsWT`, `OutsWT` likewise). A **simulation relation** `Rel(s, t)`
says which write-back state `s` matches which write-through state `t`: the start states are
related, and from related states every op the write-back machine can take, the write-through
machine can take too, with the same answer, into related states. It is one-way (WB steps are
matched by WT steps). `WBRunsLikeWT` turns it into a fact about whole runs: every run of the
write-back machine from a start state is a run of the write-through machine from the same start
that returns the same values, so a program that only looks at what its reads return cannot tell it
is not running on the write-through machine. (The converse also holds here but is not proved.) This
is a safety fact only: no timing and no crashes (caches are volatile; crash recovery is in other
topics).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate: commenting it out removes that clause, from every
`requires` and `ensures` that mentions the predicate. A probe can be one too (in `Twin`):
uncommenting it adds that clause. Error kinds are the messages under *Reading
the verifier output*. The clause can be the line of a related location, such as the part of a
predicate that failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny M197` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger relation, or a lemma call that supplies the fact |
| Related location: this proposition could not be proved | points into a predicate's body (a line of your `Rel`, a case of `Enabled`, the body of `RunsWT`): the part that does not hold | look at which step breaks that line |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | a guard `k in m ==>`, a key-set equality above it (R1), or `k: Addr` on the binder (R3) |
| function precondition could not be proved (+ related location: the function's `requires`) | a function such as `NextWT` is applied where its `requires` is not known | a lemma call before it whose `ensures` gives the `requires` (`Sim` gives `Enabled` on `t`) |
| a precondition for this call could not be proved | a lemma is called where its `requires` (here `Rel(s, t)`) is not known | make the relation true there; with `Rel = false` nothing is related |
| cannot prove termination; try supplying a decreases clause | the recursive call is not known to be on something smaller | `decreases \|ops\|` (R4) |
| assertion might not hold | the asserted fact is not known there | the line or call that would supply it |

---

## Part 1 · `Rel`

Statement: write the body of `ghost predicate Rel(s: WB, t: WT)` so that the frozen lemmas verify
**with their empty bodies**: `InitRel` (equal full memories and empty caches are related) and
`Sim` (from related states, an op enabled on `s` is enabled on `t`, the next states are related,
and `OutWB(s, op) == OutWT(t, op)`). The frozen `requires Full(s.mem) && Full(t.mem)` on `Rel`
makes `s.mem[a]` and `t.mem[a]` safe in its body for every `a: Addr`. `Rel = true` fails `Sim`;
`Rel = false` fails `InitRel`.

### Matching keys

**R1 · a conjunct `p.Keys == q.Keys`** changes the **context**: `k in p` and `k in q` become the
same fact, so a fact about `p`'s keys (`k` is a key; `|p.Keys| < CAP`, room for one more) moves
over to `q`. The conjuncts of a predicate are checked in order, each assuming the ones above it,
so the key equality also makes a lookup `q[k]` safe under the guard `k in p` in the lines
**below** it, and not in the lines above it: the two probes in `Twin` are such a line, placed
above and below the key equality. In a lemma that assumes `Twin`, `q[k]` is safe too; with only
`k in p` known (`R1_alone`) it is not. Placeholders: `p: map<int, int>`, `q: map<int, bool>`,
`k: int` with `k in p`.

| Experiment | Verifier |
|---|---|
| off R1 `&& p.Keys == q.Keys` | ✗ postcondition `ensures k in q` |
| probe `&& (forall k :: k in p ==> q[k])` | ✗ unknown (element might not be in domain: it is above the key line) |
| probe `&& (forall k :: k in p ==> q[k] == (p[k] >= 0))` | ✓ known (below the key line) |
| probe `assert \|p\| == \|q\|;` | ✓ known |
| probe `assert q[k] \|\| !q[k];` | ✓ known |
| probe `assert !q[k] \|\| q[k];` | ✗ unknown (in `R1_alone`: element might not be in domain) |

### A conjunct that keeps the others

**R2 · a conjunct about one machine alone** changes the **context** of the step lemma. A
relation must hold again after **every** step, not just say what the outputs need. In the guide,
`Two(cur, back)` and `One(n)` count the same thing; the outputs need only `cur == n`, but
`Restore` sets `cur := back`, so the relation must also say `back == cur`. That line mentions only
`Two`, and it is there only so that the step lemma (empty body, like `Sim`) can keep the other.
The error points at the line that breaks (`p.cur == q.n`), not at the missing one: ask which step
copies a value into the part that broke. Placeholders: `p: Two`, `q: One`, `o: Act`.

| Experiment | Verifier |
|---|---|
| off R2 `&& p.back == p.cur` | ✗ postcondition `&& p.cur == q.n` · ✗ postcondition `ensures R2_Rel(StepTwo(p, o), StepOne(q, o))` |

### Maps, with no steps

**R3 · map update, key removal, and a quantifier over a subset type** change the **context** with
no step: `m[k := v]` has `k` with value `v` and every other key unchanged; `m - {k}` drops `k`
only, so `(m - {k}).Keys == m.Keys - {k}`. That is what `Evict` does to a cache: afterwards the
address is uncached. A quantifier over a subset type, `forall i: Idx :: …`, ranges over its values
only. Write the type: without it Dafny infers the bound variable's type from its uses, and a
guard `i !in s` does not make `i` an `Idx` (an `int` can be tested for membership too), so `i` is
an `int` and `m[i]` is "element might not be in domain" even under `Total4`. Placeholders:
`m: map<Idx, int>` with `Total4(m)`, `k j: Idx` with `j != k`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert m[k := v][k] == v && m[k := v][j] == m[j];` | ✓ known |
| probe `assert k !in m - {k} && j in m - {k};` | ✓ known |
| probe `assert (m - {k}).Keys == m.Keys - {k};` | ✓ known |
| probe `assert forall i: Idx :: i != k ==> m[k := v][i] == m[i];` | ✓ known |
| probe `assert forall i: Idx :: i !in m - {k} ==> m[i] == m[k];` | ✓ known |
| probe `assert forall i :: i !in m - {k} ==> m[i] == m[k];` | ✗ unknown (element might not be in domain) |
| probe `assert m[k := v] == m;` | ✗ unknown |

### Worked combination

**W1 · R2 + R3:** a staged table simulates a direct one. `Direct` writes its table at once;
`Staged` puts a write into `stage`, `Commit(k)` moves it into the table, and `Get(k)` returns the
staged value if there is one. Two lines: a staged entry agrees with `Direct`'s table, and where
nothing is staged the tables agree (a forall over `Idx`, guarded by `k !in s.stage`). The lemma
has an empty body. Only the relation makes it verify.

| Experiment | Verifier |
|---|---|
| off W1 `&& (forall k :: k in s.stage ==> s.stage[k] == d.tab[k])` | ✗ postcondition `&& (forall k: Idx :: k !in s.stage ==> s.tab[k] == d.tab[k])` · ✗ postcondition `ensures OutS(s, o) == OutD(d, o)` |
| off W1 `&& (forall k: Idx :: k !in s.stage ==> s.tab[k] == d.tab[k])` | ✗ postcondition `ensures OutS(s, o) == OutD(d, o)` |

The SKELETON's `Rel` has W1's two kinds of line (cached values agree; memories agree where nothing
is cached), plus R1's key line and two R2-style lines that keep those through `Evict`. HINTS H2
gives a second relation that works too.

## Part 2 · `WBRunsLikeWT`

Statement: from the same full memory `m` and empty caches, every run `ops` of the write-back
machine is a run of the write-through machine, and the two return the same values:
`RunsWT(WT(m, map[]), ops) && OutsWB(WB(m, map[]), ops) == OutsWT(WT(m, map[]), ops)`.

### Induction over a run

**R4 · a recursive lemma call** changes the **context**: the call is the induction hypothesis,
the lemma's `ensures` at the call's arguments. A run is consumed one op at a time, so the call is
on `ops[1..]` from the **next** states, and the lemma must be stated for every pair of states a
run can reach (in the guide: every pair where both counters and `Two`'s backup agree), not just
the start. `decreases |os|` is the measure: Dafny's default compares the parameters in order,
starting with the state `p`, which a step does not make smaller. `{:induction false}` turns off
Dafny's own induction, so the call is needed and you see the induction. Placeholders: `p: Two`,
`q: One`, `os: seq<Act>`; `RunTwo`/`RunOne` apply a run.

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|os\|` | ✗ termination `R4_run(StepTwo(p, os[0]), StepOne(q, os[0]), os[1..]);` |
| probe `assert StepTwo(p, os[0]).cur == StepOne(q, os[0]).n;` | ✓ known |
| off R4 `R4_run(StepTwo(p, os[0]), StepOne(q, os[0]), os[1..]);` | ✗ postcondition `ensures RunTwo(p, os).cur == RunOne(q, os).n && RunTwo(p, os).back == RunOne(q, os).n` (two errors) |

### Worked combination

**W2 · R2 + R4:** from the start, both counters agree after any run. `W2_start` talks about the
start states only, so an induction inside it would have a hypothesis about the start states, which
says nothing after the first step. Instead it calls the general lemma `R4_run` once, at the start
states, which are one related pair (R2's backup line included).

| Experiment | Verifier |
|---|---|
| off W2 `R4_run(Two(0, 0), One(0), os);` | ✗ postcondition `ensures RunTwo(Two(0, 0), os).cur == RunOne(One(0), os).n` |

`WBRunsLikeWT` is W2 with `Rel` for the counters' relation: a helper like `R4_run` over every
related pair, whose step is one call of `Sim`, and one call of the helper at the start states.

## Traps

- **Comparing memories only where nothing is cached needs two more lines.** No output mentions
  them, but without "a clean write-back line equals write-back memory" or without "every
  write-through line equals write-through memory" (the write-through invariant), `Sim` fails when
  a line is evicted: the error points at the "memories agree where nothing is cached" line, not at
  the missing one. A clean line was loaded by `Fill` and not written since; a write-through line
  was written to memory with it. (HINTS H2's relation states the memory differently and needs
  neither.)
- **Key line first.** Each conjunct is checked assuming the ones above it. A value line
  `t.cache[a]` before `s.cache.Keys == t.cache.Keys` fails with "element might not be in domain".
- **`forall a: Addr`, not `forall a`, in the uncached line.** Its guard `a !in s.cache` does not
  make `a` an `Addr`, so `a` is inferred as `int`, and `s.mem[a]` is "element might not be in
  domain" (R3).
- **The lemmas are frozen with empty bodies.** You cannot add proof steps to `Sim`: if it fails,
  the relation is too weak (or wrong). Read the related location to see which line broke.
- **Induction from the start states fails.** After one op the caches are not empty, so a
  hypothesis about `WB(m, map[])` says nothing there. State the helper for every related pair (W2).
- **`decreases |ops|` on the helper.** Without it the recursive call gives "cannot prove
  termination".
- **`{:induction false}` on the helper.** Without it (and with `decreases |ops|`), Dafny's own
  induction proves the helper with an empty body: still a correct solution, but you do not see the
  induction. The general statement is the part you have to find either way.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the same keys in two maps (moves `in` facts, makes lookups safe in the lines below) | `&& p.Keys == q.Keys`, first | R1 |
| values agree on shared keys | `&& (forall k :: k in p ==> p[k] == q[k])` | R1 |
| a relation that survives every step | add the line about one machine that the failing step needs | R2 |
| update, remove a key | `m[k := v]`, `m - {k}` | R3 |
| quantify over a subset type | `forall a: Addr :: …` | R3 |
| agree where a map has no entry | `&& (forall a: Addr :: a !in c ==> x[a] == y[a])` | W1 |
| an induction over a run | `if ops != [] { L(next states, ops[1..]); }` with `decreases \|ops\|` | R4 |
| keep a relation along a run | call the step lemma at `ops[0]`, then recurse | R4 |
| a claim about the start states | a general lemma over related pairs, called once at the start | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
