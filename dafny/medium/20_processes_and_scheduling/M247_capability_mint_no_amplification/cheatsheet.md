# M247 · Capability derivation never amplifies authority: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, ghost predicates and functions, lemmas with
`requires`/`ensures`, recursive lemma calls, maps (`m[k]`, `m[k := v]`, `m - {k}`), sets,
sequences. **New here:** a state machine given as `Init`/`Next`/`IsTrace` predicates; a *local*
invariant (each entry against the entry it points to) in place of a global safety property; map
freshness and dangling links; a fuel-indexed recursive function (`Up`, `Hop`) and induction on the
fuel with `decreases n`; set intersection `*` and subset `<=`; induction along a run; forall
statements with two bound variables and with an `ensures`.

**Terms.** A *capability* (cap) is an unforgeable token naming a kernel object together with the
rights its holder has over it (here R read, W write, G grant). The *CSpace* is the table of caps,
by id. seL4's `Mint` derives a new cap from an existing one with a subset of its rights; the
*capability derivation tree* (CDT) records which cap each one came from. *Fuel* is a natural
number argument that bounds how many steps a recursive walk may take, so the walk terminates even
on a cyclic or broken table.

**The guide's objects** (placeholders in `guide.dfy`, never the exercise's): a scavenger hunt
`m: map<int, Clue>`, where `Clue(points, next)` is worth `points` and names the next clue id, or
`END` (-1) for the last clue. `Linked(m)`: every next clue named is in `m`. `Hop(m, k, n)`: where
you are after following at most `n` next links from `k` (fuel `n`), stopping early at a last clue
or at an id not in `m`. `Edit(m, m')`: one edit, either `AddClue` (a new clue at a fresh id whose
next clue exists) or `DropClue` (remove a clue no clue names as its next). `Edits(tr)`: a run of
edits from the empty hunt. `Perk = Snack | Torch | Compass`: a small enum for the set
experiments.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M247` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call, a recursive call, or an `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved (inside `Inv`, in the trace lemma) | some step breaks `Inv` from a state your `Inv` still allows | a stronger `Inv` (R1) |
| a precondition for this call could not be proved (at a recursive call) | the hypothesis needs a fact at the next entry (`c in cs` for the parent) that the context lacks | an invariant that gives it (R1) |
| cannot prove termination; try supplying a decreases clause / decreases expression at index 1 must be bounded below by 0 | the recursive call changes another parameter than the fuel, so the default measure does not shrink | `decreases n` (R3) |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q` does not prove `Q` | the missing call in the body (R6) |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a forall statement whose body is more than one lemma call, without `ensures`; warnings fail the checker | add `ensures` (R6) |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the statement has an empty body, or no `ensures` to trigger on | put the lemma call in the body (R5) or add `ensures` (R6) |

---

## Part 1 · `Inv`

Statement: yours to write. A predicate on one state that holds at `Init`, is kept by every `Next`
step, and gives `Safety`. `Safety` talks about `Up`, a walk of any length through the CDT, while
each step changes one entry of `cs`: carry instead a **local** fact, each derived cap against its
direct parent only, and stretch it over `Up` at the end (Part 2).

**R1 · a fresh key `k !in m`** changes the **context**: no entry is stored at `k`, so `m[k := c]`
changes no old entry. It does **not** say that no entry still *points* at `k`: a link to a missing
id is allowed unless an invariant forbids it. `Linked(m)` (every link lands in the map) forbids it,
and then freshness gives "nobody names `k`". An invariant that only says "*if* the target is
present, *then* …" leaves dangling links, and a fresh key can later be filled in under them.
Placeholders: the hunt `m: map<int, Clue>`, the fresh id `k`, `Linked`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k !in m` | ✗ postcondition `ensures forall j :: j in m && m[j].next != END ==> m[j].next != k` |
| probe `assert forall j :: j in m ==> m[k := c][j] == m[j];` | ✓ known |
| probe `assert forall j :: j in m && m[j].next != END ==> m[j].next != k;` | ✗ unknown |

The second probe is in `R1_dangling`, which has freshness but not `Linked`: that is the gap. In the
exercise, ask what `CreateOriginal` at a fresh `dst` does to a cap whose parent id is `dst`.

**R2 · set operators `a * b` and `a <= b`** change the **context** with no step: membership is
known element by element, so `a * mask <= a` and the transitivity of `<=` are automatic. The other
direction is not: a mask can only drop rights. Placeholders: `a b mask: set<Perk>` with `a <= b`.

| Experiment | Verifier |
|---|---|
| probe `assert a * mask <= a;` | ✓ known |
| probe `assert a * mask <= b;` | ✓ known |
| probe `assert a <= a * mask;` | ✗ unknown |

So `Mint` keeps "rights within the parent's" with no step: the new cap's rights are
`cs[src].rights * mask`.

## Part 2 · `Safe`

Statement: every state of every trace satisfies `Safety`. Prove it in three helpers: `Inv` at every
index (induction along the run, R4), `Inv` gives the `Safety` facts for one cap and one fuel
(induction on the fuel, R3), and forall statements that collect them (R5, R6).

**R3 · induction on fuel** changes the **context** and the **goal list**. The recursive call at the
next entry with `n - 1` is the induction hypothesis there; one unfolding of `Hop` (automatic) links
`Hop(m, k, n)` to `Hop(m, m[k].next, n - 1)`. The call passes a *different* `k`, so Dafny's default
measure (the parameters in order) does not shrink: `decreases n` names the fuel. With
`{:induction false}` the recursive call is the only source of the hypothesis. Placeholders: `m`,
`k in m`, `n: nat`, the walk `Hop`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases n` | ✗ termination `R3_stays(m, m[k].next, n - 1);` |
| probe `assert Hop(m, k, n) == Hop(m, m[k].next, n - 1);` | ✓ known |
| off R3 `R3_stays(m, m[k].next, n - 1);` | ✗ postcondition `ensures Hop(m, k, n) in m` |

The first row is two errors at the call: "cannot prove termination" and "decreases expression at
index 1 must be bounded below by 0" (index 1 is `k`, an `int`).

**R4 · induction along a run** changes the **context**. To know a fact at every state of `tr`,
prove it at one index `i` by induction on `i`: the recursive call at `i - 1` is the hypothesis, and
the run predicate links `tr[i - 1]` to `tr[i]`. A local invariant is kept by each edit with no step
lemma, and Dafny splits the `exists` in `Edit` by itself. At `i == 0` the start state gives it.
Placeholders: `tr: seq<map<int, Clue>>`, `Edits`, `Linked`.

| Experiment | Verifier |
|---|---|
| probe `assert Edit(tr[i - 1], tr[i]);` | ✓ known |
| off R4 `R4_run(tr, i - 1);` | ✗ postcondition `ensures Linked(tr[i])` |

**R5 · `forall k, n: nat | R(k) { L(k, n); }`** changes the **context**: `L`'s `ensures` at every
`k` with `R(k)` and every `n` becomes known. One lemma call in the body: no `ensures` needed.
Placeholders: `m`, the per-entry lemma `R3_stays`.

| Experiment | Verifier |
|---|---|
| off R5 `forall k, n: nat \| k in m { R3_stays(m, k, n); }` | ✗ postcondition `ensures forall k, n: nat :: k in m ==> Hop(m, k, n) in m` |

**R6 · `forall i | R(i) ensures Q(i) { … }`** changes the **context**: the body must prove `Q(i)`
for an arbitrary `i` (its own goal, "postcondition of forall statement"), then
`forall i :: R(i) ==> Q(i)` is known. A body with two calls needs the `ensures`; without it Dafny
warns that the conclusion will not be known outside the statement. Placeholders: `m`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R6 `R3_stays(m, k, n + 1);` | ✗ forall postcondition `ensures Hop(m, k, n) in m && Hop(m, k, n + 1) in m` |

### Worked combination

**W1 · R3 with two conclusions:** along the hunt, points never go up. The first conclusion (the
walk lands in the map) is what makes the second, which reads `m[Hop(m, k, n)]`, well-formed, and
both come out of one induction. The local fact in the `requires` compares each clue with its next
clue only; the induction stretches it over any number of hops.

| Experiment | Verifier |
|---|---|
| off W1 `W1_countdown(m, m[k].next, n - 1);` | ✗ postcondition `ensures Hop(m, k, n) in m && m[Hop(m, k, n)].points <= m[k].points` |

The row is two errors, one per conjunct of the `ensures`. The exercise's fuel lemma compares rights
(`<=` on sets, R2) and objects instead of points, and walks up parent links instead of next links.

## Traps

- **`Inv := Safety` does not work.** `Safety` is not even kept by the steps: from a state with a
  dangling parent id, `CreateOriginal` can fill that id with a cap on another object. And Dafny
  would need lemmas on how `Up` changes under each step. The checkpoint: 2 errors, in `TraceInv`
  and at `UpBound`'s recursive call.
- **`decreases n`.** The fuel lemma's recursive call changes the cap too, so without it:
  "cannot prove termination" at the call.
- **`{:induction false}` on the fuel lemma.** With `decreases n` and *without* the attribute,
  Dafny proves `UpBound` by its own induction even with an empty body, so SKELETON · Safe step 2
  can be skipped that way. Either is accepted; the recursive call is the proof you can read, and
  the same shape is required in the trace lemma (next bullet). Without the attribute, without `decreases n` and with
  an empty body, it fails: 3 errors, one per conclusion.
- **The trace lemma needs its recursive call.** Dafny does not do this induction by itself, with
  or without `{:induction false}`.
- **Two calls in a forall statement need `ensures`.** Without it: two warnings ("the conclusion of
  the body of this forall statement will not be known outside the forall statement", "Could not
  find a trigger") and the outer postcondition error. Warnings fail the checker.
- **An empty forall statement** gives the trigger warning and the postcondition error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a local invariant over a map of links | one `forall` over the keys, each entry against the entry it links to | R1 |
| nobody points at a fresh key | a "every link lands in the map" conjunct, plus `k !in m` | R1 |
| rights only shrink under a mask | nothing: `a * mask <= a` is automatic | R2 |
| chain two subsets | nothing: `a <= b && b <= c ==> a <= c` is automatic | R2 |
| induction on fuel | `if n > 0 && … { L(m, m[k].next, n - 1); }` and `decreases n` | R3 |
| read the entry a walk lands on | conclude `Hop(m, k, n) in m` first, in the same lemma | W1 |
| the invariant at every index of a run | `lemma L(tr, i) requires IsTrace(tr) && 0 <= i < \|tr\| ensures Inv(tr[i]) { if i > 0 { L(tr, i - 1); } }` | R4 |
| a lemma for every key and every fuel | `forall k, n: nat \| k in m { L(m, k, n); }` | R5 |
| several calls per index | `forall i \| 0 <= i < \|tr\| ensures Q(i) { A(i); B(i); }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
