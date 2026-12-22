# H151 · Prioritized MAPF with an exact reservation table: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (W3 is the
method `W3_keep`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M266 (First conflict between two agents' plans): wait-at-goal plans `Pos`,
`ConflictAt`, ticks bound as `t: nat`, and the horizon step. Dafny basics: lemmas, datatypes,
sequences, sets and maps, `for` loops with invariants, `exists` and `forall` in specs.
**New here:** designing an abstraction invariant that says exactly what a data structure holds;
picking a witness of a known `exists` with `:|`; giving the witness of an `exists` goal as one
term; `forall` statements; membership in a set comprehension; a fact lemma for a recursive
helper; induction over a fold; a compiled structure tied to a ghost fold by a loop invariant;
refuting a "never" by naming the tick past both ends.

**The domain in one paragraph.** In prioritized planning, the simplest practical approach to
multi-agent path finding (MAPF), robots are planned one at a time in priority order, and each
new plan must avoid the plans committed before it. Planners such as cooperative A* (Silver,
2005) keep a **reservation table** for that: every committed (cell, tick) is reserved, and a
search for the next robot only expands moves into free reservations, so the check is a few
lookups instead of a scan over every committed plan. The table must be **exact**: if it
reserves too little, two robots collide; if it reserves too much, a free plan is rejected. Two
details make that subtle. A robot that has finished waits at its goal forever (wait-at-goal,
`Pos`), so its goal is reserved for every tick after it parks, not for finitely many; and a new
robot that parks on a cell another robot will drive through later collides too. That is what
`last` and `park` are for. The model: `Cell(r, c)` over integers, plans `seq<Cell>` with at
least one cell, vertex and swap conflicts at every tick `t: nat`. `Cell` (with its comment) is
word for word the text of E140 (Grid neighbours, 4-connected) and the topic's other grid
problems; `Pos` and `ConflictAt` (with their comments) are word for word M266's. Not modelled:
the search that proposes candidate plans (they are given), the grid and its obstacles (a plan
need not be a legal path; a conflict check does not need it), robot size, and following
conflicts.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H151` checks that. To try a SKELETON
checkpoint on the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and the conjunct inside it) | at that point the verifier cannot show that `ensures`. With a predicate such as `TableInv` in the `ensures`, the related locations name each conjunct it failed | a step for that conjunct: a witness (R2), a `forall` statement (R3), a lemma call |
| possible violation of postcondition of forall statement | a `forall x \| P(x) ensures Q(x) { … }` whose body does not prove `Q(x)` for an arbitrary `x` | the missing step inside the body (R2, R4) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var i :\| P(i);` where `exists i :: P(i)` is not known there | supply the exists (an invariant clause, a lemma call), or check that the clause is in `TableInv` |
| assertion might not hold | the asserted fact is not known there | the step or lemma call that supplies it |
| a precondition for this call could not be proved | a lemma or method called where its `requires` is not known (+ related location: the clause) | prove it first, e.g. the recursive call that gives `TableInv` (R5) |
| function precondition could not be proved | an application `F(x)` where `F`'s `requires` is not known, e.g. `Build(committed)` before anything says `AllNonempty(committed)` | put the invariant or `requires` that gives it before the use (invariants are read in order) |
| this invariant could not be proved to be maintained by the loop | one pass of the body can break the invariant | the lemma call in the body (here `CheckExact`), or the invariant that ties the table to the plans |
| value does not satisfy the subset constraints of 'nat' | an `int` where a `nat` is expected: an untyped bound variable `t` in `forall c, t` | `forall c: Cell, t: nat :: …` |
| Verification out of resource | the verifier gave up (resource limit) before finding a proof; often a missing extensionality step leaves it searching | the step (R6), not a bigger limit |
| Warning: Triggers were added to this quantifier that may introduce matching loops | a set comprehension whose element mentions `p[t]` and `p[t + 1]`, so using it at one `t` triggers it at `t + 1`, and so on (the same element in `Check`'s bounded `forall … ==> … !in tb.eres` gives no warning). The checker treats warnings as errors | name the element with a function: `Move(p, t)` (then R4 for membership) |

---

## Part 1 · `Add`

Statement: yours to design. `Add(tb, p)` is the table after committing plan `p`: the entries `p`
adds to `vres`, `eres`, `last` and `park`. It is a compiled function, so it may use set
comprehensions over a bounded range, map updates and recursive helper functions, but no ghost
function. What the entries mean is fixed by your `TableInv` (Part 3); write the two together.
Two plans can write the same map key, so decide which tick to keep: `AddInv` holds for every
table, and keeping the wrong one fails it (Traps).

**R4 · `assert Pair(doc, k) in Pairs(doc);`** changes the **context**. Membership in a set
comprehension `set k | R(k) :: f(k)` is an `exists` over `k`, and the verifier finds the `k`
only from a term that looks like the element `f(k)`. With an inline element such as
`(doc[k], k)` that term is usually already there (probe). With a function call `Pair(doc, k)`
it is not, until the assert writes it. Use a function when the element reads two neighbouring
entries (`p[t]` and `p[t + 1]`), since inline that is a matching loop. Placeholders:
`doc: seq<int>` (a document of word ids), `Pair(doc, k) = (doc[k], doc[k + 1], k)`,
`Pairs(doc)` the set of all of them, `Put(ix, doc)` adds the `(word, position)` pairs.

| Experiment | Verifier |
|---|---|
| probe `assert (doc[k], k) in Put({}, doc);` | ✓ known |
| off R4 `assert Pair(doc, k) in Pairs(doc);` | ✗ postcondition `ensures (doc[k], doc[k + 1], k) in Pairs(doc)` |

The same holds for a `forall` whose element is a function call, such as a compiled test
`Clean(bad, doc)`: `forall k: nat :: k + 1 < |doc| ==> Pair(doc, k) !in bad` (no bigram of
`doc` is banned). Known as a fact, it says nothing about the bigram at `k` until a term
`Pair(doc, k)` is in the proof: `assert Pair(doc, k) !in bad;` writes it (the probe before it
fails). Written out, `CleanInline`: `forall k: nat :: k + 1 < |doc| ==> (doc[k], doc[k + 1], k)
!in bad`, it needs no step and gets **no** matching-loop warning (the guide's `R4_inline`
verifies with an empty body). The difference is the trigger, the terms that make the verifier use
a quantifier at some `k`. For this `forall` Dafny picks `doc[k]` and `doc[k + 1]` together, which
does not loop; for the set comprehension it picks `doc[k]` alone, and each use at `k` creates
`doc[k + 1]`, which starts the next one. (A `forall` can get the warning too, with other index
patterns, such as `s[i]` with `s[(i - 1) / 2]`.) So in `Check`, write the reverse move inline,
`(p[t + 1], p[t], t) !in tb.eres`; if you name it with a function `RevMove(p, t)`, `CheckSound`
must mention `RevMove(p, t)` at each tick `t` (Part 6).

| Experiment | Verifier |
|---|---|
| probe `assert (doc[k], doc[k + 1], k) !in bad;` | ✗ unknown |
| off R4 `assert Pair(doc, k) !in bad;` | ✗ postcondition `ensures (doc[k], doc[k + 1], k) !in bad` |

**R5 · a recursive lemma call `R5_keeps(m[doc[i] := i], doc, i + 1);`** changes the
**context**: the lemma's `ensures` for the rest of the walk becomes known (the induction
hypothesis). A helper that walks `p` forward from tick `i` (`Seen(m, doc, i)`, the
exercise's map for `last` if you build it that way) gets its facts from such a lemma: the call
is at `i + 1` with the updated map, and `decreases |doc| - i` is its measure.
`{:induction false}` turns off Dafny's own induction, so the call is the only source of the
hypothesis. A map update `m[x := v]` has `x` as a key with value `v` and keeps every other key's
value (probe). The call gives both kinds of fact the exercise's `last` needs: the keys survive
(first `ensures`), and each stored value is an old value or a position at or after `i` where
the word occurs (second `ensures`, a witness clause). The value itself is the witness, so the
clause has no `exists`; written inline, as here, it needs no step besides the call. (In the
exercise the same clause, inline or wrapped in a named ghost predicate, is proved by the call
alone.) Placeholders: `m: map<int, nat>`, `Seen(m, doc, i)`: from position `i` on, each word's
last position.

| Experiment | Verifier |
|---|---|
| probe `assert doc[i] in m[doc[i] := i];` | ✓ known |
| off R5 `R5_keeps(m[doc[i] := i], doc, i + 1);` | ✗ postcondition `ensures forall c :: c in m ==> c in Seen(m, doc, i)` · ✗ postcondition `ensures forall c :: c in Seen(m, doc, i) ==>` |

## Part 2 · `Check`

Statement: yours to design. `Check(tb, p)` is true exactly when `p` conflicts with no plan in
the table, and it reads only `tb` and `p`. Split `p`'s ticks at `T = |p| - 1`, where `p`
stops. Before `T`, `p` moves: look up its cell at each tick (vertex), its reverse move (swap),
and robots already parked on its cell. From `T` on, `p` stands on its goal forever: any robot
that ever stands there at a tick `>= T`, moving or parked, collides with it. A bounded
quantifier `forall t :: 0 <= t < |p| ==> …` is compiled, so `Check` can be one boolean
expression; set membership `x in s` and map lookups `m[x]` (after `x in m`) are compiled too.
The tests may overlap at the boundaries: a robot parked on `p[t]` from exactly tick `t` is also
in `vres` at `t`, and tick `T` is covered both by the `vres` test and by the goal tests. So
`tb.park[p[t]] < t`, a first `forall` that stops at `t < |p| - 1`, or `tb.last[g] > |p| - 1` (`g`
the goal) verifies too; every collision must be caught by some test, not by exactly one.
Write the reverse move inline in the `forall`, `(p[t + 1], p[t], t) !in tb.eres`: inside a
bounded `forall` that gives no matching-loop warning (unlike `Add`'s set comprehension) and
needs no step later. A function such as `RevMove(p, t)` also works, but then `CheckSound`
needs one more line (R4, Part 6). No other new entry: the proof that `Check` is right is in
Parts 6 and 7.

## Part 3 · `TableInv`

Statement: yours to design. `TableInv(tb, plans)` says exactly what each field of `tb` holds
about `plans`. "Exactly" means both directions: every entry has a plan that put it there (so a
rejection has a witness conflict), and every plan's entries are there (so an acceptance is
safe). With the stub `true`, `AddInv` and `BuildInv` hold by themselves, but `CheckSound`
cannot be proved for any useful `Check`. Name the body of each `exists` as a ghost predicate:
the two entries below show why.

**R1 · `var d :| Has(docs, d, k, w);` (a such-that)** changes the **context**: when
`exists d :: Has(docs, d, k, w)` is known, it names one such `d`, and `Has(docs, d, k, w)` is
known for it. Facts about that `d` can then be stated: here, the same `d` is a document of the
longer collection. The `exists` is known (probe) but unused until a `d` is named. Placeholders:
`docs: seq<seq<int>>`, `Has(docs, d, k, w)`: document `d` has word `w` at position `k`;
`ix: set<(int, nat)>` an index, `Indexes(ix, docs)`: it holds exactly the pairs some document
has.

| Experiment | Verifier |
|---|---|
| probe `assert exists d :: Has(docs, d, k, w);` | ✓ known |
| off R1 `var d :\| Has(docs, d, k, w); assert Has(docs + [doc], d, k, w);` | ✗ postcondition `ensures exists d :: Has(docs + [doc], d, k, w)` |

**R2 · `assert Has(docs + [doc], |docs|, k, doc[k]);`** changes the **context**: it puts the
term `Has(docs + [doc], |docs|, k, doc[k])` into the proof. A goal `exists d :: Has(…)` is
proved only from such a term: the verifier does not invent the witness `d`, even when it knows
every fact about it (probe). That is why the body of an `exists` gets a name: the witness is
then one term to assert. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| probe `assert (docs + [doc])[\|docs\|] == doc;` | ✓ known |
| off R2 `assert Has(docs + [doc], \|docs\|, k, doc[k]);` | ✗ postcondition `ensures exists d :: Has(docs + [doc], d, k, doc[k])` |

## Part 4 · `AddInv` (milestone)

Statement: adding a plan keeps the invariant: `TableInv(tb, plans)` gives
`TableInv(Add(tb, p), plans + [p])`. Each clause of `TableInv` is a `forall`, so the proof is
one `forall` statement per clause.

**R3 · `forall w: int, k: nat | P(w, k) ensures Q(w, k) { … }` (a forall statement)** changes
the **goal list**: it proves `Q` for every pair by proving it for one arbitrary pair in the
body, where steps about that pair can be written (in the guide, a call of R1's lemma).
Afterwards the whole `forall` is known. A quantified clause of an invariant is proved this way.
Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| off R3 `forall w: int, k: nat \| (w, k) in ix ensures exists d :: Has(docs + [doc], d, k, w) { R1_pick(ix, docs, doc, w, k); }` | ✗ postcondition `ensures forall w: int, k: nat :: (w, k) in ix ==> exists d :: Has(docs + [doc], d, k, w)` |

### Worked combination

**W1 · R1 + R2 + R3:** `Put` keeps the index exact, `Indexes(Put(ix, doc), docs + [doc])`. One
`forall` statement over every pair (R3); in its body both directions of the iff. An old pair
has a document `d` in `docs` (pick it, R1), which is also a document of `ds = docs + [doc]`
(R2). A new pair comes from `doc`, which is document `|docs|` of `ds` (R2). A document of `ds`
before `|docs|` is a document of `docs` (R2 again, so the old index's clause applies).
Membership in `Put`'s comprehension needs no step: its element is inline.

| Experiment | Verifier |
|---|---|
| off W1 `if (w, k) in ix { var d :\| Has(docs, d, k, w); assert Has(ds, d, k, w); }` | ✗ forall postcondition `ensures (w, k) in Put(ix, doc) <==> exists d :: Has(ds, d, k, w)` |
| off W1 `if (w, k) in Put(ix, doc) - ix { assert Has(ds, \|docs\|, k, w); }` | ✗ forall postcondition `ensures (w, k) in Put(ix, doc) <==> exists d :: Has(ds, d, k, w)` |
| off W1 `if d < \|docs\| { assert Has(docs, d, k, w); }` | ✗ forall postcondition `ensures (w, k) in Put(ix, doc) <==> exists d :: Has(ds, d, k, w)` |

The exercise's `vres` and `eres` clauses are W1 with plans for documents. For `eres`, whose
element is a function call, a new move also needs R4's membership assert. For `last` and
`park` the two directions are the bound (every visit or parking is covered) and the witness
(the stored tick belongs to some plan).

## Part 5 · `BuildInv` (milestone)

Statement: `TableInv(Build(plans), plans)`, by induction on `|plans|`: the table of all plans
is the table of all but the last, plus the last (`Build`'s body).

**R6 · `assert docs[..|docs| - 1] + [docs[|docs| - 1]] == docs;`** changes the **context**. A
fact proved about "the collection without its last element, plus that element" is not, to the
verifier, a fact about `docs`: the two are different terms until the assert makes it compare
them element by element (extensionality). A fold that peels the last element (`Of`, `Build`)
needs exactly this step in its induction. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| off R6 `assert docs[..\|docs\| - 1] + [docs[\|docs\| - 1]] == docs;` | ✗ postcondition `ensures Indexes(ix, docs)` |

### Worked combination

**W2 · R5 + R6 + W1:** the folded index is exact, `Indexes(Of(docs), docs)`. The recursive call
gives the index of all but the last document (R5's kind of call, on a shorter sequence); W1
adds the last one; R6's step turns `init + [last]` back into `docs`.

| Experiment | Verifier |
|---|---|
| off W2 `W2_of(init);` | ✗ precondition `W1_put(Of(init), init, docs[\|docs\| - 1]);` |
| off W2 `W1_put(Of(init), init, docs[\|docs\| - 1]);` | ✗ postcondition `ensures Indexes(Of(docs), docs)` |
| off W2 `assert init + [docs[\|docs\| - 1]] == docs;` | ✗ postcondition `ensures Indexes(Of(docs), docs)` |

Without the recursive call, the requires of W1's lemma (`Indexes(Of(init), init)`) is unknown
at the call. In the exercise, dropping the extensionality step makes the verifier run out of
resources instead (see the SKELETON checkpoint): the same missing fact, a different symptom.

## Part 6 · `CheckSound` (milestone)

Statement: if `Check(tb, p)` and `TableInv(tb, plans)`, then `p` conflicts with no single plan
`q = plans[i]`, at any tick. A `forall` statement over every tick `t: nat` (R3). Inside it the
verifier knows `Check`'s tests and `TableInv`'s clauses, but those are `forall`s: they say
nothing about `q` until a term mentions `q`'s entry at `t`. So assert the entries `q` makes
(R2): its visit at `t` (when `t < |q|`), its move at `t` (when `t + 1 < |q|`), and its parking.
With `Check`'s tests written inline (`(p[t], t)`, `(p[t + 1], p[t], t)`), each kind of conflict
is then ruled out with no further step, for ticks inside both plans, after `q` parks, and after
`p` parks. `Check`'s own `forall`s are quantifiers too: a test whose element is a function call,
such as `RevMove(p, t) !in tb.eres`, fires only when that term appears (R4's second half). Then
add `if t + 1 < |p| { var r := RevMove(p, t); }` to the body; without it: "possible violation of
postcondition of forall statement" at `ensures !ConflictAt(p, q, t)`.

## Part 7 · `CheckComplete` (milestone)

Statement: if `p` conflicts with no plan, `Check(tb, p)` is true. Each test of `Check`, by
contradiction: if the table holds the entry, `TableInv` gives a plan that put it there (pick it,
R1), and a collision with that plan at a tick you name contradicts the `requires`. For the
tests over `p`'s ticks the tick is `t` itself. For the goal cell in `last` with a late value, it
is that value. For the goal cell in `park`, both robots stand on the goal forever, and the tick
must be past both plans' ends:

**R7 · `assert Show(a, |a| + |b|) == Show(b, |a| + |b|);` (a tick past both ends)** changes the
**context**: it is R2's witness for `exists t: nat`, at a tick where both sequences already
show their last entries. A tick inside one of them is no good (probe: at `|a| - 1`, `b` may not
have ended yet). Refuting "never in conflict" (a `forall` over every tick) needs such a tick
too: one term `ConflictAt(p, q, h)` at a tick `h` past both plans. Placeholders: `a b: seq<int>`
nonempty, `Show(s, t)`: `s[t]`, or the last entry after `s` ends (like `Pos`).

| Experiment | Verifier |
|---|---|
| probe `assert Show(a, \|a\| - 1) == Show(b, \|a\| - 1);` | ✗ unknown |
| off R7 `assert Show(a, \|a\| + \|b\|) == Show(b, \|a\| + \|b\|);` | ✗ postcondition `ensures exists t: nat :: Show(a, t) == Show(b, t)` |

## Part 8 · `CheckExact`

Statement: on `Build(plans)`, `Check(…, p)` is true exactly when `p` conflicts with none of
`plans`. This is the frozen claim the rest serves: it is stated without `TableInv`, so it holds
for your design whatever `TableInv` is. The proof: `BuildInv` gives `TableInv(Build(plans),
plans)`; one direction is `CheckSound` for each plan, in a `forall` statement (R3); the other is
`CheckComplete`.

## Part 9 · `Commit`

Statement: go through `cands` in order and keep each candidate that conflicts with none kept so
far. The `ensures` pin the result down: the kept plans are pairwise free, they are candidates in
their original order (`idx` strictly increasing, `committed[j] == cands[idx[j]]`), and every
candidate not kept conflicts with a kept plan that came before it. So "keep nothing" fails the
last `ensures`, and "keep everything" fails the first.

### Worked combination

**W3 · W2 in a loop:** keep the nonempty documents and their index. The invariant ties the
compiled index to the ghost fold over what was kept, `ix == Of(kept)`. `Of(kept + [x])` unfolds
to `Put(Of(kept), x)` by itself (probe): the verifier knows `(kept + [x])[..|kept|] == kept`.
After the loop, W2 makes the index exact.

| Experiment | Verifier |
|---|---|
| off W3 `invariant ix == Of(kept)` | ✗ postcondition `ensures Indexes(ix, kept)` |
| off W3 `invariant forall d :: 0 <= d < \|kept\| ==> \|kept[d]\| > 0` | ✗ postcondition `ensures forall d :: 0 <= d < \|kept\| ==> \|kept[d]\| > 0` |
| probe `assert Of(kept + [docs[i]]) == Put(Of(kept), docs[i]);` | ✓ known |
| off W3 `W2_of(kept);` | ✗ postcondition `ensures Indexes(ix, kept)` |

The exercise is W3 with the table for the index and `Check` deciding what to keep: the
invariants are `PairwiseFree(committed)`, `tb == Build(committed)` and the `idx` facts, and each
pass starts with `CheckExact(committed, cands[k])`, which turns `Check(tb, cands[k])` into "free
of every kept plan" (keep it) or "conflicts with one" (the witness for the last `ensures`).

## Traps

- **Untyped tick variables.** In `forall c: Cell, t :: (c, t) in tb.vres <==> …`, `t` is an
  `int`, and `Visit(plans, i, t, c)` with a `nat` parameter gives "value does not satisfy the
  subset constraints of 'nat'". Bind `t: nat` (and `T: nat`) in every clause.
- **Exists bodies need names.** An inline `exists i :: 0 <= i < |plans| && t < |plans[i]| &&
  plans[i][t] == c` works in a clause, but proving it needs the witness as a term, and
  picking it with `:|` repeats the whole body. A named ghost predicate (`Visit(plans, i, t, c)`)
  makes both one term (R1, R2).
- **A named predicate carries its own range test.** `Visit` is `0 <= i < |plans| && t <
  |plans[i]| && plans[i][t] == c`, not `plans[i][t] == c` alone: the clause `forall c: Cell, i,
  t: nat :: Visit(plans, i, t, c) ==> …` ranges over every `i` and `t`, so the body must be
  well-formed for all of them. Without the test, Dafny reports "index out of range" twice in
  `Visit`'s body, and more errors where it is used.
- **`park` keeps the earliest tick, `last` the latest.** A robot parked on a cell from tick `T`
  occupies it at every tick `>= T`, so the table must remember the earliest parking; a robot
  visiting a cell matters to a later robot parking there if the visit is late, so it must
  remember the latest visit. `Add` that keeps the later parking tick fails `AddInv` ("possible
  violation of postcondition of forall statement" on the park bound).
- **A comprehension element with `p[t]` and `p[t + 1]`** gives a matching-loop warning (an error
  here). Name it with a function, `Move(p, t)`, and then assert membership where needed (R4).
  The same element inside `Check`'s bounded `forall`, `(p[t + 1], p[t], t) !in tb.eres`, gives
  no warning: keep it inline there. Named as `RevMove(p, t)`, it needs the term in `CheckSound`.
- **Invariant order in `Commit`.** `invariant tb == Build(committed)` before
  `invariant PairwiseFree(committed)` gives "function precondition could not be proved":
  invariants are checked for well-formedness in order, and `Build` needs `AllNonempty`, which
  `PairwiseFree` supplies.
- **A missing extensionality step can look like a timeout.** Without R6's step in `BuildInv`,
  Dafny reports "Verification out of resource", not a failed postcondition.
- **`{:induction false}`.** `BuildInv` and a helper's fact lemma are inductions whose call you
  write; `{:induction false}` keeps Dafny from trying its own, so a missing call shows up as an
  error at once.
- **Invariants in index form.** Write `forall j :: 0 <= j < |idx| ==> …`, not statements about
  slices `idx[..k]`: the index form is the `ensures` with `|cands|` replaced by `k`, so the
  verifier matches the two term for term.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a witness from a known `exists` | `var i :\| Visit(plans, i, t, c);` | R1 |
| prove `exists i :: P(i)` | `assert P(w);` for a concrete `w` (name `P` as a ghost predicate) | R2 |
| prove a `forall` clause pointwise | `forall c: Cell, t: nat \| … ensures Q(c, t) { … }` | R3 |
| a new element is in `set t \| R(t) :: F(p, t)` | `assert F(p, t) in S;` (inline elements: no step) | R4 |
| use `forall t :: … ==> F(p, t) !in S` at one `t` | mention `F(p, t)` (or write the element inline) | R4 |
| facts of a forward recursive helper | `{:induction false}` lemma, call at `i + 1`, `decreases \|p\| - i` | R5 |
| "init + [last]" is the whole sequence | `assert s[..\|s\| - 1] + [s[\|s\| - 1]] == s;` | R6 |
| refute "never conflicts" with a parked robot | `assert ConflictAt(p, q, \|p\| + \|q\|);` | R7 |
| keep an invariant through an append | one `forall` statement per clause, both directions | W1 |
| induction over a fold (`Build`) | recursive call on `plans[..n-1]`, the step lemma, R6 | W2 |
| a compiled table equal to a ghost fold | `invariant tb == Build(committed)` (after `PairwiseFree`) | W3 |
| the latest visit / earliest parking per cell | `if c in m && m[c] >= t then m else m[c := t]` (and `<=` for park) | |
| "no conflict at any tick" | `forall t: nat :: !ConflictAt(a, b, t)`, ticks past both ends included | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
