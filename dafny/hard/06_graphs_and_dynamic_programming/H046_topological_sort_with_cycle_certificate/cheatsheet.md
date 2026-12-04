# H046 · Topological sort with a cycle certificate: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices, sets; walk induction with `{:induction false}` (E093); the counting lemmas
of M072 (a recursive set of values, its member lemma, "no repeats ⇒ as many values as entries",
"members below `n` ⇒ at most `n` of them"). **New here:** a set built by a loop so that its size is
known, a set that shrinks by one member per round, a search with a flag and an early `return`, a
named predicate around an `exists` to stop a matching loop, a lemma with an out-parameter built by
recursion, and an `exists` goal proved by writing down its witness.

**The matrix model.** The vertices are `0 .. n - 1`, where `n = |M|`. `M: seq<seq<bool>>` is an
**adjacency matrix**: `M[u][v]` is true when there is an edge `u -> v`. `SquareB(M)` says every row
has `n` entries, so `M[u][v]` is defined for all vertices `u, v`. Self-loops (`M[u][u]`) are
allowed; there are no parallel edges. A **walk** is a sequence of vertices, each with an edge to the
next. `CycleIn(M, p)`: `p` is a walk of at least 2 vertices that ends where it starts (a self-loop
`[u, u]` counts). A **topological order** lists every vertex once (`|order| == n`, entries below
`n`, `Distinct(order)`: no entry twice) so that every edge goes strictly forward: for positions
`i <= j`, `M[order[j]][order[i]]` is false (with `i == j`, no self-loops). A graph has a topological
order exactly when it has no cycle; each time `TopoSort` answers, it proves whichever of the two
holds: it returns an order, or proves that a cycle exists.

**Kahn's algorithm**, the version used here. `S` is the set of vertices not placed yet. A **source**
of `S` is a vertex of `S` with no edge into it from a vertex of `S`. Each round places a source of
`S` last in `order` and removes it from `S`. If `S` has no source, every vertex of `S` has a
predecessor in `S` (`HasPred`), so walking backwards from any vertex of `S` never gets stuck: a walk
of `n + 1` vertices exists, two of them are equal, and the part between them is a cycle.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H046` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at this `return` (or the end) does not imply that `ensures` | an invariant or call that supplies the fact; for an `exists` goal, an `assert` naming the witness (R6) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant (another conjunct that the body needs) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or how the set was built (R1) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| P(x);` with no known `exists x :: P(x)` | supply the `exists`: a size fact (R2), or the lemma call that rules out the other case |
| a precondition for this call could not be proved (+ related location: the `requires`) | the callee's `requires` is not known at the call | the lemma call or invariant that gives it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| decreases clause might not decrease | a recursive call on an argument that is not smaller | call on `k - 1` (or a shorter prefix) |
| Verification out of resource | the solver ran out of its budget, often a **matching loop** (a quantifier whose use creates the term that triggers it again) | wrap the `exists` in a named predicate (R4) |
| Warning: Could not find a trigger for this quantifier | a quantifier (here a set comprehension) has no term to instantiate it on; under `./check` warnings are errors | build the set another way (R1) |

---

## Part 1 · `TopoSort`

Statement: given a square adjacency matrix `M`, return `ok` and a topological order of `M`, or
`!ok`, in which case `exists p :: CycleIn(M, p)` must hold. That certificate is ghost: the method
proves a cycle exists, it does not return one. When `!ok` the spec says nothing about `order`, so
`return false, order;` (whatever `order` holds then) is fine. The method calls FindSource (Part 2) once per
round and, on failure, BackwardWalk (Part 3) and RepeatGivesCycle (Part 4).

### The set of vertices not placed yet

**R1 · `S := S + {x}` in a loop** builds the set `{0, …, n - 1}` with a size the verifier knows. Two
invariants change the **goal list**: membership (every member is below `x`, so `x` is new) and
the size `|S| == x`. Adding an absent value adds one to the size; adding a present one adds
nothing, so without the membership invariant the size invariant is not maintained. Placeholders:
`n: nat`, `S: set<int>`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall y :: y in S ==> 0 <= y < x` | ✗ invariant maintained `invariant \|S\| == x` |
| off R1 `invariant \|S\| == x` | ✗ postcondition `ensures \|S\| == n` |
| probe `assert x !in S;` | ✓ known |

The one-line `set y | 0 <= y < n` is no shortcut: it gets the warning "Could not find a trigger for
this quantifier" (an error under `./check`), and its size is not known either.

**R2 · `S := S - {v}`** changes the **context**: when `v` is a member, `|S - {v}| == |S| - 1`, and
every fact "for all `y` in `S`" holds for the smaller set with no step. A size above 0 gives a
member: from `|S| > 0` (or any `v in S`) the verifier knows `exists y :: y in S`, so
`var y :| y in S;` may pick one. Removing a member can empty the set, so nothing is known about a
member of `S - {v}`. Placeholders: `S: set<int>`, `v: int`, `n: nat`, the bound `100`.

| Experiment | Verifier |
|---|---|
| probe `assert \|S - {v}\| == n - 1;` | ✓ known |
| probe `assert forall y :: y in S - {v} ==> y < 100;` | ✓ known |
| probe `assert exists y :: y in S;` | ✓ known |
| probe `assert exists y :: y in S - {v};` | ✗ unknown |

The second probe is why the exercise's invariants "S lies below n" and "no vertex of S has an edge
into a placed vertex" survive `S := S - {v}` with no assert.

### Worked combination

**W1 · R1 + R2: empty a set one member per round.** `|S| == n - k` says a member is left while
`k < n` (R2's `exists`), and each round removes one (R2's size). After the loop `|S| == 0`, so
`S == {}`. In the exercise the same invariant makes the pick `ghost var x :| x in S;` possible in
the failure branch.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|S\| == n - k` | ✗ postcondition `ensures S == {}` · ✗ assertion `assert \|S\| > 0;` |

Without the `assert |S| > 0;` line, the same experiment reports "cannot establish the existence of
LHS values that satisfy the such-that predicate" at `var y :| y in S;`: that is what the exercise
shows without `|S| == n - k`.

## Part 2 · `FindSource` (milestone)

Statement: return `found` and a vertex `v` of `S` with no edge `u -> v` from any `u` in `S`, or
`!found`, and then every vertex of `S` (below `|M|`) has a predecessor in `S`: `HasPred(M, S, x)`.

### Searching with a flag

**R3 · a flag with two invariants** changes the **goal list** of a search. The flag starts false
and becomes true at a hit. One invariant for each value of the flag: when true, what the hit
proved; when false, that nothing scanned so far is a hit. At the end of the loop the second one
covers every candidate. Placeholders: `E: set<(int, int)>` an edge set, `S: set<int>`, `x: int`,
`n: nat` with every member of `S` in `0 .. n - 1`; `Fed(E, S, x)` says some member of `S` has an
edge into `x`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant found ==> Fed(E, S, x)` | ✗ postcondition `ensures found ==> Fed(E, S, x)` |
| off R3 `invariant !found ==> forall w :: w in S && w < u ==> (w, x) !in E` | ✗ postcondition `ensures !found ==> forall u :: u in S ==> (u, x) !in E` |

### A named `exists`

**R4 · a named predicate around an `exists`** changes the **context** it can grow. Written inline,
`forall y :: y in S ==> exists u :: u in S && (u, y) in E` is a **matching loop**: each member `y`
gives a new member `u`, which is again a member, which gives another, and the verifier runs out of
resource. Wrapped as `Fed(E, S, y)`, the `exists` opens only where `Fed` is used for one `y`: at
`assert`, at `var u :| …`, at an `ensures` that names it. The exercise's `HasPred` is this wrapper
for the matrix. A pick `var u :| P(u);` gives `P(u)` and nothing else about `u`: whatever conjunct
you leave out of `P`, the picked `u` may lack (fourth probe). Placeholders: as R3.

| Experiment | Verifier |
|---|---|
| probe `assert Fed(E, S, x);` | ✓ known |
| probe `assert exists u :: u in S && (u, x) in E;` | ✓ known |
| probe `var u :\| u in S && (u, x) in E; assert Fed(E, S, u);` | ✓ known |
| probe `var u :\| (u, x) in E; assert u in S;` | ✗ unknown |
| probe `lemma {:induction false} R4_inline(E: set<(int, int)>, S: set<int>, x: int, k: nat) returns (c: seq<int>) requires x in S requires forall y :: y in S ==> exists u :: u in S && (u, y) in E ensures \|c\| == k + 1 && c[k] == x && Linked(E, c) decreases k { if k == 0 { c := [x]; } else { var u :\| u in S && (u, x) in E; var d := R4_inline(E, S, u, k - 1); c := d + [x]; } }` | ✗ out of resource `R4_inline` |

The last probe is W2's backward chain (Part 3's shape) with `Fed` written out: the same proof that
verifies with `Fed` runs out of resource. In the exercise, writing `HasPred` out in FindSource's
`ensures` and BackwardWalk's `requires` gives "Verification out of resource" on both TopoSort and
BackwardWalk.

### Worked combination

**W2 · R3 + R4: look for a member of `S` that is not fed from `S`.** An outer loop over the
candidates `x`, R3's flag search inside it for `x in S`, and an early `return true, x;` at the
first candidate with no edge into it. A `return` inside a loop is checked against the `ensures`
with what is known at that point; the loop's invariants are not needed after it. The outer
invariant "every member below `x` is fed" uses the named `Fed` (R4) and gives the `!found` case at
the final `return`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall y :: y in S && y < x ==> Fed(E, S, y)` | ✗ postcondition `ensures !found ==> forall y :: y in S ==> Fed(E, S, y)` |
| probe `assert forall u :: u in S ==> (u, x) !in E;` | ✓ known |

FindSource is W2 with the matrix: `M[u][x]` for `(u, x) in E`, `HasPred` for `Fed`, and the inner
search written in place (or as a helper method like `R3_flag`).

## Part 3 · `BackwardWalk` (milestone)

Statement: if every vertex of `S` is below `|M|` and has a predecessor in `S`, then for every `x`
in `S` and every `k` there is a walk of `k + 1` vertices that ends at `x`.

**R5 · a lemma with an out-parameter**, `lemma L(..) returns (c: seq<int>)`, changes the **goal
list**: its `ensures` are proved about `c`, and a caller (`var d := L(..);` or `c := L(..);`)
knows them about what it got. A lemma that calls itself builds the result by recursion: the call on
`k - 1` gives `k` entries, and `c := c + [x];` adds the last one. `decreases k` is the measure, and
`{:induction false}` keeps Dafny from adding its own induction. Placeholders: `x: int`, `k: nat`;
the result is the numbers `x - k, …, x`.

| Experiment | Verifier |
|---|---|
| probe `assert c[k - 1] == x - 1 && \|c\| == k;` | ✓ known |
| off R5 `c := c + [x];` | ✗ postcondition `ensures \|c\| == k + 1 && c[k] == x` |
| probe `assert \|c\| == 3 && c[2] == x && c[0] <= x;` | ✓ known |

The last probe is in `R5_call`, a **method** that calls the lemma: TopoSort's situation. A lemma
call is a statement of its own, and its out-parameter goes in a variable that only the verifier
sees: `ghost var c := R5_down(x, 2);`. A plain `var c := R5_down(x, 2);` is accepted too: Dafny
infers that `c` is ghost because its value comes from a lemma (measured on the exercise:
`var p := BackwardWalk(M, S, x, n);` verifies). What compiled code may not do is read it:
`return false, p;` is rejected before verification with "ghost variables such as p are allowed
only in specification contexts. p was inferred to be ghost based on its declaration or
initialization." The same holds for the pick: `ghost var x :| x in S;` and plain
`var x :| x in S;` both verify in TopoSort (measured), since `S` is an ordinary set.

In BackwardWalk the entry appended is `x` and the recursive call starts at a predecessor `u` of
`x`, picked with `var u :| …` from `HasPred(M, S, x)` (R4's third probe). The pick must keep what
the recursive call needs, `u in S`, and the edge `M[u][x]`; restating all of `HasPred`'s body works,
and so does `u in S && M[u][x]` alone, because BackwardWalk's `requires` already puts every member
of `S` below `|M|` (both measured). The call's `p[k - 1] == u` and the edge `u -> x` give the new
last edge; the older edges carry over with no step, because the walk conditions are `forall`s over
positions.

## Part 4 · `DistinctBelow` and `RepeatGivesCycle` (milestones)

Statements: a sequence with no repeated entry, all entries below `n`, has at most `n` entries
(DistinctBelow). A walk of more than `|M|` vertices contains a cycle (RepeatGivesCycle).

### A witness for `exists`

**R6 · `assert P(t);` for a goal `exists c :: P(c)`** changes the **context**: it puts the term `t`
there, and the verifier then finds the `exists`. Without it the verifier has no candidate. A
segment `p[i..j + 1]` keeps every property defined by a `forall` over neighbouring positions
(`Linked`, the walk conditions of `CycleIn`) with no step. Placeholders: `E: set<(int, int)>`,
`p: seq<int>`, `i j: nat`; `Loop(E, c)`: `c` is linked, has at least 2 entries and ends where it
starts.

| Experiment | Verifier |
|---|---|
| probe `assert Linked(E, p[i..j + 1]);` | ✓ known |
| off R6 `assert Loop(E, p[i..j + 1]);` | ✗ postcondition `ensures exists c :: Loop(E, c)` |

### Counting values

**R7 · counting the values of a sequence** (M072) changes the **context** one induction at a time.
`Vals(s)` is the set of values of `s`, peeling off the last entry. `ValsIn` (every member of
`Vals(s)` occurs in `s`) needs no step: it keeps Dafny's automatic induction. `ValsCard`: with no
repeated value, `|Vals(s)| == |s|`; its step calls itself on the prefix and calls `ValsIn` on the
prefix (the last value is new). `CardRange`: a set inside `lo .. hi - 1` has at most `hi - lo`
members; its step removes the lower end `lo` and calls itself on the narrower range. Placeholders:
`s: seq<int>`, `S: set<int>`, `lo hi: int`. The exercise's sequences are `seq<nat>`: the same three
lemmas with `seq<nat>`, `set<nat>` and `lo hi: nat` verify unchanged (measured).

| Experiment | Verifier |
|---|---|
| off R7 `ValsCard(s[..\|s\| - 1]);` | ✗ postcondition `ensures \|Vals(s)\| == \|s\|` |
| off R7 `ValsIn(s[..\|s\| - 1]);` | ✗ postcondition `ensures \|Vals(s)\| == \|s\|` |
| off R7 `CardRange(S - {lo}, lo + 1, hi);` | ✗ postcondition `ensures \|S\| <= hi - lo` |

DistinctBelow is the three lemmas chained on your own `Elems(p)` with the range `0 .. n - 1`.
`CardRange(Elems(p), 0, n)` does the last step as it is; a one-bound version such as M072's
`CardBelow(S, n)` (it removes `n - 1` instead of `lo`) works just as well. Either is fine.

### Worked combination

**W3 · R6 + R7: a linked sequence of more than `hi - lo` values inside `lo .. hi - 1` contains a
loop.** Split on "no value repeats" (proof by contradiction): in that branch R7's three calls give
`|p| <= hi - lo < |p|`, so the verifier knows `false` and the branch needs nothing more. After the
split some `p[a] == p[b]` with `a < b` is known; `var i, j :| …` picks them, and R6's assert names
the witness.

| Experiment | Verifier |
|---|---|
| off W3 `ValsIn(p);` | ✗ precondition `requires lo <= hi && forall y :: y in S ==> lo <= y < hi` |
| off W3 `ValsCard(p);` | ✗ assertion `assert exists a, b :: 0 <= a < b < \|p\| && p[a] == p[b];` |
| off W3 `CardRange(Vals(p), lo, hi);` | ✗ assertion `assert exists a, b :: 0 <= a < b < \|p\| && p[a] == p[b];` |
| off W3 `assert Loop(E, p[i..j + 1]);` | ✗ postcondition `ensures exists c :: Loop(E, c)` |

The `assert exists a, b :: …` line only makes the failure visible: without it, the second and third
experiments report "cannot establish the existence of LHS values that satisfy the such-that
predicate" at `var i, j :| …`, which is what RepeatGivesCycle shows without its DistinctBelow
call. RepeatGivesCycle is W3 with `Distinct(p)` for the split, `DistinctBelow` for the three calls
and `CycleIn` for `Loop`.

## Traps

- **`HasPred` must stay a named predicate** (R4). The milestone statements use it in a `forall`
  (FindSource's `!found` case, BackwardWalk's `requires`). Written out as its `exists`, both
  TopoSort and BackwardWalk end with "Verification out of resource". The proof is not wrong; the
  verifier loops.
- **`set y | 0 <= y < n` does not work for `S`** (R1): "Could not find a trigger for this
  quantifier" (a warning, an error under `./check`), and even then `|S| == n` is not known, so
  `|S| == n - k` fails "on entry". Build `S` with a loop that keeps `|S| == x`.
- **Without `|S| == n - k`, the failure branch cannot pick a vertex**: "cannot establish the
  existence of LHS values that satisfy the such-that predicate" at `ghost var x :| x in S;`. `k < n`
  alone says nothing about `S`.
- **The new last vertex needs "no edge from `S` into `order`".** FindSource only says no vertex of
  `S` has an edge into `v`. That `v` has no edge back into the vertices already placed is a separate
  invariant; without it the forward-edges invariant is "not maintained".
- **`Distinct(order)` needs "placed vertices are out of `S`".** The new `v` is in `S`, so it differs
  from every placed vertex only if those are known to be out of `S`. Keeping only `order[i] < n`
  gives "not maintained" on `Distinct(order)`.
- **The certificate is ghost.** `x`, the walk and the cycle live in `ghost var`s and lemmas; the
  method returns only `ok` and `order`. Keep the walk as `ghost var p := BackwardWalk(…);` (a plain
  `var` is inferred ghost and also works, R5); returning it or reading it in compiled code is
  rejected ("ghost variables such as p are allowed only in specification contexts"). A lemma call cannot appear in an expression:
  `p := BackwardWalk(M, S, u, k - 1) + [x];` is rejected before verification ("lemma call is not
  allowed to be used in an expression context"). Write the call as its own statement, then
  `p := p + [x];`.
- **`exists c :: CycleIn(M, c)` needs its witness written down** (R6): `assert CycleIn(M, p[i..j + 1]);`.
  Without it, "a postcondition could not be proved".
- **Recursion must shrink `k`.** BackwardWalk's call on `k` instead of `k - 1`: "decreases clause
  might not decrease".
- **The spec cannot force Kahn's algorithm.** Any method that returns a correct order or proves a
  cycle exists meets it, for example a depth-first search with a proof of its own. The spec also says
  nothing about running time: scanning for a source costs O(n²) per round here.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set `{0, …, n - 1}` with its size | `S := {}; for x := 0 to n invariant forall y :: y in S ==> y < x invariant \|S\| == x { S := S + {x}; }` | R1 |
| remove a member, size drops by one | `S := S - {v};` (needs `v in S`) | R2 |
| pick a member of a nonempty set | `ghost var x :\| x in S;` (needs `\|S\| > 0` or some member known) | R2, W1 |
| a member is left while `k < n` | `invariant \|S\| == n - k` | W1 |
| search with a flag | `invariant found ==> P` and `invariant !found ==> forall w :: w < u ==> !Q(w)` | R3 |
| answer from inside a loop | `return true, x;` (checked against the `ensures` there) | W2 |
| "has a predecessor in `S`" inside a `forall` | a named `ghost predicate` around the `exists` | R4 |
| take the witness out of a named `exists` | `var u :\| …;` with every conjunct you will use after it | R4 |
| a lemma that returns a value | `lemma {:induction false} L(..) returns (p: seq<nat>) … decreases k` | R5 |
| build a walk by recursion | `p := L(.., k - 1); p := p + [x];` | R5 |
| keep a lemma's result inside a method | `ghost var p := L(..);` (plain `var` is inferred ghost; compiled code may not read `p`) | R5 |
| prove `exists c :: P(c)` | `assert P(t);` for a concrete `t` | R6 |
| a segment between two equal entries | `p[i..j + 1]` keeps `forall`-defined walk facts | R6 |
| no repeats + all below `n` ⇒ length `<= n` | Elems + member lemma + size lemma + range lemma | R7, W3 |
| a repeat from too many entries | `if Distinct(p) { /* counting lemmas */ }` then `var i, j :\| …` | W3 |
| no edge from `S` back into `order` | `invariant forall y, i :: y in S && 0 <= i < k ==> …` (no edge `y -> order[i]`; SKELETON step 3) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
