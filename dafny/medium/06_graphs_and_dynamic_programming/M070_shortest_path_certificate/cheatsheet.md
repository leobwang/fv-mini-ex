# M070 · Shortest-path certificate: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences and slices `s[..k]`; walk
induction on the prefix with `{:induction false}` (E093); lemmas with an out-parameter and
`var r := L(x);` (E048); `x :| P(x)` (E026); the topic's graph model (M068). **New here:** a
bound that counts the edges of a walk, a lemma that BUILDS a sequence by calling itself (an
out-parameter plus a `decreases` measure that is not a parameter), `:|` on an `exists` that sits
under a `forall` precondition, behind a named predicate, and appending a vertex to a walk.

**The certificate model.** The graph is the topic's adjacency list `g` (vertices `0 .. |g| - 1`,
`g[u]` lists the targets of `u`'s edges, `ValidGraph(g)`), and a walk `p` is a nonempty sequence of
vertices with `p[i + 1] in g[p[i]]` (`IsWalk`), so it has `|p| - 1` edges. A BFS from the source `s`
outputs `dist: seq<int>`, one entry per vertex: `dist[v] >= 0` claims "the fewest edges on a walk
from `s` to `v` is `dist[v]`", and `dist[v] < 0` claims "no walk reaches `v`". Instead of
re-running the BFS, a checker tests two **local** conditions, one edge at a time:

- `Triangle(g, dist)`: along every edge `u -> v` with `dist[u] >= 0`, `0 <= dist[v] <= dist[u] + 1`.
- `Tight(g, dist, s)`: every `v != s` with `dist[v] >= 0` has a **parent** (`HasParent`): an edge
  `u -> v` with `0 <= dist[u] == dist[v] - 1`.

The two lemmas say the local checks are enough. `LowerBound` (from `Triangle`): every walk from `s`
ends at a labelled vertex, and its label is at most the walk's edge count; so a negative label really means
unreachable, and no walk beats the label. `Witness` (from `Tight`): every labelled vertex has a walk
from `s` with exactly `dist[v]` edges; so the label is attained. Together: `dist[v]` is the shortest
distance. The H040 BFS proof ends with `LowerBound`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M070` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and inside `WalkFromTo`/`IsWalk` the conjunct that failed) | on that path, what the verifier knows does not give the `ensures`; in an induction, usually a missing recursive call; in `Witness`, a walk that is not built yet or built in the wrong order | the recursive call (R1, R2), or append at the END (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the verifier does not know the lemma's `requires` for those arguments | guard the call (`if \|p\| > 1`); pick `u` with its bound `0 <= u < \|g\|` |
| decreases clause might not decrease | a recursive call whose argument does not lower the written `decreases` | call on the prefix (`LowerBound`), on the parent `u` (`Witness`) |
| cannot prove termination; try supplying a decreases clause | the default measure (the parameters) does not go down at a recursive call | write the measure that does (R2) |
| decreases expression must be bounded below by 0 | the measure is an `int` not known to be `>= 0` where the call is made | a `requires` or a guard that bounds it (in `Witness`: `dist[v] >= 0`) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` that a `:\|` needs is not known there | the case split that makes the `forall`'s guard true (`v != s`), R3 |
| index out of range | an index not known to be in bounds, e.g. `g[u]` with an unbounded `u` | keep `0 <= u < \|g\|` in the `:\|` condition |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | the verifier gave up; here it signals a chain of instantiations (Traps) | keep the spec's named `HasParent` |

---

## Part 1 · `LowerBound`

Statement: under `ValidGraph(g)`, `|dist| == |g|`, `s < |g|`, `dist[s] == 0` and `Triangle(g, dist)`,
every walk `p` with `p[0] == s` satisfies `0 <= dist[p[|p| - 1]] <= |p| - 1`. The lemma carries
`{:induction false}` and `decreases |p|`: the recursive call is yours.

### Walk induction with a bound that counts edges

**R1 · `if |p| > 1 { L(p[..|p| - 1]); }`** with a bound in `|p|` changes the **context**: the call
adds the lemma's `ensures` at the prefix. The prefix is one vertex shorter, so the bound it gives
has `|p| - 2` where the goal has `|p| - 1`; the last pair adds at most 1, and the verifier does
that arithmetic by itself. The guard, the base case and the `decreases |p|` are E093's. The
prefix of a walk is again a walk, from the same start, with no step. Placeholders: `Slow(p)` =
each element is at most one more than the one before; the lemma `|p| >= 1 && Slow(p) ==>
p[|p| - 1] <= p[0] + |p| - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert p[\|p\| - 2] <= p[0] + \|p\| - 2;` | ✗ unknown |
| off R1 `R1_slow(p[..\|p\| - 1]);` | ✗ postcondition `ensures p[\|p\| - 1] <= p[0] + \|p\| - 1` |
| probe `assert p[\|p\| - 2] <= p[0] + \|p\| - 2 && p[\|p\| - 1] <= p[\|p\| - 2] + 1;` | ✓ known |

The first probe sits before the call: the bound at the vertex before the last is the induction
hypothesis, unknown until the call. The second, after it, is that hypothesis plus the last pair.
In the exercise the "plus one" comes from `Triangle` on the last edge, which also gives
`0 <= dist[…]` there because the vertex before the last is labelled (W1).

## Part 2 · `Witness`

Statement: under the same table facts and `Tight(g, dist, s)`, for every `v < |g|` with
`dist[v] >= 0`, return a walk `p` with `WalkFromTo(g, p, s, v)` and `|p| - 1 == dist[v]`. The lemma
has an out-parameter `p` that you build, carries `{:induction false}`, and its measure is frozen:
`decreases dist[v]`.

### A lemma that builds its result by recursion

**R2 · `var q := L(smaller);` in a lemma with an out-parameter and a `decreases e`** changes the
**context**: `L`'s `ensures` about the smaller argument and about `q` become known (the induction
hypothesis, about a value the lemma built), and adds the **goal** that the call lowers the
measure `e`. Without a written `decreases` the measure is the parameters; when the argument goes
the other way it fails. The measure may be any expression (the exercise's `dist[v]`); a recursive
call must make it smaller, and an `int` measure must be `>= 0` where the call is made.
Placeholders: the lemma `R2_up(k)` with `k <= 100` returns `p` running from `k` up to `100`, with
`|p| == 101 - k`, and calls itself at `k + 1`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases 100 - k` | ✗ termination `var q := R2_up(k + 1);` · ✗ termination `var q := R2_up(k + 1);` |
| probe `var r := R2_up(k);` | ✗ termination `var r := R2_up(k);` |
| probe `assert \|q\| == 100 - k && q[\|q\| - 1] == 100;` | ✓ known |

Without the step, the default measure is `k`, which goes up: "cannot prove termination", and "must
be bounded below by 0" because an `int` `k` has no lower bound. The probe calls the lemma on `k`
itself: "decreases clause might not decrease". In the exercise, the parent `u` has
`dist[u] == dist[v] - 1`, so the frozen `decreases dist[v]` goes down by one, and the `requires`
`dist[v] >= 0` bounds it.

### Picking the parent

**R3 · `x :| P(x);` on an `exists` under a `forall`** changes the **goal**, then the **context**:
first `exists x :: P(x)` must be known, then `P(x)` is known and nothing else. Here the `exists` is
the body of a named predicate (`HasBelow`, the exercise's `HasParent`) inside a `forall` in the
`requires` (`Grounded`, the exercise's `Tight`). The verifier instantiates the `forall` at the
value at hand (it has the term `k in D`; in the exercise `dist[v]`) and unfolds the named
predicate, but the `forall`'s guard must hold there: `k > 0` (in the exercise `v != s`, which the
case split supplies). Placeholders: an edge set `E: set<(int, int)>`, a set `D: set<int>`,
`HasBelow(E, D, k)` = some `j in D` with `0 <= j < k` has an edge `(j, k)`, and
`Grounded(E, D)` = every positive `k in D` has `HasBelow(E, D, k)`; `k in D` with `k > 0`, and a
second value `m in D` whose sign is unknown.

| Experiment | Verifier |
|---|---|
| probe `assert HasBelow(E, D, k);` | ✓ known |
| probe `assert exists i :: 0 <= i < k && i in D && (i, k) in E;` | ✓ known |
| probe `var i :\| 0 <= i < m && i in D && (i, m) in E;` | ✗ unknown |
| probe `assert m > 0 ==> HasBelow(E, D, m);` | ✓ known |
| off R3 `j :\| 0 <= j < k && j in D && (j, k) in E;` | ✗ postcondition `ensures 0 <= j < k && j in D && (j, k) in E` · ✗ postcondition `ensures 0 <= j < k && j in D && (j, k) in E` |
| probe `assert j == k - 1;` | ✗ unknown |

The first two probes: at `k` the `exists` is known, behind the name and unfolded. The third is the
same pick at `m`, where the guard `m > 0` is not known: "cannot establish the existence of LHS
values that satisfy the such-that predicate". The fourth shows the `forall` does apply to `m`, once
its guard is assumed. Without the `:|`, `j` keeps its start value 0, and the two conjuncts
`j in D` and `(j, k) in E` fail. The last probe is the point of `:|`: `j` is SOME value with the property,
nothing more. In the exercise that is enough: `dist[u] == dist[v] - 1` is in the condition you
write.

### Extending a walk

**R4 · `q + [k]`** changes the **context** with no step: the verifier knows its length, the elements
of `q` in their places and `k` last. So a property defined by a `forall` over neighbours (`Linked`
here, `IsWalk` in the exercise) holds for `q + [k]` by itself once the new last pair is an edge, and
the first element stays `q[0]`. Putting `k` in front makes the new first pair `(k, q[0])`, which is
not known to be an edge. Placeholders: `Linked(E, q)` = each neighbouring pair of `q` is in `E`,
with `(q[|q| - 1], k) in E`.

| Experiment | Verifier |
|---|---|
| probe `assert Linked(E, q + [k]);` | ✓ known |
| probe `assert (q + [k])[0] == q[0];` | ✓ known |
| probe `assert Linked(E, [k] + q);` | ✗ unknown |

### Worked combinations

**W1 · R1 with an edge set:** a sequence that follows `E`, where every edge goes up by 0 or 1
(`Climb(E)`), ends between its first element and its first element plus its number of steps. The
induction is R1's; the last pair is one use of `Climb`, which the verifier makes by itself, as
`Triangle` on the last edge in `LowerBound`. Placeholders: `Climb(E)` = every `(a, b) in E` has
`a <= b <= a + 1`, `Linked` as in R4.

| Experiment | Verifier |
|---|---|
| off W1 `W1_climb(E, p[..\|p\| - 1]);` | ✗ postcondition `ensures p[0] <= p[\|p\| - 1] <= p[0] + \|p\| - 1` · ✗ postcondition `ensures p[0] <= p[\|p\| - 1] <= p[0] + \|p\| - 1` |
| probe `assert (p[\|p\| - 2], p[\|p\| - 1]) in E;` | ✓ known |

Two errors without the call: one per comparison of the `ensures`, as in `LowerBound`'s empty body.

**W2 · R2 + R3 + R4:** build a sequence that follows `E` from `0` up to `k`, inside `D`. `k == 0`:
`[0]`. `k > 0`: pick an edge `(j, k)` from below (R3), build the sequence up to `j` by the recursive
call (R2: `j < k` lowers the measure `k`), and append `k` (R4). The first line gives `p` a start
value, so the append can be toggled alone. Placeholders: `E`, `D`, `Grounded` as in R3.

| Experiment | Verifier |
|---|---|
| probe `assert q[\|q\| - 1] == j && (j, k) in E;` | ✓ known |
| off W2 `p := q + [k];` | ✗ postcondition `ensures \|p\| >= 1 && p[0] == 0 && p[\|p\| - 1] == k && Linked(E, p)` |

`Witness` is W2 on the graph: the parent `u` for `j`, `dist[v]` for the measure, `[s]` for `[0]`,
and the split on `v == s` for the test `k > 0`.

## Traps

- **`{:induction false}` on both lemmas.** It is the topic's rule for frozen lemmas, not what makes
  this exercise hard: with the attribute removed and both bodies empty, Dafny still reports 7
  errors (2 on `LowerBound`, 5 on `Witness`), because automatic induction does not find these
  proofs. Either way the induction hypothesis exists only where you call the lemma yourself, on
  the prefix in `LowerBound` and on the parent in `Witness`.
- **Split on `v == s` before the `:|`.** `Tight` promises a parent only for `v != s`. Without the
  split, the `:|` gives "cannot establish the existence of LHS values that satisfy the such-that
  predicate" (R3). The source itself needs no parent: its walk is `[s]`.
- **Keep the bound in the `:|` condition.** `var u :| v in g[u] && …` without `0 <= u < |g|` gives
  three "index out of range" errors on the `:|` line (`g[u]`, `dist[u]`), and the call on `u` fails
  its `requires` `v < |g|` and the `nat` subset type.
- **Recurse on the parent, not on `v`.** `Witness(g, dist, s, v)` gives "decreases clause might
  not decrease": the frozen measure is `dist[v]`, and only the parent lowers it.
- **Append at the end.** `[v] + q` gives two postcondition errors, on `IsWalk`'s edge clause and on
  `p[0] == s`: the walk would start at `v` and use the edge `v -> s` (R4).
- **Why `HasParent` is a named predicate.** With its `exists` written inline in `Tight`, the
  solution still verifies, but every failing attempt (an empty body, a wrong call) ends in
  "Verification out of resource" instead of an error you can read: the parent `u` it produces
  has its own label `dist[u]`, which instantiates `Tight` again at `u`, and so on. Behind the
  named predicate the verifier unfolds one level only. The spec keeps it named; that is not
  yours to change.
- **The `0 <= dist[u]` in `HasParent` is needed.** Without it, a vertex `v != s` labelled `0` could
  have a "parent" labelled `-1`, and the call `Witness(…, u)` fails its `requires dist[v] >= 0`
  ("a precondition for this call could not be proved"). In your `:|` the `0 <=` may be dropped:
  the verifier gets it from `HasParent`, whose `dist[u]` is `dist[v] - 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a walk, dropping its last vertex | `if \|p\| > 1 { L(…, p[..\|p\| - 1]); }` | R1 |
| a bound in the edge count `\|p\| - 1` | the call on the prefix gives it at `\|p\| - 2`; the last edge adds one | R1, W1 |
| one edge of `Triangle` | nothing: its `forall` fires on `v in g[u]` and `dist[u] >= 0` | W1 |
| a lemma that returns a value it builds | `lemma L(…) returns (p: seq<nat>)`; assign `p` on every path | R2 |
| the induction hypothesis about a built value | `var q := L(…, smaller);` | R2 |
| a measure that is not a parameter | `decreases e`: each call lowers `e`, and `e >= 0` at the call | R2 |
| name a value from an `exists` under a `forall` | case split so the guard holds, then `var u :\| P(u);` | R3 |
| what `:\|` tells about the value | only `P(u)`: put every fact you need into `P` | R3 |
| extend a walk by one edge | `p := q + [v];` (no step: `IsWalk` carries over) | R4 |
| a walk of length one | `[s]`: no edges, first = last | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
