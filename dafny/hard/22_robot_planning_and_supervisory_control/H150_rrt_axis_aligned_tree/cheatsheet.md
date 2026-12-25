# H150 · RRT whose every edge is collision-free: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, datatypes, sequences and slices,
`for` and `while` loops with invariants, ghost functions and predicates; and M263's first-bad
scan (`return i` inside a loop, "every element before `i`" invariants in index form). **New
here:** an argmin scan proved equal to a recursive ghost argmin, the two extensionality steps
that a ghost fold over a prefix needs (one in the body, one after the loop), a given lemma that
turns a compiled test into a ghost `exists`, how Dafny infers a local's type (and loses
`0 <= cur`), a backward walk that builds its result by prepending, a ghost out-parameter that
records which nodes the walk visited, and a driver loop whose invariant is a ghost fold over the
inputs read so far.

**The domain in one paragraph.** A rapidly-exploring random tree (RRT) is a sampling planner:
it keeps a tree of collision-free robot positions rooted at the start, and for every random
sample it finds the nearest tree node, steers from it toward the sample by at most one step, and
adds the new position if the straight move to it hits no obstacle. Once a node reaches the goal
region, the planner reads the path off the tree by following parent pointers back to the root.
Its guarantees are about what it outputs: every returned path is collision-free, its points and
its edges. Here the plane
is the integer lattice, obstacles and the goal are closed boxes `[x0, x1] × [y0, y1]`, distance
is Manhattan, and `Steer` moves along one axis at a time, so every edge is axis-aligned and the
segment-vs-box test is exact without trigonometry. `EdgeFree` states that axis alignment
itself, as its first conjunct: `Hits` only looks at lattice points of an axis-aligned segment,
so a diagonal edge would hit no box at all and, without that conjunct, would count as free. The
randomness is the input sequence
`samples`, and nearest-neighbour ties go to the earlier node, so `Grow` (the fold of `ExtendT`
over the samples) is the one tree the planner builds; `None` is then a claim about that tree,
not "I gave up". No definition here is shared word for word with the topic's grid problems
(E140, M263, …): this planner lives in the plane, not on `Cell`s. Not modelled: robot size (the
robot is a point), probabilistic completeness, and path quality (no RRT\*).

A one-point path has no edge, so checking edges alone would accept a start inside an obstacle.
`PtFree(z, obs)` says that the point `z` lies in no obstacle. `Plan` requires it of `start`,
`TreeOk` states it for node 0, and every point of a returned path has it. For the other nodes it
comes from their edge: `EdgeFree(p, q, obs)` includes both end points, and its `ensures` says so.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H150` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant for the next pass | the extensionality step that unfolds a prefix fold (R1), or the test that returns early on a bad element |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that `return` does not imply that `ensures`; in a method with no `return` statement (`Extend`, `Extract`, `NearestIdx`) the error points at the opening `{` of the body, and means the end of the body | a missing invariant, the step after the loop (R2), or a lemma call (R3) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | establish it first: e.g. return early when the start is already in the goal |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` at this call; when that `requires` is a named predicate, one error per conjunct it cannot prove, each with a second related location at that conjunct | an invariant that carries it (here `TreeOk(t, obs)` for `Extract`) |
| index out of range | an index is not known to be in `0 .. \|s\| - 1`; for a counter `cur`, often `0 <= cur` is what is missing (R4) | `var cur: nat := k`, or `invariant 0 <= cur` |
| out-parameter 't'', which is subject to definite-assignment rules, might be uninitialized at this return point | a path through the method never assigns the result | assign it on every path (the stub's empty body) |
| ghost variables such as n are allowed only in specification contexts. n was inferred to be ghost based on its declaration or initialization. | `var n := Nearest(t.nodes, x);` makes `n` ghost (its initializer is a ghost function), and so is every local computed from it (`q`); the error appears at each compiled use | compute it with a loop (W1); keep the ghost function for `ensures` and invariants |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |

---

## Part 1 · `Extend` (milestones `NearestIdx`, `EdgeOk`)

Statement: `Extend(t, obs, x, step)` returns exactly `ExtendT(t, obs, x, step)`: steer from the
nearest node `n` toward the sample `x`, and append the new point `q` under parent `n` only if the
edge from `t.nodes[n]` to `q` is `EdgeFree`. Three things in `ExtendT` are ghost, so the code
cannot call them: `Nearest` (a recursive argmin over a prefix), `EdgeFree` (`AxisAligned` plus a
`forall` over the obstacles of `Hits`, an `exists` over all points), and `AttachT` itself. The two milestones are
their compiled versions; with them, `Extend` is four lines and needs no proof step. The edge from
`t.nodes[n]` to `Steer(t.nodes[n], x, step)` is axis-aligned, which `EdgeOk` requires, and the
verifier knows it by itself (`Steer` keeps one coordinate).

### Unfolding a fold over a prefix

**R1 · `assert s[..i + 1][..i] == s[..i];`** changes the **context**. A recursive ghost function
that peels off the last element (`Cheapest` in the guide, `Nearest` and `Grow` in the exercise)
unfolds on `s[..i + 1]` only once the verifier knows that `s[..i + 1]` without its last element
is `s[..i]`. It does not see that by itself; the assert makes it compare the two sequences
element by element (extensionality). Placeholders: `ps: seq<int>`, `1 <= i < |ps|`.

| Experiment | Verifier |
|---|---|
| off R1 `assert ps[..i + 1][..i] == ps[..i];` | ✗ postcondition `ensures Cheapest(ps[..i + 1])` |
| probe `assert ps[..i + 1][i] == ps[i];` | ✓ known |

The probe shows that the last element is known without the step: what is missing is the term
`ps[..i]` inside `Cheapest(ps[..i + 1])`'s unfolding.

**R2 · `assert s[..|s|] == s;`** changes the **context**. After a loop with the invariant
`j == Cheapest(ps[..i])`, the verifier knows `j == Cheapest(ps[..|ps|])`. The postcondition is
about `Cheapest(ps)`: a different term, until extensionality equates the two arguments.
Placeholders: `ps: seq<int>`, `j: nat`.

[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md) says `s[..|s|] == s` is "known by
itself". That holds for the equation as a **goal**: the R2 assert passes with no step. It does
not mean the verifier uses the equation to rewrite `Cheapest(ps[..|ps|])` into `Cheapest(ps)`.
It does that only after the assert has put the equation in the context, so keep the R2 step.

| Experiment | Verifier |
|---|---|
| off R2 `assert ps[..\|ps\|] == ps;` | ✗ postcondition `ensures j == Cheapest(ps)` |

### A given lemma for a ghost `exists`

**R3 · a call to a given lemma `L(a, b);`** changes the **context**: its `ensures` at `(a, b)`
becomes known. `Clash(a, b)` (some tick lies in both windows) is an `exists`, and the verifier
never invents its witness. `OverlapIff` has proved once, with the witness, that the compiled test
`Overlap(a, b)` says the same; calling it at the pair in hand makes the two interchangeable there.
In the exercise, `SweptHitsIff(p, q, obs[i])` plays this role for `Hits`, and needs `AxisAligned(p, q)`.
Placeholders: `a b: Win` (time windows `[lo, hi]`).

| Experiment | Verifier |
|---|---|
| off R3 `OverlapIff(a, b);` | ✗ postcondition `ensures c <==> Clash(a, b)` |
| probe `assert Overlap(a, b) ==> Clash(a, b);` | ✗ unknown |

### Worked combinations

**W1 · R1 + R2:** the compiled `Cheapest`: one pass keeping `j`, the best index so far.
Invariant: `j` is `Cheapest` of the part already scanned. Body: the R1 step, then move `j` only
on a strictly smaller price (ties keep the earlier index, as the ghost function does). After the
loop: the R2 step.

| Experiment | Verifier |
|---|---|
| off W1 `invariant j == Cheapest(ps[..i])` | ✗ postcondition `ensures j == Cheapest(ps)` · ✗ index `if ps[i] < ps[j] { j := i; }` |
| off W1 `assert ps[..i + 1][..i] == ps[..i];` | ✗ invariant maintained `invariant j == Cheapest(ps[..i])` |
| probe `assert j == Cheapest(ps[..\|ps\|]);` | ✓ known |
| probe `assert j == Cheapest(ps);` | ✗ unknown |
| off W1 `assert ps[..\|ps\|] == ps;` | ✗ postcondition `ensures j == Cheapest(ps)` |

Without the invariant, `j` is forgotten, so even `ps[j]` is not known to be in range. `NearestIdx`
is W1 with `Dist(nodes[i], x) < Dist(nodes[j], x)` for the price test.

**W2 · R3 + M263's first-bad scan:** the first blackout window that clashes with `w`. Invariant:
no window before `i` clashes (index form). Body: the R3 call at `bs[i]`, then `return i` if
`Overlap` says they meet.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall j :: 0 <= j < i ==> !Clash(w, bs[j])` | ✗ postcondition `ensures forall j :: 0 <= j < k ==> !Clash(w, bs[j])` |
| off W2 `OverlapIff(w, bs[i]);` | ✗ postcondition `ensures k < \|bs\| ==> Clash(w, bs[k])` |

`EdgeOk` is the same scan with `ok <==> EdgeFree(p, q, obs)` as its result: `return false` at the
first hit, `return true` after the loop.

## Part 2 · `Extract`

Statement: for a safe tree (`TreeOk`) and a node `k`, return a path that starts at the root
`t.nodes[0]`, ends at `t.nodes[k]`, whose points are all `PtFree` and whose consecutive pairs are
all `EdgeFree`; and say which path it is: the parent walk of `k`. For that, `Extract` has a second,
ghost result `ids`, the indices of the path's nodes. `ParentWalk(t, ids, path)` says that `path[i]`
is the point of node `ids[i]` and that node `ids[i - 1]` is the parent of node `ids[i]`; `ids`
starts at 0 and ends at `k`. Each node has one parent, so this leaves only one possible path. This
is the shared problem's core: the parent walk from any node is a collision-free path. `TreeOk` says
`parent[cur] < cur` for `cur >= 1`, so walking to the parent ends at node 0, and the edge from
`t.nodes[parent[cur]]` to `t.nodes[cur]` is `EdgeFree`, in the direction the path runs.

### The walk's counter

**R4 · a local's type is inferred from all its uses**, and that changes the **context**.
`var c := v;` with `v: nat` makes `c` a `nat`, unless some use needs an `int`: the invariant
`c < |prev|` compares `c` with `|prev|`, an `int`, so Dafny infers `c: int`, and `0 <= c` is not
known inside the loop. Fix it with `invariant 0 <= c` (the step) or by declaring
`var c: nat := v;` (R4b). R4b also shows what Dafny knows about a `nat` counter by itself: it
guesses `c` as the loop's measure (from the guard `c != 0`), and a guessed measure never exceeds
its value on entry, so `c <= v < |prev|` needs no invariant at all. Placeholders:
`prev: seq<nat>` (a version history: `prev[u] < u` for `u > 0`), `v < |prev|`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant 0 <= c` | ✗ index `c := prev[c];` |
| probe `assert c <= v && c < \|prev\|;` | ✓ known |

### Prepending

**R5 · `line := [x] + line;`** changes the **context**: the new sequence has `x` at index 0 and
the old element `i` at index `i + 1`. A walk back along parent links builds the line from the
root forward by prepending, so the pair invariant (the pair `ensures`, as is) gains exactly one
new pair `(0, 1)` per pass, and the verifier shifts the old pairs by one index by itself. A
second invariant says where the line starts (at the current `c`) and ends (at `v`); after the
loop `c == 0`. Placeholders: `prev` and `v` as in R4, the line `line: seq<nat>`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant \|line\| >= 1 && line[0] == c && line[\|line\| - 1] == v` | ✗ postcondition `ensures \|line\| >= 1 && line[0] == 0 && line[\|line\| - 1] == v` · ✗ invariant maintained `invariant forall i :: 0 <= i < \|line\| - 1 ==> EditOf(prev, line[i], line[i + 1])` |
| off R5 `invariant forall i :: 0 <= i < \|line\| - 1 ==> EditOf(prev, line[i], line[i + 1])` | ✗ postcondition `ensures forall i :: 0 <= i < \|line\| - 1 ==> EditOf(prev, line[i], line[i + 1])` |
| probe `assert EditOf(prev, line[0], line[1]);` | ✓ known |

Without the first invariant the pair invariant fails too: the new pair `(0, 1)` is
`(prev[c], c)` only because `line[0] == c` is known before the prepend.

In `Extract`, `ids` is this line: prepend `t.parent[cur]` to it, and `t.nodes[t.parent[cur]]` to
`path` in the same pass.

### A ghost result

**R6 · `returns (m: int, ghost at: nat)`** changes the **goal**: the `ensures` may speak about
`at`, a second result that exists only for the verifier and is erased from the compiled code. It is
evidence: here `at` says at which index the lowest price `m` sits. The body assigns it next to the
compiled value it describes, and an invariant ties the two together. No compiled line may read it,
and a caller takes both results: `var m, _ := R6_lowest(ps);`. Placeholders: `ps: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R6 `invariant at < \|ps\| && m == ps[at]` | ✗ postcondition `ensures at < \|ps\| && m == ps[at]` |
| off R6 `at := i;` | ✗ invariant maintained `invariant at < \|ps\| && m == ps[at]` |
| probe `assert m in ps;` | ✓ known |

`Extract` is R5 + R6: `ids` is the ghost result, `ParentWalk` ties it to `path`. The one invariant
is the last `ensures` with `ids[0] == cur` for `ids[0] == 0`. The other three `ensures` need no
invariant of their own: after the loop, `ParentWalk` turns `path[i]` and `path[i + 1]` into a node
and its child, and `TreeOk` says that edge is `EdgeFree`, so its end points are `PtFree`; the root
is `PtFree` by `TreeOk`.

## Part 3 · `Plan`

Statement: `start` lies in no obstacle (`PtFree`). Grow the tree from `Tree([start], [0])`, one
sample at a time. As soon as a node lies in `goal`, return `Some(path)`: a path from `start` into
`goal` with every point `PtFree` and every consecutive pair `EdgeFree`. Return `None` only when no
node of `Grow(Tree([start], [0]), obs, samples, step)`, the tree after all samples, lies in `goal`
(`NoNodeIn`). `Grow` pins down which tree that is, so `None` cannot be a shortcut.

### Worked combination

**W3 · R1 + R2 with a ghost fold:** feed arrivals to an admission queue one at a time (`AdmitM`,
whose `ensures` is the ghost step `Admit`) and stop at the first admitted value above `cap`.
`NotFound` must mean: no value of `Fill(xs)`, the queue after all arrivals, is above `cap`.
Invariants: `q` is the fold over the arrivals so far, in index-free form `q == Fill(xs[..i])`;
no value in `q` is above `cap` (index form). Body: the R1 step for `xs`, the compiled step, then
a test of the last value of the new queue only. When `x` was refused the queue is unchanged and
its last value is an old one, already known to be fine, so no second test is needed. After the
loop: the R2 step.

| Experiment | Verifier |
|---|---|
| off W3 `invariant q == Fill(xs[..i])` | ✗ postcondition `ensures res.NotFound? ==> forall k :: 0 <= k < \|Fill(xs)\| ==> Fill(xs)[k] <= cap` |
| off W3 `invariant forall k :: 0 <= k < \|q\| ==> q[k] <= cap` | ✗ postcondition `ensures res.FoundAt? ==> res.pos < \|xs\| && xs[res.pos] > cap` · ✗ postcondition `ensures res.NotFound? ==> forall k :: 0 <= k < \|Fill(xs)\| ==> Fill(xs)[k] <= cap` |
| off W3 `assert xs[..i + 1][..i] == xs[..i];` | ✗ invariant maintained `invariant q == Fill(xs[..i])` |
| off W3 `assert xs[..\|xs\|] == xs;` | ✗ postcondition `ensures res.NotFound? ==> forall k :: 0 <= k < \|Fill(xs)\| ==> Fill(xs)[k] <= cap` |

`Plan` is W3 with the tree for the queue and `Extend` for `AdmitM`, plus two invariants for the
`Some` side: the root (`|t.nodes| >= 1 && t.nodes[0] == start`) and `TreeOk(t, obs)`, which
`Extract` requires. The verifier keeps `TreeOk` across `Extend` by itself: that fact is the given
`AttachSafe`, which holds for any parent choice (the shared problem's "arbitrary nearest
neighbour"), and its proof is empty. Before the loop, return `Some([start])` if `start` is
already in `goal`; otherwise `NoNodeIn` fails on entry.

## Traps

- **`Nearest`, `ExtendT`, `Grow`, `Hits` and `EdgeFree` are ghost.** `var n := Nearest(t.nodes, x);`
  in `Extend` is rejected before verification: Dafny makes `n` (and `q`, computed from it) ghost
  locals and reports "ghost variables such as n are allowed only in specification contexts" at
  every compiled use. Compute `n` with the `NearestIdx` loop and test edges with `EdgeOk`.
- **Ties go to the earlier node.** `Nearest` moves to a later node only on a strictly smaller
  `Dist`. A scan that moves on `<=` computes a different index, and its invariant
  `j == Nearest(nodes[..i], x)` is "not maintained".
- **`var cur := k` plus `invariant cur < |t.nodes|` loses `0 <= cur`.** The comparison with
  `|t.nodes|` (an `int`) makes Dafny infer `cur: int`, and `t.nodes[cur]` and `t.parent[cur]`
  give "index out of range", unless an earlier invariant gives `0 <= cur` back (`ids[0] == cur`
  does: `ids` holds nats). Declare `var cur: nat := k;`. Without any bound invariant,
  `var cur := k` stays a `nat` and Dafny bounds it by `k` itself (R4b), but that breaks as soon
  as you add the natural-looking invariant: declare the type.
- **`Extract` has two results.** In `Plan`, `var path := Extract(...)` gives "the method returns 2
  values but is assigned to 1 variable". Write `var path, _ := Extract(...);`.
- **`ids` must follow `path`.** Prepend to both before `cur` moves. If only `path` grows, the walk
  invariant is "not maintained", with a related location at `|ids| == |path|`.
- **Negating a nat.** `Steer` writes `-(step as int)`: `-step` with `step: nat` gives "result of
  operation might violate subset type constraint for 'nat'". The topic's other traps do not
  arise here, but are worth knowing: untyped bound variables over a `set<(T, nat)>` are `int`
  (annotate `t: nat`); an unbounded set comprehension over a datatype is rejected; an inline
  `exists` over arithmetic has no trigger (wrap its body in a named ghost predicate, as `Hits`
  wraps `OnSeg` and `InBox`).
- **Two extensionality steps per prefix fold.** One in the body (R1) so the fold unfolds one
  element, one after the loop (R2) so `F(s[..|s|])` becomes `F(s)`. `NearestIdx` and `Plan` each
  need both. "`s[..|s|] == s` is known by itself" (as `ANNOTATION_EFFECTS.md` puts it) is true
  only when that equation is the goal: without the R2 step, the postconditions of `NearestIdx`
  and `Plan` both fail.
- **No bound invariant for the argmin index.** `NearestIdx` reads `nodes[j]` with no
  `invariant j < i`: the invariant `j == Nearest(nodes[..i], x)` plus `Nearest`'s
  `ensures Nearest(nodes, x) < |nodes|` already gives `j < i`. Adding it does no harm.
- **Test only the last node in `Plan`.** When `Extend` keeps `t` unchanged (blocked edge), its
  last node is old and the `NoNodeIn` invariant already rules it out, so the one test
  `InBox(t2.nodes[|t2.nodes| - 1], goal)` covers both cases.
- **Invariants in index form, not slices.** Write `forall j :: 0 <= j < i ==> !Hits(p, q, obs[j])`,
  not a predicate on `obs[..i]`: the index form is the `ensures` (`EdgeFree` unfolds to
  `AxisAligned(p, q)`, which `EdgeOk`'s `requires` gives, and then to it) with `|obs|` replaced
  by `i`, so the verifier matches the two with no step.
- **An `exists` over an empty range is false, so its negation is vacuously true.** `Hits(p, q, b)`
  asks for a point `z` with `OnSeg(z, p, q)`, and `OnSeg` demands `AxisAligned(p, q)`. For a
  diagonal `p`, `q` no `z` qualifies, so `!Hits` holds for every box. If `EdgeFree` were only
  "no box is hit", the three-point path `[start, m, g]` with a far-off corner `m` would satisfy
  `Plan`'s `ensures` with no tree and no loop. That is why `EdgeFree` starts with
  `AxisAligned(p, q)`: with it, that shortcut fails with "a postcondition could not be proved on
  this return path" at `return Some([start, m, g]);`. When a spec says "nothing bad is hit",
  check what happens when the set of points looked at is empty.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element fold on `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];`, first in the loop body | R1 |
| turn `F(s[..\|s\|])` into `F(s)` after the loop | `assert s[..\|s\|] == s;` | R2 |
| compiled test for a ghost `exists` | call the given equivalence lemma at the element in hand: `SweptHitsIff(p, q, obs[i]);` | R3 |
| a counter that stays a valid index | `var cur: nat := k;` (Dafny bounds it by `k` itself) | R4 |
| build a path back to the root | `path := [t.nodes[t.parent[cur]]] + path; cur := t.parent[cur];` | R5 |
| say which nodes a path visits | `returns (path: seq<Pt>, ghost ids: seq<nat>)`; `ids := [t.parent[cur]] + ids;` beside the prepend to `path` | R6 |
| pair invariant for a prepended path | `invariant forall i :: 0 <= i < \|path\| - 1 ==> P(path[i], path[i + 1])` | R5 |
| compiled argmin = recursive ghost argmin | `invariant j == F(s[..i])`, R1 step, move on strict `<`, R2 step | W1 |
| first failing element of a ghost test | invariant "none before `i`" + lemma call + `return` | W2 |
| driver over an input stream | `invariant t == Fold(t0, xs[..i])`, R1 step, compiled step method, R2 step | W3 |
| "no element so far is bad" with early exit | `invariant forall k :: 0 <= k < \|q\| ==> Good(q[k])`; test only the newest element | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
