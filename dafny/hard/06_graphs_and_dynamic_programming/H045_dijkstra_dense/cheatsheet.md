# H045 · Dijkstra on a dense graph: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences and slices, sets, ghost variables and ghost predicates; initializer lambdas
`new T[n](i requires … => e)`; `forall` statements (E024); `break` (E060); `while true` with a
`decreases` (H013); a `decreases` on a set's size (H005); nested loops that restate the outer
invariants (M068); the set-size lemma `CardBelow` (M072); the front-recursive `Weight` and
`WeightSnoc`, its append lemma (E094).
**New here:** a minimum scan with a sentinel; the measure `n - |S|` on a ghost set, kept `>= 0` by
a size lemma instead of an invariant, and what is known after the `break`; a ghost witness path
per vertex; an explicit `{:trigger}` that stops a fact from firing at every array read, and the
one line that fires it where it is needed; a lemma with an out-parameter that recurses on
`q[1..]`; slice-of-slice extensionality for a front-recursive sum; the greedy argument (the step
where a path leaves the settled set).

**The model.** `W` is a complete digraph with weights: the vertices are `0 .. n - 1` with
`n = |W|`, and `W[u][v]` (a `nat`) is the weight of the edge `u -> v`; `Square(W)` says `W` is an
`n`-by-`n` matrix. Every edge exists, so a **path** is any nonempty sequence `p` of vertices
(all `< n`), and `Path(W, p, s, t)` says it starts at `s` and ends at `t`. `Weight(W, p)` sums its
`|p| - 1` edge weights from the front: `W[p[0]][p[1]] + Weight(W, p[1..])`. There are no
missing edges, no negative weights and no infinity. The **distance** from `s` to `v` is the least
weight of a path from `s` to `v`. Dijkstra finds it for every `v`: it keeps a set of **settled**
vertices whose `d` is final, and each round settles the unsettled vertex with the least `d`, then
**relaxes** the edges out of it (`d[v]` becomes `d[m] + W[m][v]` when that is smaller). The dense
version finds that vertex by scanning all `n` entries, so it takes `O(n²)` steps. The statement
shared with the other tracks (the header's `[R27]` tag) allows missing edges and gives unreachable
vertices the distance `∞`; with every edge present every vertex is reachable, so here `d` has no
`∞` and both halves of the spec hold for every `v`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H045` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; an `ensures A && B` gives one error per conjunct | an invariant that supplies the missing fact, a lemma call, or the line that fires a triggered fact (R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant (R1's second), or the lemma call the step needs (`WeightSnoc`) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | in the relax loop: the guard `(u != m \|\| x < v)`; the `SettledBound` call before the loop |
| index out of range | `a[m]` (or `d[m]`) with `m` not known to be below the length | the invariant `m <= n` of the scan (R1) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (here `m < \|W\|`) | the same invariant `m <= n` |
| cannot prove termination; try supplying a decreases clause for the loop | `while true` has no guard to guess a measure from | `decreases n - \|S\|` (R2) |
| decreases expression must be bounded below by 0 at end of loop iteration | `n - \|S\|` is not known to be `>= 0` when the pass starts | the size lemma on `S + {m}` (R2) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary `x` (or `p`) | the line that mentions the trigger term (R3), or the lemma call (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource (Dijkstra) | the verifier gave up within the resource limit on that invariant | the `{:trigger P[x]}` on the witness invariant (R3); never delete `{:isolate_assertions}` |

The out-of-resource message appears in no experiment: it is a SKELETON checkpoint (the trigger)
and a trap.

---

## Part 1 · `Dijkstra`

Statement: given a square weight matrix `W` and a source `s < |W|`, return a fresh array `d` with
one entry per vertex and `d[s] == 0`. For every `v`, two named predicates say that `d[v]` is the
distance: `SomePath(W, s, v, d[v])`, some path from `s` to `v` weighs exactly `d[v]` (an `exists`,
a **witness**), and `NoShorter(W, s, v, d[v])`, every path from `s` to `v` weighs at least `d[v]`
(a `forall`, a **bound**). The method carries `{:isolate_assertions}` (part of the spec): each
assertion, invariant and postcondition is proved in a separate verifier run. The spec does not
say how `d` is computed.

The milestones: `SettledBound`, the greedy step (the unsettled minimum is final); its helpers
`FirstExit` (where a path leaves a set) and `WeightSplit` (cut a path's weight at a position);
`CardBelow` (M072's size lemma, reused); `WeightSnoc` (E094's lemma, reused).

### Finding the next vertex

**R1 · a minimum scan with a sentinel** changes the **goal list**: three invariants describe the
index `m` found so far. `m` starts at `|a|`, which is not a position: it means "none yet". The
first invariant keeps `m` a position or the sentinel; the second says that while `m` is the
sentinel, every position scanned was used; the third, that a real `m` is unused and no larger than
any unused value scanned. After the loop the two cases are the two answers: "all used" (the
exercise breaks) or "the least unused". Placeholders: `a: seq<int>`, the flags
`used: seq<bool>`, the loop index `v`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant m <= \|a\|` | ✗ postcondition `ensures m <= \|a\|` · ✗ index `a[v] < a[m]` |
| off R1 `invariant m == \|a\| ==> forall x :: 0 <= x < v ==> used[x]` | ✗ postcondition `ensures m == \|a\| ==> forall x :: 0 <= x < \|a\| ==> used[x]` · ✗ invariant maintained `invariant m < \|a\| ==> !used[m]` |
| off R1 `invariant m < \|a\| ==> !used[m] && forall x :: 0 <= x < v && !used[x] ==> a[m] <= a[x]` | ✗ postcondition `ensures m < \|a\| ==> !used[m]` · ✗ postcondition `ensures m < \|a\| ==> !used[m]` |

The second row is the subtle one. When the first unused position `v` is found, `m` jumps from the
sentinel to `v`, and the third invariant then claims `a[v]` is below every unused value scanned so
far. That holds only because there is none: the second invariant says so. Without `m <= |a|`, `a[m]`
in the guard is out of range, since `m != |a|` no longer gives `m < |a|`; in the exercise the
same miss also fails `SettledBound`'s precondition `m < |W|`.

### The main loop and its measure

**R2 · `while true` with `decreases n - |S|`** changes the **goal list**. The loop's only exit is
a `break`, so Dafny has no guard to guess a measure from: write one. Each pass adds a new member
`m` to the ghost set `S`, so `n - |S|` goes down. It must also be `>= 0` when the pass starts:
the size lemma, called on `S + {m}` (all members below `n`, and `|S + {m}| == |S| + 1` since
`m !in S`), gives `|S| + 1 <= n`. That is enough: no invariant `|S| <= n` is needed. After the
loop, what held at the `break` is known; the invariants are not checked there. Placeholders:
`n: nat`, the flags `used`, `Size(S, lo, hi)` (members in `lo .. hi - 1` give
`|S| <= hi - lo`).

| Experiment | Verifier |
|---|---|
| off R2 `decreases n - \|S\|` | ✗ termination `while true` |
| probe `assert \|S\| < n;` | ✗ unknown |
| off R2 `Size(S + {m}, 0, n);` | ✗ termination `decreases n - \|S\|` |
| probe `assert forall x :: 0 <= x < n ==> used[x];` | ✓ known |

The two termination errors differ: without the `decreases` it is "cannot prove termination; try
supplying a decreases clause for the loop" on the `while`; without the lemma it is "decreases
expression must be bounded below by 0 at end of loop iteration" on the `decreases` line. The
first probe sits before the lemma call. The last probe, after the loop, holds because the inner
search ended with `m == n`, and the `break` carries that out. In the exercise the inner search is
R1's scan, and `CardBelow(S + {m}, |W|)` is `Size(S + {m}, 0, n)`.

### Witnesses, and a trigger that keeps them cheap

**R3 · `{:trigger R[x]}`** changes the **context**: the fact is used only at an `x` for which a
term `R[x]` is in the proof. Without it, Dafny picks the triggers `{a[x]}` and `{R[x]}`, so every
read of `a` fires the fact. With the trigger `R[x]`, a goal that mentions `a[x]` but not `R[x]`
does not fire it. `Walked(a[x])` is such a goal: its route is hidden inside an `exists`. So that
goal needs one line that mentions `R[x]`, here an `assert` in the body of a `forall` statement.
Placeholders: `a: array<nat>`, routes `R: seq<seq<int>>` with `Travel(R[x]) == a[x]`, where
`Travel(q)` is the distance walked through the positions `q[0], q[1], …` of a number line, summed
from the front; `Walked(w)` says some route walks exactly `w`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: 0 <= x < a.Length ==> Walked(a[x]);` | ✓ known |
| probe `assert forall y :: 0 <= y < a.Length ==> Walked(a[y]);` | ✗ unknown |
| off R3 `assert \|R[x]\| >= 1 && Travel(R[x]) == a[x];` | ✗ forall postcondition `ensures Walked(a[x])` |

The first probe is in `R3_auto`, with Dafny's own triggers: `a[x]` fires the fact and the witness
`R[x]` comes with it. The second is in `R3_trigger`, before the `forall` statement. So why give
up the automatic version? In the exercise the witness fact is
`Weight(W, P[x]) == d[x]`, and `d` is read everywhere: in the scan, in the relax loop, in the
other invariants. Each read fires the fact, which unfolds `Weight` and `Path`, which add more
terms. Measured on the solution: without `{:trigger P[x]}`, the relax loop's witness invariant
runs out of resource, and with the bounds written `x < n` for a local `n := |W|` the scan's
minimum invariant does too (SKELETON checkpoints). With it, the postcondition `SomePath(W, s, v, d[v])` needs the
closing `forall` statement that mentions `P[v]` (SKELETON step 7), exactly like R3's.

### Where a path leaves a set

**R4 · a lemma with an out-parameter that calls itself on `q[1..]`** changes the **context**: the
call's `ensures` holds of the index it returns, but that index counts positions of `q[1..]`.
Position `j` of `q[1..]` is position `j + 1` of `q`, so add one before returning. The lemma's
`requires` guarantees `|q| >= 2` by itself (a one-element `q` cannot start `>= 0` and end `< 0`),
so `q[1]` is in range. Placeholders: `q: seq<int>`, a sign crossing (`q[k] >= 0`,
`q[k + 1] < 0`).

| Experiment | Verifier |
|---|---|
| probe `assert q[1..][k] == q[k + 1];` | ✓ known |
| off R4 `k := k + 1;` | ✗ postcondition `ensures k + 1 < \|q\| && q[k] >= 0 && q[k + 1] < 0` · ✗ postcondition `ensures k + 1 < \|q\| && q[k] >= 0 && q[k + 1] < 0` |

In the exercise `FirstExit(S, p)` is this lemma with "in `S`" for `>= 0`: a path from `s` (settled)
to `m` (unsettled) has a step `p[k] -> p[k + 1]` from inside `S` to outside. The recursion finds
the first such step, but the `ensures` promises only some step, and that is all `SettledBound`
uses.

### Cutting a front-recursive sum

**R5 · `assert q[..k + 1][1..] == q[1..][..k];`** changes the **context**. `Travel` (like `Weight`)
peels the first step, so `Travel(q[..k + 1])` unfolds by itself to the first step plus
`Travel(q[..k + 1][1..])`: a slice of a slice. To use a fact about `q[1..]`, such as an induction
hypothesis, that slice has to be written as `q[1..][..k]`; the assert compares the two element by
element. The suffix needs no step: `q[1..][k - 1..]` is `q[k..]` to the verifier by itself.
Placeholders: `q: seq<int>`, `1 <= k < |q|`, `Dist(a, b)` (how far apart `a` and `b` are).

| Experiment | Verifier |
|---|---|
| probe `assert Travel(q[..k + 1]) == Dist(q[0], q[1]) + Travel(q[..k + 1][1..]);` | ✓ known |
| off R5 `assert q[..k + 1][1..] == q[1..][..k];` | ✗ postcondition `ensures Travel(q[..k + 1]) == Dist(q[0], q[1]) + Travel(q[1..][..k])` |

In the exercise `WeightSplit` cuts `Weight(W, p)` at `k` the same way (W2).

### The invariants no entry covers

**Settled.** Every `u in S` has `NoShorter(W, s, u, d[u])`, and a settled `d[u]` never changes
again (the relax loop writes only unsettled entries). **Relaxed.** Every settled `u` and unsettled
`x` have `d[x] <= d[u] + W[u][x]`: the edges out of settled vertices are already used. Together
they make the minimum final (`SettledBound`): a path from `s` to the unsettled minimum `m` leaves
`S` at some step `p[k] -> p[k + 1]` (`FirstExit`). Up to `p[k]` it weighs at least `d[p[k]]`
(settled; `WeightSplit` cuts the path there), the step adds `W[p[k]][p[k + 1]]`, and
`d[p[k]] + W[p[k]][p[k + 1]] >= d[p[k + 1]] >= d[m]` (relaxed, then `m` is the least unsettled).
Weights are `nat`, so the rest of the path adds nothing negative. In the relax loop "relaxed" holds
only part way for the new settled vertex `m`: for the `x` already scanned (`x < v`). The guard
`(u != m || x < v)` says that; without it the invariant fails on entry.

**Witnesses.** A ghost `P: seq<seq<nat>>` keeps, for every `v`, a path `P[v]` from `s` to `v` with
`Weight(W, P[v]) == d[v]`. Settling `s` first gives every vertex one at once: `[s]` for `s`,
`[s, v]` for the rest, with `d[v] == W[s][v]`. The entry check needs no extra line: Dafny unfolds
`Weight(W, [s, v])` to `W[s][v]` by itself. When `d[v]` drops to `d[m] + W[m][v]`, `P[v]`
becomes `P[m] + [v]`, and `WeightSnoc(W, P[m], v)` gives its weight.

### Worked combinations

**W1 · R1 + R2: take values in order.** Take the indices of `a` in order of value, the least
unused one each round: R1's scan inline, R2's loop around it. The order is sorted because of one
invariant, "every value taken so far is `<=` every value not yet taken": the least unused value is
then `>=` everything already in `order`. This is the exercise's main loop on numbers, with
"taken" for "settled" and no relaxation.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall i, x :: 0 <= i < \|order\| && 0 <= x < n && !used[x] ==> a[order[i]] <= a[x]` | ✗ invariant maintained `invariant forall i, j :: 0 <= i < j < \|order\| ==> a[order[i]] <= a[order[j]]` |
| off W1 `Size(S + {m}, 0, n);` | ✗ termination `decreases n - \|S\|` |

**W2 · R4 + R5: a crossing costs at least 1.** A route on the number line that starts at a
position `>= 0` and ends below `0` walks at least `1`. Cut it where it crosses (R4) into the part up
to the crossing and the part from it; the second part starts with the crossing step, at least `1`
long. The cut is `W2_split`, an induction on `k` with R5's assert, and a `forall` statement
proves the bound for every route. This is `SettledBound`'s proof, with "settled" replaced by
"`>= 0`" and `NoShorter` for the first part replaced by `Travel >= 0`.

| Experiment | Verifier |
|---|---|
| off W2 `assert q[..k + 1][1..] == q[1..][..k];` | ✗ postcondition `ensures Travel(q) == Travel(q[..k + 1]) + Travel(q[k..])` |
| off W2 `W2_split(q[1..], k - 1);` | ✗ postcondition `ensures Travel(q) == Travel(q[..k + 1]) + Travel(q[k..])` |
| off W2 `W2_split(q, k);` | ✗ forall postcondition `ensures Travel(q) >= 1` |
| probe `assert Travel(q[k..]) >= Dist(q[k], q[k + 1]);` | ✓ known |

The probe shows that the part from the crossing unfolds one step by itself. In `SettledBound` the
same unfolding gives `Weight(W, p[k..]) >= W[p[k]][p[k + 1]]`, and `WeightSplit`'s `ensures`
mentions `Weight(W, p[..k + 1])`, which fires `NoShorter` for `p[k]` with no extra line.

## Traps

- **Trigger the witness invariant on `P[x]`.** Written without `{:trigger P[x]}`, the solution
  gets "Verification out of resource (Dijkstra)" on the relax loop's witness invariant, and, with
  the bounds written `x < n` for a local `n := |W|`, a second one on the scan's invariant
  `m < n ==> …` (with `|W|` written out, only the first): every read of `d` fires
  `Weight(W, P[x]) == d[x]` (R3). With the trigger, close with the `forall` statement that
  asserts the witness for `P[v]`; without that statement, "a postcondition could not be proved on
  this return path" on the `SomePath` ensures.
- **Why `SomePath` is a named predicate.** Written inline,
  `forall v :: 0 <= v < |W| ==> exists p :: Path(W, p, s, v) && Weight(W, p) == d[v]` cannot be
  proved here even by a `forall` statement whose `ensures` is that same formula: `d[v]` sits only
  inside the `exists`, so the verifier has no term to fire on. `SomePath(W, s, v, d[v])` carries
  `d[v]` outside the `exists`. The frozen spec has it; the trap is for your own invariants.
- **`{:isolate_assertions}` is part of the spec.** The reference solution also verifies without it,
  but the cost of the whole method then depends on the exact wording of the invariants: rewordings
  of it measured between about 1.8M and 5.6M resource units (the strict limit is 5M, the learner
  limit 10M). With it, the largest single check is about 1M, and an out-of-resource error points at
  one invariant instead of the whole method.
- **The relax loop restates every main invariant that mentions `d` or `P`** (M068). It writes
  `d` (an array: the heap) and `P`, so a fact about them that it does not restate is lost at its
  head. The facts about `done` and `S` (lengths, bounds, `s in S`, `x in S <==> done[x]`) carry
  over unrestated: the loop assigns neither. That needs `done` to be a `seq<bool>`, updated as
  `done := done[m := true]`. As a `bool` array it is on the heap with `d`, and the relax loop
  loses it: "this invariant could not be proved to be maintained by the loop" on the main loop's
  `x in S <==> done[x]` and on the relax loop's "relaxed", until that fact is restated. "Relaxed" needs the guard `(u != m || x < v)`;
  written as in the main loop, "this loop invariant could not be proved on entry".
- **Keep `m <= n` in the scan.** Without it, `m != n` after the scan does not give `m < n`: "index
  out of range" at `d[m]` in the scan's guard and "a precondition for this call could not be
  proved" at `SettledBound`.
- **No infinity.** `d` starts at `W[s][v]`, a real path weight, so every entry has a witness from
  the first line. Settling `s` before the loop makes that work; there is no "not reached yet"
  value to track, and missing edges are out of the model.
- **The spec does not force Dijkstra.** It states what `d` is, not how it is computed: another
  correct algorithm would satisfy it. Write the dense version; the point is the greedy invariant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the least unused index, or none | `m := n;` then a `for` loop with `invariant m <= n`, `m == n ==> all scanned used`, `m < n ==> !used[m] && a[m] <= every unused scanned` | R1 |
| a loop left only by `break` | `while true … decreases n - \|S\|`, `if m == n { break; }` | R2 |
| keep `n - \|S\|` bounded | `CardBelow(S + {m}, n);` before adding `m`; no `\|S\| <= n` invariant needed | R2 |
| what holds after `break` | the state at the `break` (e.g. the scan's "all done"); invariants are not checked there | R2 |
| a fact that should fire only at the witness | `invariant forall x {:trigger P[x]} :: … ==> Weight(W, P[x]) == d[x]` | R3 |
| fire it for an `exists` goal | `forall v \| … ensures SomePath(W, s, v, d[v]) { assert Path(W, P[v], s, v) && Weight(W, P[v]) == d[v]; }` | R3 |
| an `exists` that mentions only one array cell | wrap it in a named `ghost predicate` with the cell as an argument | R3 |
| a lemma returning an index, by recursion on the tail | `k := L(q[1..]); k := k + 1;` | R4 |
| unfold a front-recursive sum on a prefix | `assert q[..k + 1][1..] == q[1..][..k];` | R5 |
| unfold a front-recursive sum past an append | `assert (p + [v])[1..] == p[1..] + [v];` (E094) | |
| extend a witness path | `WeightSnoc(W, P[m], v); P := P[v := P[m] + [v]];` | Part 1 |
| the greedy step | a step where the path leaves `S`, cut there, settled bound + relaxed bound + minimum | W2 |
| a part-way invariant in the relax loop | `… && (u != m \|\| x < v) ==> d[x] <= d[u] + W[u][x]` | Part 1 |
| what an inner loop must restate | the outer invariants about what it assigns (`d`, `P`); facts about `done` (a `seq`), `S` carry over | Part 1 |
| keep a long invariant list within the limit | `method {:isolate_assertions} M` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
