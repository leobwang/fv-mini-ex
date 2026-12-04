# H040 · BFS shortest distances: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences and slices, sets, ghost variables and ghost predicates; the topic's graph model
and nested loops that restate the outer invariants (M068); walks, `IsWalk`/`WalkFromTo`, appending
a vertex to a walk and the induction that drops a walk's last vertex (M070); set sizes, and the
lemma `CardBelow` that bounds a set whose members are all below `n` (M072); the array
initializer lambda with a `requires` (E092). **New here:** a worklist loop
whose end moves, and its measure `n - head`; a ghost set that counts what a sequence holds, to keep
its length below a cap; a ghost position index; the layered queue invariant; ghost witness
walks for an `exists` postcondition; a `forall` statement that turns a lemma into a fact for every
`v` and `p`; and `{:isolate_assertions}`.

**The model.** The graph is the topic's adjacency list `g` (vertices `0 .. |g| - 1`, `g[u]` lists
the targets of `u`'s edges, `ValidGraph(g)`), and a walk `p` is a nonempty sequence of vertices with
`p[i + 1] in g[p[i]]` (`IsWalk`), so it has `|p| - 1` edges; `WalkFromTo(g, p, s, v)` says it starts
at `s` and ends at `v`. The **distance** from `s` to `v` is the fewest edges on any walk from `s` to
`v`. BFS (breadth-first search) finds it for every `v` at once: it handles the vertices in the order
it discovers them, so all vertices at distance `k` are handled before any at distance `k + 1`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H040` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`; an `ensures A && B` gives one error per conjunct | an invariant that supplies the missing fact at the loop's end, or the lemma call (the induction hypothesis) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant that the step needs (a position index, R3; the inner "scanned so far" fact), or the size lemma before an append (R2) |
| index out of range | an index not known to be in range: `d[q[head]]` in an invariant without its `head < \|q\| ==>` guard, or `d[x]` in an array initializer lambda without `requires 0 <= x < \|g\|` | the guard, or the lambda's `requires` |
| cannot prove termination; try supplying a decreases clause for the loop | the measure Dafny guessed from the guard (`\|q\| - head`) does not go down, since the body appends to `q` | `decreases n - head` (R1) |
| decreases expression must be bounded below by 0 at end of loop iteration | the written measure `n - head` is not known to stay `>= 0` | an invariant `\|q\| <= n` (R1) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary `v`, `p` | the lemma call in the body (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource (BFS) | the verifier gave up within the resource limit | keep `d` and `q` as sequences, not arrays (Traps); never delete `{:isolate_assertions}` |

The out-of-resource message appears in no experiment and in no checkpoint of the solution: it is
the trap of writing the loop over two arrays.

---

## Part 1 · `BFS`

Statement: given a valid graph `g` and a source `s < |g|`, return a fresh array `dist` with one
entry per vertex and `dist[s] == 0`. Every entry is `-1` or a natural. Two halves say that a
natural is the distance: **witnesses**, every `dist[v] >= 0` is the edge count of some walk from `s`
to `v` (an `exists`); and a **bound**, every walk from `s` to `v` has at least `dist[v]` edges and
`dist[v] >= 0`. It takes both halves, plus `dist[v] >= -1`, to pin `-1` to "unreachable". The
bound gives one direction: if some walk reaches `v`, then `dist[v] >= 0`, so `dist[v] == -1`
means no walk reaches `v`. The witness half gives the other: if `dist[v] >= 0`, a walk reaches
`v`, so an unreachable `v` cannot have `dist[v] >= 0`, and `dist[v] >= -1` leaves only `-1`.
Without the witness half, a method that labels every vertex `0` would meet the bound. The
method carries `{:isolate_assertions}` (part of the spec): each assertion, invariant and
postcondition is proved in a separate verifier run, so each proof stays small. The milestones
are `CardBelow` (M072's lemma, reused rather than new) and `LowerBound` (M070's lemma, with
"labels grow by at most one along every edge out of a labelled vertex" written out instead of
M070's predicate `Triangle`, which names that same condition).

**Sequences inside, an array at the end.** The loop keeps the labels in `d: seq<int>` and the
queue in `q: seq<nat>` (appending with `q := q + [v]`), and copies the labels once, after the
loop: `dist := new int[|g|](x requires 0 <= x < |g| => d[x]);`. After that line `dist[v] == d[v]`
is known for every `v`. Many invariants talk about `d[q[k]]`; with two arrays, each such fact
reads through two heap updates per new vertex, which costs far more (Traps).

### The queue and its end

**R1 · `decreases n - head`** on a worklist loop changes the **goal list**: every pass must make
`n - head` smaller and keep it `>= 0`. The loop runs `while head < |w|` (in the exercise,
`while head < |q|`), and the body may append, so the end moves. With no `decreases`, Dafny guesses
`|w| - head` from the guard; a pass that appends and advances `head` leaves it unchanged, and Dafny
reports it cannot prove termination. The measure that works counts what is left below a fixed cap
`n`: `head` grows by one each pass, and the invariant `|w| <= n` (with `head <= |w|`) keeps
`n - head >= 0`. Placeholders: `n: nat`, the list `w: seq<nat>`, `head: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant head <= \|w\| <= n` | ✗ termination `decreases n - head` |
| off R1 `decreases n - head` | ✗ termination `while head < \|w\|` |
| probe `assert head < \|w\| <= n;` | ✓ known |

The two errors differ: without the invariant the message is "decreases expression must be bounded
below by 0 at end of loop iteration" on the `decreases` line; without the `decreases` it is "cannot
prove termination; try supplying a decreases clause for the loop" on the `while`.

### Counting the queue

**R2 · a ghost counting set** changes the **context**. The invariant `|b| <= n` survives
`b := b + [x]` only if `|b| < n` before it, and nothing in the loop says how long `b` is. Keep a
ghost set `S` of the values appended so far, with the invariant `|S| == |b|`. A value `x` not in
`S` makes `S + {x}` exactly one bigger (known with no step), and the size lemma, called on
`S + {x}` with all members below `n`, gives `|S| + 1 <= n`, so `|b| < n`. Call it on `S + {x}`
(or on `S` after `x` joins it): on the old `S` it gives only `|b| <= n`. Placeholders:
`a: seq<nat>` with entries below `n`, the result `b: seq<nat>`, the flags `seen: seq<bool>`,
`Size(S, lo, hi)` (members in `lo .. hi - 1` give `|S| <= hi - lo`: a range version of M072's
`CardBelow`, which is `Size` with `lo == 0`).

| Experiment | Verifier |
|---|---|
| off R2 `invariant \|S\| == \|b\|` | ✗ invariant maintained `invariant \|b\| <= n && \|seen\| == n` |
| probe `assert \|S + {x}\| == \|S\| + 1;` | ✓ known |
| probe `assert \|b\| < n;` | ✗ unknown |
| off R2 `Size(S + {x}, 0, n);` | ✗ invariant maintained `invariant \|b\| <= n && \|seen\| == n` |

The `|b| < n` probe sits before the lemma call; below it, it verifies. In the exercise `S` is `D`,
the discovered vertices, and `x in D` exactly when `dist[x] >= 0`, so "not in `D`" is the test
`dist[v] < 0`.

### Finding a vertex in the queue

**R3 · a ghost position index `pos`** changes the **context**: `pos[x]` is where the value `x` sits
in the list `w`, with `w[pos[x]] == x`. A loop over positions `h` can then say what it has done for
**values**: "`x` is done once `pos[x] < h`". When the pass handles `w[h]`, the only value with
`pos[x] == h` is `w[h]` itself (since `w[pos[x]] == x`), so the invariant moves from `h` to `h + 1`.
Without the fact `w[pos[x]] == x`, the verifier cannot tell which value just became done.
Placeholders: `w: seq<nat>` with entries below `n`, `pos: seq<nat>` of length `n`, a set `S` of
values, the flags `ok: seq<bool>`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall x :: x in S ==> w[pos[x]] == x` | ✗ invariant maintained `invariant forall x :: x in S && pos[x] < h ==> ok[x]` |
| off R3 `invariant forall x :: x in S && pos[x] < h ==> ok[x]` | ✗ postcondition `ensures forall x :: x in S ==> ok[x]` |
| probe `assert forall x :: x in S ==> x in w;` | ✓ known |

The probe shows that `pos` gives membership for free: `w[pos[x]] == x` names the position that
`x in w` needs. In the exercise the queue is the sequence `q`, `h` is `head`, and "done" is "every
edge `x -> w` has `0 <= dist[w] <= dist[x] + 1`". The inner loop's invariant `q[head] == u` is what
lets that fact, proved for `u`, move to `pos[u] < head + 1`.

### From one walk to every walk

**R4 · `forall i, j | R(i, j) ensures Q(i, j) { L(…); }`** changes the **context**. The body
proves `Q` for one arbitrary pair, here by a lemma call, and afterwards
`forall i, j :: R(i, j) ==> Q(i, j)` is known. A lemma about sequences applies to an array's
contents through `a[..]`, and `a[..][i]` is `a[i]` with no step. Placeholders: `a: array<int>`,
`Up(s)` (`s` never goes down from one position to the next), `UpFar(s, i, j)` (a lemma: `Up(s)` and
`i <= j` give `s[i] <= s[j]`).

| Experiment | Verifier |
|---|---|
| probe `assert forall i, j :: 0 <= i <= j < a.Length ==> a[i] <= a[j];` | ✗ unknown |
| probe `assert a[..][i] == a[i];` | ✓ known |
| off R4 `UpFar(a[..], i, j);` | ✗ forall postcondition `ensures a[i] <= a[j]` |

In the exercise the pair is `v, p` with `0 <= v < |g| && WalkFromTo(g, p, s, v)`, and the body is
`LowerBound(g, d, s, p);`, on the sequence `d` itself (for an array you would pass `dist[..]`). Its
second `requires` is the "done" invariant at `head == |q|`, and the initializer gives
`dist[v] == d[v]`, which turns the lemma's fact about `d` into the `ensures` about `dist`.
`LowerBound`'s own body is the call on `p[..|p| - 1]` under `if |p| > 1`, and nothing more:
`IsWalk` carries over to the prefix (a `forall`-defined predicate), and the last edge
`p[|p| - 2] -> p[|p| - 1]` meets the second `requires` with no assert.

### The two invariants no entry covers

**Layers.** Labels never decrease along `q`, and while `head < |q|` no label is above
`d[q[head]] + 1`. So when `u = q[head]` is handled, a neighbour labelled earlier already has a
label `<= d[u] + 1`, and a new one gets exactly `d[u] + 1`, which is the largest label so far,
so the order along `q` is kept. When `head` moves on, the bound moves with it because
`d[q[head]] <= d[q[head + 1]]`. The guard `head < |q| ==>` is needed: at the end `head == |q|`,
and `q[head]` is past the end of `q`.

**Witnesses.** The postcondition `exists p :: WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]` needs a
walk the verifier can see. Keep a ghost `P: seq<seq<nat>>` with `P[v]` such a walk for every
labelled `v`: `[s]` for `s`, and `P[u] + [v]` when `v` is discovered from `u` (M070's append; the
verifier sees that it is a walk with no assert). At the end the invariant names the witness
`P[v]` for every `v`, and the `exists` follows with no assert: the term `P[v]` in the invariant
is the candidate the verifier tries for `p`. An `assert WalkFromTo(g, P[v], s, v)` is not needed.

### Worked combinations

**W1 · R1 + R2 + R3: a halving queue.** The values reached from `x0` by halving, collected in a
queue: the sequence `b` and `head` (next to handle). A value is appended the first time it is
seen. The counting set (R2) keeps `|b| <= n`, so the measure `n - head` works (R1); `pos` (R3)
turns "handled" into a fact about values: every seen value whose position is `< head` has its half
seen too. When `head == |b|`, that is every seen value. This is the exercise's queue without labels
and with one successor per value.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|S\| == \|b\|` | ✗ invariant maintained `invariant 0 <= head <= \|b\| <= n` |
| off W1 `invariant forall x :: 0 <= x < n && seen[x] ==> pos[x] < \|b\| && b[pos[x]] == x` | ✗ postcondition `ensures forall x :: 0 <= x < n && seen[x] ==> seen[x / 2]` · ✗ invariant maintained `seen[x] && pos[x] < head ==> seen[x / 2]` |
| off W1 `invariant forall x :: 0 <= x < n && seen[x] && pos[x] < head ==> seen[x / 2]` | ✗ postcondition `ensures forall x :: 0 <= x < n && seen[x] ==> seen[x / 2]` |
| off W1 `Size(S + {y}, 0, n);` | ✗ invariant maintained `invariant 0 <= head <= \|b\| <= n` |

Without `pos`, two things break: the handled invariant cannot move to `head + 1` (R3), and at the
end nothing says every seen value has a position below `|b| == head`.

**W2 · R4 + an induction: every iterate.** A set closed under halving (the flags `seen`) holds
every iterate `Halve(x, k)` (`x` halved `k` times) of its members. The lemma inducts on `k`,
calling itself on `k - 1`, as `LowerBound` drops a walk's last vertex. Then a `forall` statement
(R4) turns it into a fact for every `k`.

| Experiment | Verifier |
|---|---|
| off W2 `if k > 0 { W2_iter(seen, x, k - 1); }` | ✗ postcondition `Halve(x, k) < \|seen\|` · ✗ postcondition `seen[Halve(x, k)]` |
| off W2 `W2_iter(seen, x, k);` | ✗ forall postcondition `Halve(x, k) < \|seen\|` · ✗ forall postcondition `seen[Halve(x, k)]` |

Each row is two errors, one per conjunct of `Halve(x, k) < |seen| && seen[Halve(x, k)]`. The
exercise combines the two: W1's queue, with labels and a whole list `g[u]` of successors (an inner
loop, M068), and W2's closing step, with `LowerBound` for `W2_iter` and the pair `v, p` for `k`.

## Traps

- **The guessed measure fails.** With no `decreases`, the loop gets "cannot prove termination; try
  supplying a decreases clause for the loop" on the `while`: the body appends, so `|q| - head`
  does not go down. Write `decreases |g| - head`, which needs the invariant `|q| <= |g|` (R1).
- **Call `CardBelow` on `D + {v}`, not on the old `D`.** On the old `D` it gives only
  `|q| <= |g|`, and the inner bound `head < |q| <= |g|` is "not maintained" (R2's `|b| < n`
  probe). After `D := D + {v}`, the call on the new `D` works too.
- **Keep the guard `head < |q| ==>` on the layer bound.** Without it, the outer invariant gets
  three errors: "this invariant could not be proved to be maintained by the loop" and two "index
  out of range" at `d[q[head]]`, since after the last pass `head == |q|`.
- **Keep `d` and `q` as sequences, not arrays.** The same invariants written over two arrays
  (`dist[q[k]]` with `dist` and `q` both arrays) verified with the default seed, but with the
  solver's random seed changed (`--boogie -randomSeed:N`, N = 1 .. 16) the inner "dist never
  decreases along q" invariant needed more than the 10M limit on 3 seeds out of 16 (up to 24M):
  "Verification out of resource (BFS)". With sequences the costliest single proof stays under 2M
  on 32 seeds. A proof that passes on one seed and fails on another can fail on another machine
  or Dafny build.
- **The array initializer lambda needs a `requires`.** `new int[|g|](x => d[x])` gets "index out
  of range" at `d[x]`: the lambda is checked for every `x`, not only for indices below `|g|`.
  Write `x requires 0 <= x < |g| => d[x]` (E092).
- **`{:isolate_assertions}` is part of the spec.** The solution also verifies without it, but as
  one proof that costs 4-6M of the 10M limit (seeds 1 .. 8), against under 2M per piece with it.
  It does not change what is proved, only how the work is split, and it reports each failing
  invariant on its own.
- **The inner "scanned so far" fact is an `in` fact.** `forall w :: w in g[u][..i] ==> …` at
  `i == |g[u]|` is the same fact for all of `g[u]`, with no assert. A count `multiset(g[u][..i])`
  would need M068's two extensionality asserts; membership needs none. Without this inner
  invariant, the outer "done" invariant is "not maintained" after `head := head + 1`.
- **The inner loop restates every outer invariant** (M068). It assigns `d`, `q` and the ghosts,
  so an outer fact it does not restate is lost at the inner loop's head. The SKELETON's
  checkpoints are measured with the invariants of its steps 3-4 (the layer order over every
  pair `k1 <= k2`, the "done" formula as written there, vertices guarded by `0 <= x < |g|`);
  with other guards the error counts may differ.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose end moves | `while head < \|q\| … decreases n - head` with `invariant \|q\| <= n` | R1 |
| keep `\|q\| <= \|g\|` across `q := q + [v]` | ghost `D` with `\|D\| == \|q\|`, `CardBelow(D + {v}, \|g\|);` | R2 |
| adding a new member to a set | `\|S + {x}\| == \|S\| + 1` when `x !in S` (no step) | R2 |
| find a value's place in the queue | ghost `pos`, `invariant … ==> pos[x] < \|q\| && q[pos[x]] == x` | R3 |
| "handled" for values | `invariant forall x :: … && pos[x] < head ==> Done(x)` | R3 |
| the vertex being handled | inner `invariant q[head] == u` | R3 |
| a lemma for every pair | `forall v, p \| R(v, p) ensures Q(v, p) { L(…); }` | R4 |
| a lemma about an array's contents | pass `a[..]`; `a[..][i] == a[i]` is known | R4 |
| BFS labels are shortest | layers: nondecreasing along `q`, all `<= d[q[head]] + 1` while `head < \|q\|` | Part 1 |
| an `exists` walk in the postcondition | ghost `P` with `WalkFromTo(g, P[v], s, v)`; `P := P[v := P[u] + [v]];` | Part 1 |
| state that `d[q[k]]` facts can afford | `d: seq<int>`, `q: seq<nat>`; `dist := new int[\|g\|](x requires 0 <= x < \|g\| => d[x]);` at the end | Part 1 |
| bound every walk from the labels | `LowerBound` by induction on `p[..\|p\| - 1]`, called in a `forall` | R4, W2 |
| keep a long invariant list within the limit | `method {:isolate_assertions} M` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
