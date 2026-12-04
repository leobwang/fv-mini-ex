# H040 · BFS shortest distances: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences and slices, sets, ghost variables and ghost predicates; the topic's graph model
and nested loops that restate the outer invariants (M068); walks, `IsWalk`/`WalkFromTo`, appending
a vertex to a walk and the induction that drops a walk's last vertex (M070); set sizes, and the
lemma that bounds a set by the range its members lie in (M072). **New here:** a worklist loop
whose end moves, and its measure `n - head`; a ghost set that counts what a fixed-size array holds,
to keep its writes in range; a ghost position index; the layered queue invariant; ghost witness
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
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a stronger invariant that the step needs (a position index, R3; the inner "scanned so far" fact) |
| index out of range | `q[tail]` (or `b[t]`) with `tail` not known to be below the array's length | the counting set and the size lemma, called before the write (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | the measure Dafny guessed from the guard (`tail - head`) does not go down, since the body moves `tail` | `decreases n - head` (R1) |
| decreases expression must be bounded below by 0 at end of loop iteration | the written measure `n - head` is not known to stay `>= 0` | an invariant `tail <= n` (R1) |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for the arbitrary `v`, `p` | the lemma call in the body (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource (BFS) | the verifier gave up within the resource limit | a missing step (the witness assert); never delete `{:isolate_assertions}` |

The out-of-resource message appears in no experiment: it is a SKELETON checkpoint (the witness
assert) and a trap (`{:isolate_assertions}`).

---

## Part 1 · `BFS`

Statement: given a valid graph `g` and a source `s < |g|`, return a fresh array `dist` with one
entry per vertex and `dist[s] == 0`. Every entry is `-1` or a natural. Two halves say that a
natural is the distance: **witnesses**, every `dist[v] >= 0` is the edge count of some walk from `s`
to `v` (an `exists`); and a **bound**, every walk from `s` to `v` has at least `dist[v]` edges and
`dist[v] >= 0`. The bound also says that `-1` means unreachable: a walk to `v` forces
`dist[v] >= 0`. The method carries `{:isolate_assertions}` (part of the spec): each assertion,
invariant and postcondition is proved in a separate verifier run, so the long invariant list
stays within the resource limit. The milestones are `CardBelow` (M072's size lemma with the range
`0 .. n - 1`, reused rather than new) and `LowerBound` (M070's lemma, with "labels grow by at most
one along every edge out of a labelled vertex" written out instead of M070's predicate `Triangle`,
which names that same condition).

### The queue and its end

**R1 · `decreases n - head`** on a worklist loop changes the **goal list**: every pass must make
`n - head` smaller and keep it `>= 0`. The loop runs `while head < |w|` (in the exercise,
`while head < tail`), and the body may append, so the end moves. With no `decreases`, Dafny guesses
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

**R2 · a ghost counting set** changes the **context**. Writing `b[t]` needs `t < b.Length`, and
nothing in the loop says how far `t` can go. Keep a ghost set `S` of the values written so far, with
the invariant `|S| == t`. A value `x` not in `S` makes `S + {x}` exactly one bigger (known with no
step), and the size lemma, called on `S + {x}` with all members below `n`, gives `|S| + 1 <= n`,
so `t < n`. The call must come **before** the write and on `S + {x}`: on `S` it gives only
`t <= n`. Placeholders: `a: seq<nat>` with entries below `n`, `b: array<nat>` of length `n`, the
flags `seen: seq<bool>`, `Size(S, lo, hi)` (M072's lemma: members in `lo .. hi - 1` give
`|S| <= hi - lo`).

| Experiment | Verifier |
|---|---|
| off R2 `invariant \|S\| == t` | ✗ index `b[t] := x;` |
| probe `assert \|S + {x}\| == \|S\| + 1;` | ✓ known |
| probe `assert t < n;` | ✗ unknown |
| off R2 `Size(S + {x}, 0, n);` | ✗ index `b[t] := x;` |

The `t < n` probe sits before the lemma call; below it, it verifies. In the exercise `S` is `D`,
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
`x in w` needs. In the exercise the queue is the array `q`, `h` is `head`, and "done" is "every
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
`LowerBound(g, dist[..], s, p);`. Its second `requires` is the "done" invariant at `head == tail`.

### The two invariants no entry covers

**Layers.** Labels never decrease along `q[..tail)`, and while `head < tail` no label is above
`dist[q[head]] + 1`. So when `u = q[head]` is handled, a neighbour labelled earlier already has a
label `<= dist[u] + 1`, and a new one gets exactly `dist[u] + 1`, which is the largest label so
far, so the order along `q` is kept. When `head` moves on, the bound moves with it because
`dist[q[head]] <= dist[q[head + 1]]`. The guard `head < tail ==>` is needed: at the end
`head == tail`, and `q[head]` may be past the end of `q`.

**Witnesses.** The postcondition `exists p :: WalkFromTo(g, p, s, v) && |p| - 1 == dist[v]` needs a
walk the verifier can see. Keep a ghost `P: seq<seq<nat>>` with `P[v]` such a walk for every
labelled `v`: `[s]` for `s`, and `P[u] + [v]` when `v` is discovered from `u` (M070's append). At
the end the invariant names the witness `P[v]` for every `v`, and the `exists` follows.

### Worked combinations

**W1 · R1 + R2 + R3: a halving queue.** The values reached from `x0` by halving, collected in a
queue: the fixed-size array `b`, `head` (next to handle) and `t` (next free slot). A value is
appended the first time it is seen. The counting set (R2) keeps `t <= n`, so the measure
`n - head` works (R1); `pos` (R3) turns "handled" into a fact about values: every seen value whose
position is `< head` has its half seen too. When `head == t`, that is every seen value. This is the
exercise's queue without labels and with one successor per value.

| Experiment | Verifier |
|---|---|
| off W1 `invariant \|S\| == t` | ✗ index `b[t] := y;` |
| off W1 `invariant forall x :: 0 <= x < n && seen[x] ==> pos[x] < t && b[pos[x]] == x` | ✗ postcondition `ensures forall x :: 0 <= x < n && seen[x] ==> seen[x / 2]` · ✗ invariant maintained `seen[x] && pos[x] < head ==> seen[x / 2]` |
| off W1 `invariant forall x :: 0 <= x < n && seen[x] && pos[x] < head ==> seen[x / 2]` | ✗ postcondition `ensures forall x :: 0 <= x < n && seen[x] ==> seen[x / 2]` |
| off W1 `Size(S + {y}, 0, n);` | ✗ index `b[t] := y;` |

Without `pos`, two things break: the handled invariant cannot move to `head + 1` (R3), and at the
end nothing says every seen value has a position below `t == head`.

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
  supplying a decreases clause for the loop" on the `while`: the body appends, so `tail - head`
  does not go down. Write `decreases |g| - head`, which needs the invariant `tail <= |g|` (R1).
- **Call `CardBelow` before the write, on `D + {v}`.** Called after `D := D + {v}` (on the new
  `D`), it comes too late: `q[tail] := v` gets "index out of range". On the old `D` it gives only
  `tail <= |g|` (R2's `t < n` probe).
- **Keep the guard `head < tail ==>` on the layer bound.** Without it, the outer invariant gets
  three errors: "this invariant could not be proved to be maintained by the loop" and two "index
  out of range" at `q[head]`, since after the last pass `head == tail` may be `|g|`.
- **The witness needs an assert.** Without `assert WalkFromTo(g, P[u] + [v], s, v);` before the
  updates, the method gets "Verification out of resource (BFS)" at the inner witness invariant,
  not a plain error.
- **`{:isolate_assertions}` is part of the spec.** The solution without it runs out of resource as
  a whole ("Verification out of resource (BFS)" at the method). It does not change what is
  proved, only how the work is split.
- **The inner "scanned so far" fact is an `in` fact.** `forall w :: w in g[u][..i] ==> …` at
  `i == |g[u]|` is the same fact for all of `g[u]`, with no assert. A count `multiset(g[u][..i])`
  would need M068's two extensionality asserts; membership needs none. Without this inner
  invariant, the outer "done" invariant is "not maintained" after `head := head + 1`.
- **The inner loop restates every outer invariant** (M068). It assigns `dist`, `q`, `tail` and the
  ghosts, so an outer fact it does not restate is lost at the inner loop's head. The SKELETON's
  checkpoints are measured with the invariants written exactly as in H3; with other guards the
  error counts may differ.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose end moves | `while head < tail … decreases n - head` with `invariant tail <= n` | R1 |
| keep `q[tail] := v` in range | ghost `D` with `\|D\| == tail`, `CardBelow(D + {v}, \|g\|);` before the write | R2 |
| adding a new member to a set | `\|S + {x}\| == \|S\| + 1` when `x !in S` (no step) | R2 |
| find a value's place in the queue | ghost `pos`, `invariant … ==> pos[x] < tail && q[pos[x]] == x` | R3 |
| "handled" for values | `invariant forall x :: … && pos[x] < head ==> Done(x)` | R3 |
| the vertex being handled | inner `invariant q[head] == u` | R3 |
| a lemma for every pair | `forall v, p \| R(v, p) ensures Q(v, p) { L(…); }` | R4 |
| a lemma about an array's contents | pass `a[..]`; `a[..][i] == a[i]` is known | R4 |
| BFS labels are shortest | layers: nondecreasing along `q[..tail)`, all `<= dist[q[head]] + 1` while `head < tail` | Part 1 |
| an `exists` walk in the postcondition | ghost `P` with `WalkFromTo(g, P[v], s, v)`; `P := P[v := P[u] + [v]];` after asserting the new walk | Part 1 |
| bound every walk from the labels | `LowerBound` by induction on `p[..\|p\| - 1]`, called in a `forall` | R4, W2 |
| keep a long invariant list within the limit | `method {:isolate_assertions} M` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
