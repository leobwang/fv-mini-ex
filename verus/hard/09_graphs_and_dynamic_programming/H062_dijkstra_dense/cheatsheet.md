# H062 · Dijkstra, dense O(n^2) version: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`; and this topic's earlier constructs: `g.deep_view()`,
the bridge assert for an exec read of `g[u][k]`, a walk witness asserted at its trigger term (E105),
induction on a walk with `drop_last` (E106), `for` loops, loop isolation, `=~=`, `Vec::set`,
`&mut` parameters with `old`/`final`. **New here:** a pair read out of a nested `Vec`, induction
along a walk given by two sequences, an argmin scan with a sentinel, `choose` with two bound
variables, extending a witness of a recursive spec over two sequences, a `loop` with an `ensures`
that holds at its `break`, a ghost `Set` as a termination measure (`lemma_len_subset`),
`assert forall … implies … by { lemma(..) }`, and firing a `forall` by asserting its trigger term.

**Dijkstra's algorithm** computes, from a start vertex `s`, the least weight of a walk to every
vertex, when no weight is negative. Each vertex has a tentative distance `dist[v]` (`INF` =
`u64::MAX` at first, 0 for `s`). A **round** picks the **unsettled** vertex `u` with the least
finite `dist[u]`, marks it **settled** (`done[u] = true`), and **relaxes** its out-edges: for an
edge `u -> v` of weight `w`, if `dist[u] + w < dist[v]`, then `dist[v] = dist[u] + w`. The dense
version finds `u` by scanning all `n` vertices, so it runs in O(n^2) time plus the edges. It stops
when no unsettled vertex has a finite `dist`. An edge `u -> v` of weight `w` is **tight** when
`dist[v] != INF` and `dist[v] <= dist[u] + w` (the `tight` predicate asks this of every out-edge of
`u`; the finiteness part is what makes every reachable `dist[v]` finite). When every edge out of a
finite `dist[u]` is tight and `dist[s] == 0`, every `v` reachable from `s` has a finite `dist[v]`
and no walk from `s` to `v` weighs less than `dist[v]` (a **potential** argument, milestone A).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H062` checks that.
To try a SKELETON checkpoint, edit `problem.rs` in place and restore it afterwards:
`tools/check-file` accepts only the folder's own files.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis is missing, or the last step's facts never fired | the recursive call on `drop_last` (R1), and an assert that names the last step's term |
| invariant not satisfied before loop | the invariant is false at the start | supply the start's witness (W1), or fix the start values |
| invariant not satisfied at end of loop body | one pass of the body does not keep the invariant | the step in the body (R5's `=~=`, R4's witness), or a stronger invariant |
| decreases not satisfied at end of loop | the measure is not shown to shrink and stay `>= 0` | the fact that bounds it: `lemma_len_subset` for a set size (R7) |
| precondition not satisfied | a call's `requires` (or `v[i]`'s `i < v.len()`) is not known | a bridge assert (R3), or restate the fact in the invariant |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64` | the bound invariant (`bounded`), made usable by the bridge assert (R3) |
| assertion failed (on an `assert forall … by`) | the block does not prove the body for an arbitrary instance | a lemma call inside the block (R8), or a trigger term (R9) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or mark a `#[trigger]` |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function, and `final(dist)` of a `&mut` parameter is
`mut_ref_future(old(dist))`.

---

## Part 1 · `lemma_potential`

Statement (milestone A): if `d[s] == 0` and every edge `u -> v` of weight `w` with `d[u] != INF`
has `d[v] != INF` and `d[v] <= d[u] + w` (the edge clause of the `ensures`), then every walk
`(p, ks)` from `s` to `t` ends at a finite `d[t]` with `d[t] <= weight(g, p, ks)`. The last
`ensures` of `dijkstra` is this lemma for every walk at once (Part 4, R8).

### Induction along a walk of two sequences

**R1 · a `proof fn` with `decreases cs.len()` that calls itself on `p.drop_last()`, `cs.drop_last()`**
changes the **context**: the call adds its `ensures` for the walk without its last step (the
induction hypothesis), at its end `p[i]` with `i = cs.len() - 1`. That shorter pair is still a
tour by itself: no step is needed for the call's `requires`. The last step is then handled by
naming a term of it, here `cs[i]`, which fires the step clause of `tour` at `i`
(`p[i + 1] == p[i] + 1`). In the exercise the term is `g[p[i]][ks[i]]`, which fires both the walk's
step clause and the edge `requires`. Name `i` (`let i: int = cs.len() - 1;`) to keep the terms
short. Arithmetic on bare literals in a spec index mis-types: `p[0 + 1]` is a type error
(`expected int, found nat`), while `p[i + 1]` with `i: int` is fine. Placeholders: a train line `fares: Seq<Seq<u64>>` (`fares[a][c]` = price of class
`c` on the leg from stop `a` to `a + 1`), a tour `p` (stops) with `cs` (classes), from `a` to `b`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_stops(fares, p.drop_last(), cs.drop_last(), a, p[i]);` | ✗ postcondition `b == a + cs.len()` |
| off R1 `assert(0 <= cs[i]);` | ✗ postcondition `b == a + cs.len()` |

W2 (Part 4) is the potential lemma itself on the train line.

## Part 2 · `select_min`

Statement (milestone B): return an unsettled `u` with `dist[u] != INF` and `dist[u] <= dist[y]` for
every unsettled `y`, or `dist.len()` when every unsettled vertex is `INF`.

### An argmin scan with a sentinel

**R2 · `best == n` as "none yet"** changes the **goal list**: three invariants, each to hold before
the loop and be kept. One ties `best` to the value `bp` it stands for, one says what `best == n`
means for the part scanned so far, and one bounds every candidate scanned so far from below by
`bp`. The second is needed to keep the third: when the first candidate appears, `best` jumps from
`n` to `i`, and only "everything before `i` was excluded" makes `bp` a lower bound for them.
Placeholders: `price: &Vec<u32>`, `sold: &Vec<bool>`; the result is the cheapest unsold item, or
`price.len()` if all are sold. In the exercise the sentinel's value is `bd == INF`, and an `INF`
entry is never picked (`dist[i] < bd` fails).

| Experiment | Verifier |
|---|---|
| off R2 `best < n ==> !sold[best as int] && price[best as int] == bp,` | ✗ postcondition `j < price.len() ==> !sold[j as int]` · ✘ `!(old(sold).view().index(j))` · ✘ `old(price).view().index(j) <= old(price).view().index(y)` |
| off R2 `best == n ==> forall\|y: int\| 0 <= y < i ==> #[trigger] sold[y],` | ✗ invariant maintained `best < n ==> forall\|y: int\| 0 <= y < i && !#[trigger] sold[y] ==> bp <= price[y]` · ✗ postcondition `j == price.len() ==> forall\|y: int\| 0 <= y < price.len() ==> #[trigger] sold[y]` · ✘ `old(sold).view().index(y)` |
| off R2 `best < n ==> forall\|y: int\| 0 <= y < i && !#[trigger] sold[y] ==> bp <= price[y],` | ✗ postcondition `&& forall\|y: int\| 0 <= y < price.len() && !#[trigger] sold[y] ==> price[j as int] <= price[y]` · ✘ `old(price).view().index(j) <= old(price).view().index(y)` |

## Part 3 · `relax`

Statement (milestone C): `u` has just been settled (`done[u]`), `dist[u]` is finite and no settled
`dist` exceeds it. Relax every out-edge of `u`, keeping `walks_ok`, `bounded` and `ordered`, so
that afterwards every settled vertex, `u` included, is tight. The helper predicates in the
milestone block: `walks_ok(g, s, d)` (every finite `d[v]` is the weight of a walk from `s` to `v`),
`bounded(d, c)` (every finite `d[v]` is `<= c * 1_000_000`), `ordered(d, done)` (settled distances
are `<=` unsettled ones), `tight(g, d, u)` (every out-edge of `u` satisfies the edge clause).

### Reading a weighted edge

**R3 · `let (a, c) = t[x][k];` with the bridge assert** changes the **context**. The pattern names
both halves of the pair. An exec read `t[x][k]` is the term `t@[x]@[k]`, which does not fire a
`forall` stated over `t.deep_view()`. The assert names `t.deep_view()[x][k]`, which does, so
`a < m` and `c <= 1000` become known. Asserting the plain view instead verifies but fires nothing.
Placeholders: `t: &Vec<Vec<(usize, u32)>>` with `fits(t.deep_view(), m)` (every slot `< m`,
every amount `<= 1000`), `marks: &Vec<bool>` of length `m`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(t.deep_view()[x as int][k as int] == (a, c));` | ✗ precondition `if marks[a] { c + 1 } else { c }` · ✗ overflow `c + 1` |
| probe `assert(t[x as int][k as int] == (a, c));` | ✓ known |

In the exercise `(v, w) = g[u][i]`: without the bridge, `du + w` may overflow and `dist[v]` may be
out of range.

### A witness from a forall-of-exists

**R4 · `let (p, cs) = choose|p: Seq<int>, cs: Seq<int>| P(p, cs);`** changes the **context**: with
two bound variables `choose` returns a pair, and `P(p, cs)` is known for it, provided the `exists`
is known there. In the exercise that `exists` is `walks_ok`'s instance at `u` (a `forall` of
`exists`, true there since `dist[u] != INF`). Then a new walk built from
`p` and `cs` proves the new `exists`, once its trigger term is asserted (the R4 step).
Placeholders: a tour from `a` to `b` on the train line; the new tour adds the leg `b -> b + 1` in
class `c`.

| Experiment | Verifier |
|---|---|
| probe `assert(p.last() == b && cs.len() == p.len() - 1);` | ✓ known |
| off R4 `assert(tour_from_to(fares, p.push(b + 1), cs.push(c), a, b + 1));` | ✗ postcondition `tour_from_to(fares, p, cs, a, b + 1)` |

### Extending a weighted witness

**R5 · `assert(p2.drop_last() =~= p); assert(cs2.drop_last() =~= cs);`** changes the **context**.
`cost(fares, p2, cs2)` (like `weight` in the exercise) unfolds through `p2.drop_last()` and
`cs2.drop_last()`, and the verifier must see that those ARE `p` and `cs`. One `=~=` per sequence
gives it, and then the new cost is the old cost plus the new leg's price. Placeholders: as R4,
with `payable(fares, a, b, x)`: a tour from `a` to `b` costs exactly `x`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(p2.drop_last() =~= p);` | ✗ postcondition `payable(fares, a, b + 1, x + fares[b][c])` |
| off R5 `assert(cs2.drop_last() =~= cs);` | ✗ postcondition `payable(fares, a, b + 1, x + fares[b][c])` |
| probe `assert(cost(fares, p2, cs2) == x + fares[b][c]);` | ✓ known |

### Worked combination

**W1 · R3 + R4 + R5:** `best[b]` is the cost of some tour from stop 0 to stop `b` (class 0 on
every leg), kept as the invariant `forall|b| 0 <= b <= i ==> payable(fv, 0, b, best[b])`, a
`forall` of `exists` like `walks_ok`. Before the loop the one-stop tour `seq![0]` is the witness
for stop 0. Each pass reads the next leg's price with a bridge (R3), chooses stop `i`'s tour (R4),
extends it (R5) and pushes the new cost.

| Experiment | Verifier |
|---|---|
| off W1 `assert(tour_from_to(fv, seq![0int], Seq::<int>::empty(), 0, 0));` | ✗ invariant on entry `forall\|b: int\| 0 <= b <= i ==> payable(fv, 0, b, #[trigger] best[b] as int)` |
| off W1 `assert(fv[i as int][0] == f);` | ✗ overflow `best.push(last + f);` · ✗ invariant maintained `forall\|b: int\| 0 <= b <= i ==> best[b] <= b * 1000` · ✘ `last + f < 18446744073709551616` |
| off W1 `assert(p.push(i + 1).drop_last() =~= p);` | ✗ invariant maintained `forall\|b: int\| 0 <= b <= i ==> payable(fv, 0, b, #[trigger] best[b] as int)` |
| off W1 `assert(cs.push(0).drop_last() =~= cs);` | ✗ invariant maintained `forall\|b: int\| 0 <= b <= i ==> payable(fv, 0, b, #[trigger] best[b] as int)` |
| off W1 `assert(tour_from_to(fv, p.push(i + 1), cs.push(0), 0, i + 1));` | ✗ invariant maintained `forall\|b: int\| 0 <= b <= i ==> payable(fv, 0, b, #[trigger] best[b] as int)` |

The exercise's relax does the same at `u` instead of stop `i`, with `v` and the edge index `i` as
the new last entries, and `dist.set(v, nd)` instead of a push.

## Part 4 · `dijkstra`

Statement: the whole `ensures`, from the milestones. The main loop runs rounds until
`select_min` returns `n`.

### The fact at the break

**R6 · `loop` with `ensures E`** changes the **goal list** at each `break` (`E` must hold there,
with the invariant) and the **context** after the loop (`E` is known). A fact known only at the
break, such as the branch condition or a call's `ensures`, survives the loop only through `E`.
Placeholders: `v: &Vec<u32>`; find the first zero, or `v.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `i < v.len() ==> v[i as int] == 0,` | ✗ postcondition `i < v.len() ==> v[i as int] == 0` · ✘ `old(v).view().index(i) == 0` |

In the exercise `E` is "every unsettled vertex is `INF`", from `select_min`'s `ensures` when it
returns `n`.

### A ghost set as the termination measure

**R7 · `let ghost mut seen: Set<int>`, `decreases n - seen.len()`, `lemma_len_subset`** changes the
**context**. The loop has no counter that grows to `n`, but every round adds a new element to a
ghost `Set` inside `0..n` (`set_int_range(0, n)`). Set sizes are never compared by themselves:
`lemma_len_subset(seen.insert(j), set_int_range(0, n))` (which requires the subset) gives
`seen.len() + 1 <= n`, so the measure stays `>= 0` after the insert. The invariant
`m[x] <==> seen.contains(x)` ties the set to the exec flags, so a new unmarked `j` is not in the
set. Placeholders: `n: usize`, flags `m: Vec<bool>`, the helper `pick` (an unmarked index, or
`m.len()`).

| Experiment | Verifier |
|---|---|
| probe `assert(seen.len() < n);` | ✗ unknown |
| off R7 `lemma_len_subset(seen.insert(j as int), set_int_range(0, n as int));` | ✗ termination `loop` |

In the exercise the same fact also keeps `bounded` below `10^11`, because the count is at most
`n <= 100_000`: without the call, the relax call's `requires` fails too.

### From a lemma to a forall

**R8 · `assert forall|p, cs, b| A implies B by { lemma(p, cs, b); }`** changes the **context**:
inside the block `p`, `cs`, `b` are arbitrary and `A` is known; the lemma call proves `B` there,
and afterwards the whole `forall` is known. Write `implies`, not `==>`, so that `A` is known in
the block. Placeholders: R1's lemma, for every tour from stop 0.

| Experiment | Verifier |
|---|---|
| off R8 `r1_stops(fares, p, cs, 0, b);` | ✗ assertion `implies b == cs.len() by {` |

### Firing a forall by its trigger term

**R9 · `assert(m[x]);`** changes the **context**: a `forall` in the context is used only at terms
that match its trigger. Both facts in `requires` are triggered by `m[y]`, and the goal mentions
only `d[x]`. Asserting `m[x]` (a case split the verifier then settles) puts the term in front of
it, so both fire at `x`: if `m[x]` were false, `d[x] == 0` would contradict `d[x] != 0`.
Placeholders: `m: Seq<bool>`, `d: Seq<u64>`.

| Experiment | Verifier |
|---|---|
| off R9 `assert(m[x]);` | ✗ assertion `implies d[x] >= 5 by {` |

In the exercise, after the loop: `dist[u] != INF` plus the loop's `ensures` give `done[u]`, and the
invariant then gives `tight(g, dist, u)`; both are triggered by `done[x]`.

### Worked combination

**W2 · R1 + R8:** the potential lemma on the train line. If `lo[0] == 0` and no leg in any class
costs less than the rise of `lo` along it, every tour from stop 0 costs at least `lo` at its end
(induction, R1), and then for all tours at once (R8). Here the leg's price term
`fares[p[i]][cs[i]]` already appears in `cost`'s unfolding, so no extra assert is needed; in the
exercise the end vertex comes from the edge's target `.0`, which needs the named term.

| Experiment | Verifier |
|---|---|
| off W2 `w2_potential(fares, lo, p.drop_last(), cs.drop_last(), p[i]);` | ✗ postcondition `lo[b] <= cost(fares, p, cs)` |
| off W2 `w2_potential(fares, lo, p, cs, b);` | ✗ assertion `implies lo[b] <= cost(fares, p, cs) by {` |

## Traps

- **An exec read of `g[u][i]` fires nothing** stated over `g.deep_view()`. Bridge it with
  `assert(g.deep_view()[u as int][i as int] == (v, w));` (R3), or `du + w` may overflow and
  `dist[v]` may be out of range.
- **Never compute `INF + w`.** relax reads only `dist[u]`, which is finite (`select_min`), and
  `bounded` keeps it `<= (c - 1) * 1_000_000`, so `du + w` fits.
- **`weight` peels the last step from BOTH sequences.** After pushing, assert
  `p.push(v).drop_last() =~= p` and `ks.push(i).drop_last() =~= ks` (R5).
- **`choose` with two bound variables returns a pair:** `let (p, ks) = choose|p: Seq<int>, ks: Seq<int>| …;`
  (R4). Its condition must match the known `exists` (the same body, the same trigger term).
- **Settled distances never change**, but only because `ordered` and "no settled `dist` exceeds
  `dist[u]`" are in relax's invariant: then `nd < dist[v]` rules out a settled `v`.
- **Loop isolation applies to `relax`'s inner loop:** every `requires` is restated over the current
  `dist`, and `dist[u] == du` is an invariant of its own.
- **A fact at the `break` is lost after a `loop`** unless the loop has an `ensures` (R6).
- **`decreases n - settled.len()`** needs `lemma_len_subset` before the insert (R7). Every `Set`
  is finite at this pin; `settled.finite()` is not needed.
- **The edge clause after the loop fires only at `done[u]`:** assert it (R9).
- **Name the index:** `let i: int = ks.len() - 1;` before `p[i + 1]`. Literal arithmetic such as
  `p[0 + 1]` is a type error (`expected int, found nat`).
- **`tools/check-file` accepts only the folder's files:** try a checkpoint by editing
  `problem.rs` in place, then restore it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a walk | `lemma(.., p.drop_last(), ks.drop_last(), p[i]);` with `let i: int = ks.len() - 1;` | R1 |
| argmin with "none yet" | `best = n` and invariants `best == n ==> …`, `best < n ==> …`, a lower bound on the scanned part | R2 |
| read an edge and use its facts | `let (v, w) = g[u][i]; assert(g.deep_view()[u as int][i as int] == (v, w));` | R3 |
| a witness from an `exists` with two variables | `let (p, ks) = choose\|p: Seq<int>, ks: Seq<int>\| #[trigger] P(p, ks) && …;` | R4 |
| extend a weighted witness by one step | `assert(p.push(v).drop_last() =~= p); assert(ks.push(i).drop_last() =~= ks); assert(P(p.push(v), ks.push(i)));` | R5 |
| a fact from the `break`, after a `loop` | `loop invariant … ensures E decreases … { … break; … }` | R6 |
| terminate by a ghost set's size | `decreases n - seen.len()`; `lemma_len_subset(seen.insert(x), set_int_range(0, n as int));` | R7 |
| a lemma for every walk at once | `assert forall\|p, ks, t\| A implies B by { lemma(p, ks, t); }` | R8 |
| fire a `forall` triggered by `done[x]` | `assert(done[u]);` | R9 |
| a spec value passed to an exec helper | parameter `Ghost(c): Ghost<int>`, argument `Ghost(settled.len() as int)` | |
| a forall-of-exists invariant kept by a loop | W1's shape: witness before the loop, choose + extend in the body | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
