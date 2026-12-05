# M222 · Ring all-reduce = reduce-scatter + all-gather: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and sequences of sequences,
`forall`, recursive functions. Also the constructs of M217 (ring reduce-scatter): a function over
steps built from `seq(n, j => …)`, induction on a step count with `{:induction false}`, a
two-clause induction hypothesis about every node at once, and the one-`if` ring helpers
`Fwd`/`Back`. **New here:** a `decreases` clause on one argument when the recursive call moves
another, a two-case statement whose cases lean on each other at the recursive call, range sums
written as differences of prefix sums, asserts that name the cell a nested comprehension writes,
`forall` statements that hand one lemma's result to another lemma's `requires`, and an assert that
names the index a `forall` fact needs.

**The domain in one paragraph.** All-reduce leaves on every GPU the sum, over all GPUs, of their
input vectors; data-parallel training uses it to sum gradients. NCCL (NVIDIA Collective
Communications Library) has a ring algorithm: it splits each vector into N chunks and runs two
phases round a ring of N nodes. Reduce-scatter (N - 1 steps, the subject of M217): in step k node i
receives chunk `Back(i, k + 1)` from node `Back(i, 1)` and adds it into its own copy, so afterwards
node i owns chunk `Fwd(i, 1)` summed over all N ranks. All-gather (N - 1 more steps): in step k
node i receives chunk `Back(i, k)` from node `Back(i, 1)` and overwrites its own copy, so the
finished chunks travel round the ring until every node has all of them. Each link carries one
chunk, 1/N of the vector, per step, in 2(N - 1) steps; that is why the ring is bandwidth-optimal
(proved in Lean, not here). The transport is InfiniBand RC (Reliable Connected): reliable and in
order, so the model has no loss, duplication or reordering. Each ring link is one queue pair (QP),
the pair of send and receive queues an RC connection uses. Its state machine (states RESET, INIT,
RTR = Ready To Receive, RTS = Ready To Send, ERR = error; SQD/SQE, Send Queue Drained/Error,
omitted; the seven ModifyQP state changes RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS,
any->RESET, any->ERR; PostSend, queueing a send, only in RTS; PostRecv, queueing a receive buffer,
in INIT, RTR or RTS) is assumed to have reached RTS on every link and is not modeled. The exercise
proves that a window over all N ranks is the column sum (it meets every rank once), that
all-gather spreads the reduced chunks, and that after both phases node i's chunk c is the column
sum of chunk c.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M222` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` of `WindowPrefix` or `Gathered`), pointing at the `if k > 0 {` line | the induction step fails: what is known after the `if` body does not give that `ensures` at `k` | the recursive call (R2); in `Gathered`, also the `forall` statements |
| a postcondition could not be proved on this return path, pointing at the lemma's `{` | nothing that would prove the `ensures` was called or asserted | the recursive call or lemma call the SKELETON names; in `AllReduceCorrect`, also name chunk `c` (R6) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not lower the default measure (all parameters in order) | `decreases k` on the TODO line (R1) |
| possible violation of postcondition of forall statement | the body of a `forall … ensures Q { … }` does not prove `Q` for an arbitrary bound variable | an assert that names the written or read cell (R4), or the recursive call before the statement |
| a precondition for this call could not be proved (+ related location: a `requires forall`) | the caller does not know the fact at every node | establish it first, with a lemma call and a `forall` statement (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `WindowPrefix`

Statement (frozen): for every start `i` and window length `0 <= k < N`, the window
`WindowSum(data, N, c, i, k)`, ranks `i, i - 1, …, i - k` going back round the ring, as prefix
differences, one clause per case. Not wrapped (`k <= i`): ranks `i - k .. i`, that is
`ColPrefix(…, i + 1) - ColPrefix(…, i - k)`. Wrapped (`i < k`): ranks `0 .. i` plus the top ranks
`i - k + N .. N - 1`, that is `ColPrefix(…, i + 1) + (ColSum(…) - ColPrefix(…, i - k + N))`.
`ColPrefix(…, n)` sums the ranks `0 .. n - 1`, peeling off the last one, and `ColSum` is
`ColPrefix(…, N)`. Both are ghost: specs and lemmas may use them, code may not. Your part is the
`decreases` clause (on the TODO line between `// END SPEC` and `{`) and a body with one recursive
call; the lemma carries `{:induction false}`, so Dafny does not make that call for you.

### Recursion that moves the start

**R1 · `decreases k`** changes the **goal list**: every recursive call must lower `k`, and only
`k`. With no `decreases`, a lemma's measure is all its parameters in order, compared
lexicographically. A call that moves `h` back from `0` to `n - 1` raises the first parameter that
changes, so termination fails, even though `k` goes down. `WindowPrefix`'s call moves `i` to
`Back(i, 1, N)` the same way (and `WindowSum` itself carries `decreases k` for that reason).
Placeholders: a dial of `n` hours, `Wraps(h, k, n)` = how many times a walk of `k` hours back from
`h` steps from hour 0 to hour `n - 1`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases k` | ✗ termination `R1_bound(Behind(h, 1, n), k - 1, n);` |

**R2 · two clauses `ensures A ==> P`, one per case,** change the **goal list** (each clause is
proved under its own case) and, at the recursive call, the **context**: both clauses are known at
the smaller arguments, so one case may lean on the other. A walk that has not reached hour 0
(`k <= h`) never wraps; one that has (`h < k`) wraps once. At `h == 0` the walk wraps now and
goes on from hour `n - 1` with `k - 1 <= n - 1` hours left, which do not wrap: the second clause
needs the first one at the call. `WindowPrefix` is the same: at rank `0` the window goes on from
rank `N - 1`, that rest has not wrapped, and one recursive call gives the wrapped clause at `i`
from the not-wrapped clause at the call. Placeholders: as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `ensures k <= h ==> Wraps(h, k, n) == 0` | ✗ postcondition `ensures h < k ==> Wraps(h, k, n) == 1` |

## Part 2 · `WindowIsColumn`

Statement: `WindowSum(data, N, c, i, N - 1) == ColSum(data, N, c)`. The window starts at rank `i`
and goes back round the ring: `i, i - 1, …, 0, N - 1, …, i + 1`, every rank once. The verifier
cannot prove it directly, since `WindowSum` unfolds one rank at a time; `WindowPrefix` at
`k = N - 1` turns it into prefix arithmetic.

### Range sums

**R3 · a range sum written as a difference of prefix sums**, `Upto(p, hi) - Upto(p, lo)`, changes
the **context**. One or two terms at the top unfold by themselves, and gluing two adjacent ranges
is plain linear arithmetic: no split lemma is needed. A range that has to be counted term by term
still needs an induction. That is why `WindowPrefix` is stated with prefix differences: its
induction step peels one rank off the top, and in `WindowIsColumn` the two prefixes at `i + 1`
cancel by arithmetic. Placeholders: points `p: seq<int>` on posts of a straight track,
`Upto(p, d) = p[0] + … + p[d - 1]`, and `0 <= lo <= m <= hi <= |p|`.

| Experiment | Verifier |
|---|---|
| probe `assert Upto(p, hi) - Upto(p, hi - 1) == p[hi - 1];` | ✓ known |
| probe `assert Upto(p, hi) - Upto(p, hi - 2) == p[hi - 2] + p[hi - 1];` | ✓ known |
| probe `assert (Upto(p, m) - Upto(p, lo)) + (Upto(p, hi) - Upto(p, m)) == Upto(p, hi) - Upto(p, lo);` | ✓ known |
| probe `assert Upto(p, hi) - Upto(p, 0) == Upto(p, hi);` | ✓ known |
| probe `assert Upto(p, hi) - Upto(p, lo) >= 0;` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** a lap of a circular track, all `|p|` posts from any start `h`, is the
whole track. `Lap(p, h, k)` goes forward, `h, Ahead(h, 1), …, Ahead(h, k)`. The helper splits by
case: the window stays below `|p|` (one range), or it wraps (the posts from `h` to the end, plus
the posts from 0). At `h == |p| - 1` the next post is 0 and the rest does not wrap, so the
wrapping clause leans on the other one. The full lap is one call at `k = |p| - 1`. The exercise's
window goes backward instead, so its ranges are `i - k .. i` (not wrapped) and `0 .. i` plus
`i - k + N .. N - 1` (wrapped).

| Experiment | Verifier |
|---|---|
| off W1 `decreases k` | ✗ termination `W1_window(p, Ahead(h, 1, \|p\|), k - 1);` |
| off W1 `ensures h + k < \|p\| ==> Lap(p, h, k) == Upto(p, h + k + 1) - Upto(p, h)` | ✗ postcondition `ensures \|p\| <= h + k ==> Lap(p, h, k) == Upto(p, \|p\|) - Upto(p, h) + Upto(p, h + k + 1 - \|p\|)` · ✗ postcondition `ensures Lap(p, h, \|p\| - 1) == Upto(p, \|p\|)` |
| off W1 `W1_window(p, Ahead(h, 1, \|p\|), k - 1);` | ✗ postcondition `ensures h + k < \|p\| ==> Lap(p, h, k) == Upto(p, h + k + 1) - Upto(p, h)` · ✗ postcondition `ensures \|p\| <= h + k ==> Lap(p, h, k) == Upto(p, \|p\|) - Upto(p, h) + Upto(p, h + k + 1 - \|p\|)` |
| off W1 `W1_window(p, h, \|p\| - 1);` | ✗ postcondition `ensures Lap(p, h, \|p\| - 1) == Upto(p, \|p\|)` |

Without the not-wrapped clause the full lap fails too: for `h == 0` the lap never wraps, so only
that clause speaks about it.

## Part 3 · `Gathered`

Statement (frozen): the all-gather invariant. If every node `i` of `buf` holds the column sum in
its chunk `Fwd(i, 1, N)` (what reduce-scatter leaves), then after `k` all-gather steps,
`AG(buf, N, k)`, that chunk still holds it, and so does every chunk `Back(i, t, N)` with `t < k`
(step `t` wrote it). It is shaped like the GIVEN `Reduced` and carries `{:induction false}`: the
recursive call at `k - 1` is yours. The induction step is two `forall` statements, one per
`ensures`, each with that `ensures` at `k` as its own `ensures`; inside them, asserts name chunks
of `AGStep`.

### Nested comprehensions

**R4 · in a nested comprehension, an `assert` that names the cell being written** changes the
**context**. A step function such as `Stamp` (or the exercise's `AGStep`) is
`seq(n, h => seq(n, c => if c == Behind(h, k, n) then … else b[h][c]))`. The inner condition is
evaluated only on terms already in the proof, and the verifier does not produce `Behind(h, k, n)`
for your `h` by itself: it cannot tell whether the cell you read was the one written. Asserting
that the cell you read differs from the written one puts the term in, and afterwards the cell is
known to be unchanged. The inequality itself is linear, so the assert needs no help. In
`Gathered` the written chunk is `Back(i, k - 1, N)`; the reduced chunk and the older gathered
chunks are not it. Placeholders: a table `b` of `n` seats with `n` slots each; round `k` writes
`k` into slot `Behind(h, k, n)` of every seat `h`.

| Experiment | Verifier |
|---|---|
| probe `assert Stamp(b, n, k)[h][Ahead(h, 1, n)] == b[h][Ahead(h, 1, n)];` | ✗ unknown |
| off R4 `assert Ahead(h, 1, n) != Behind(h, k, n);` | ✗ postcondition `ensures Stamp(b, n, k)[h][Ahead(h, 1, n)] == b[h][Ahead(h, 1, n)]` |

The worked combination for this part is W2 at the end of Part 4: an induction over rounds whose
step is a `forall` statement with R4 asserts inside. `Gathered` has one more twist: a step copies
its predecessor's cell, and in step 0 that cell is the predecessor's reduced chunk, which the
`requires` knows only as `Fwd(Back(i, 1, N), 1, N)`. Assert that it is `i`, the same way.

## Part 4 · `AllReduceCorrect`

Statement: `AllReduce(data, N)[i][c] == ColSum(data, N, c)` for every node `i` and chunk `c`,
where `AllReduce(data, N) = AG(RS(data, N, N - 1), N, N - 1)`. The GIVEN lemma `Reduced` (M217's
result) says what reduce-scatter leaves; `WindowIsColumn` turns its window sums into column sums,
which is `Gathered`'s `requires`; and the last step picks, for chunk `c`, the `ensures` of
`Gathered` that speaks about it.

### Handing a fact from one lemma to another

**R5 · `forall h | R(h) { L(h); }`** changes the **context**: a lemma about one `h` becomes a fact
about every `h`, `forall h :: R(h) ==> (L's ensures at h)`. That is how one lemma's result is
handed, for every position at once, to a lemma whose `requires` is a `forall`. In the exercise,
`WindowIsColumn` at every node `j` (chunk `Fwd(j, 1, N)`), together with `Reduced` at `N - 1`,
gives `Gathered`'s `requires` for `RS(data, N, N - 1)`. Placeholders: `Wraps` and the lemma
`R2_once` from R2.

| Experiment | Verifier |
|---|---|
| off R5 `R2_once(h, k, n);` | ✗ postcondition `ensures forall h :: 0 <= h < k ==> Wraps(h, k, n) == 1` |

### Computed indices

**R6 · an `assert` that a computed index equals your target** changes the **context**. A fact
`forall t :: … ==> P(Behind(h, t, n))` is used only at terms `Behind(h, t, n)` already in the
proof. For `P(x)` at a given hour `x`, name the offset that reaches `x`, `Behind(h, x, n)`, and
assert `Behind(h, Behind(h, x, n), n) == x`: the term is now in the proof, and it is `x`. In the
exercise, chunk `c` of node `i` is `Back(i, t, N)` for `t = Back(i, c, N)`. Placeholders: a
sequence `a` of length `n` with `a[Behind(h, t, n)] == 7` for every `t`.

| Experiment | Verifier |
|---|---|
| probe `assert a[x] == 7;` | ✗ unknown |
| off R6 `assert Behind(h, Behind(h, x, n), n) == x;` | ✗ postcondition `ensures a[x] == 7` |

### Worked combination

**W2 · R4 + R6 with an induction over rounds:** after `k` rounds of `Stamp`, seat `h`'s slot
`Behind(h, t)` holds `t` for every `t < k`. The induction step is a `forall` statement with that
`ensures` at `k`. The slot just stamped (`t == k - 1`) needs nothing; an older one must be shown
different from the slot round `k - 1` stamped (R4). After all `n` rounds, slot `x` of seat `h` was
stamped in round `Behind(h, x)`, and R6 names that round. `Gathered`'s step is the first half,
and the end of `AllReduceCorrect` is the second.

| Experiment | Verifier |
|---|---|
| off W2 `assert Behind(h, t, n) != Behind(h, k - 1, n);` | ✗ forall postcondition `ensures Stamps(b, n, k)[h][Behind(h, t, n)] == t` |
| off W2 `W2_stamped(b, n, n);` | ✗ postcondition `ensures Stamps(b, n, n)[h][x] == Behind(h, x, n)` |
| probe `assert Stamps(b, n, n)[h][x] == Behind(h, x, n);` | ✗ unknown |
| off W2 `assert Behind(h, Behind(h, x, n), n) == x;` | ✗ postcondition `ensures Stamps(b, n, n)[h][x] == Behind(h, x, n)` |

## Traps

- **The `decreases` clause goes on the TODO line**, between `// END SPEC` and `WindowPrefix`'s
  `{`. The default measure fails there: the recursive call moves `i` from `0` up to `N - 1`
  (R1).
- **`{:induction false}` is part of the frozen statements.** Without it, Dafny's automatic
  induction would supply the recursive calls of `WindowPrefix` and `Gathered` by itself (both
  would verify with no call, `WindowPrefix` even with an empty body). With it, the call is yours.
- **One recursive call proves both clauses of `WindowPrefix`.** At `i == 0` the rest of the
  window starts at `N - 1` and has not wrapped, so the wrapped clause at `i` comes from the
  not-wrapped clause at the call (R2). Nothing else is needed: each prefix difference loses its
  top rank by one unfolding (R3).
- **The full window needs the helper.** An empty `WindowIsColumn`, or one full of asserts about
  `k = N - 1`, fails: `WindowSum` unfolds one rank at a time. Call `WindowPrefix` at `N - 1`; for
  `i < N - 1` the two prefixes at `i + 1` cancel by arithmetic.
- **A cell of a nested comprehension needs its index named.** "`Fwd(i, 1, N)` is not the chunk
  step `k - 1` wrote" is true and linear, but until you assert it the verifier does not know which
  branch of `AGStep`'s `if` applies (R4). The same holds for the older gathered chunks.
- **Step 0 copies the reduced chunk.** In all-gather step 0 node `i` copies chunk `i` from node
  `Back(i, 1, N)`. The `requires` speaks about that chunk only as `Fwd(Back(i, 1, N), 1, N)`:
  assert that it is `i`. This assert is true for every `t`, so it needs no `if`.
- **`Gathered`'s first `ensures` is for the end.** Its second `ensures` alone is inductive, but
  `AllReduceCorrect` needs the first: for `t = N - 1`, chunk `Back(i, t, N)` is `Fwd(i, 1, N)`,
  which no all-gather step wrote.
- **Name chunk `c`.** `Gathered`'s second `ensures` speaks about chunks `Back(i, t, N)`. Without
  `assert Back(i, Back(i, c, N), N) == c;` it is never used at chunk `c` (R6).
- **Indices use `Fwd`/`Back`, never `%` by `N`.** Every ring index fact here is linear, and the
  verifier proves the ones it needs (`Back(j, N - 1, N) == Fwd(j, 1, N)`, the inequalities) by
  itself once the terms are in the proof.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: for an induction, usually a missing recursive call; for a comprehension, a term it
  never produced.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursion that moves `i` and lowers `k` | `decreases k` on the TODO line | R1 |
| induction on the window length | `if k > 0 { WindowPrefix(data, N, c, Back(i, 1, N), k - 1); }` | R1, R2 |
| the ranks `lo .. hi - 1` of a column | `ColPrefix(data, N, c, hi) - ColPrefix(data, N, c, lo)` | R3 |
| the full window | one call of `WindowPrefix` at `k = N - 1` | W1 |
| induction on the all-gather step count | `if k > 0 { Gathered(data, buf, N, k - 1); … }` | W2 |
| a fact for every node and offset, inside an induction step | `forall i, t \| … ensures Q(i, t) { … }` | W2 |
| a cell a step did not write | `assert Fwd(i, 1, N) != Back(i, k - 1, N);` | R4 |
| a cell under another name | `assert Fwd(Back(i, 1, N), 1, N) == i;` | R4, W2 |
| a lemma's result at every node | `forall j \| 0 <= j < N { L(…, j); }` | R5 |
| use `forall t :: … P(Back(i, t, N))` at chunk `c` | `assert Back(i, Back(i, c, N), N) == c;` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
