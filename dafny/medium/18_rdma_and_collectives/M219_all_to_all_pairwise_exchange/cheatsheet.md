# M219 · All-to-all by pairwise exchange: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `for` loops with invariants,
1-D arrays, `forall` and `exists`, recursive functions. **New here:** witnesses for an `exists`
inside a `forall` statement, a ghost predicate that wraps an `exists`, a helper lemma about every
step count whose statement is indexed by a ring distance, 2-D arrays (`array2`,
`new int[m, n]((r, c) => e)`, `Length0`/`Length1`), nested loops that write an array and follow
a recursive spec function step by step, and wrap-around index helpers written with one `if`.

**The domain in one paragraph.** All-to-all is the collective in which every one of N nodes has a
separate block of data for every other node: `inp[i, j]` is node i's block for node j, and at the
end node j must hold `inp[i, j]` from every i. In a mixture-of-experts layer with expert
parallelism, the blocks are the tokens routed to the experts that live on node j. The pairwise
(or shifted) exchange schedule runs N steps; in step s node i sends to node `i + s` (wrapped round
the ring), so it also receives from node `i - s`. Each step is a permutation of the nodes, a
perfect matching between senders and receivers (not pairwise swaps): every node sends exactly one
block and receives exactly one, so no receiver is hit by two senders at once (*incast*, which
congests the receiver's link). Step 0 is the local copy. `Held(inp, j, i, s, N)` is the frozen
model of the schedule: what node j's slot for node i holds after steps `0 .. s - 1`. After fewer
than N steps some slots are still empty, which is the state an expert sees when it starts
computing on the blocks that have arrived while the exchange goes on.

The transport is InfiniBand RC (Reliable Connected), which is reliable and in order, so the model
has no loss, duplication or reordering. Each transfer is an RDMA WRITE: a one-sided write into the
receiver's *memory region* (a buffer registered with its network card), which needs no receive
posted and no work by the receiver's CPU. A queue pair (QP) is the pair of send and receive queues
of one connection. Its state machine has states RESET, INIT, RTR (Ready To Receive), RTS (Ready To
Send) and ERR (error), with SQD and SQE (Send Queue Drained, Send Queue Error) omitted. ModifyQP,
the verb that moves a QP between states, has the seven edges RESET->INIT, INIT->INIT, INIT->RTR,
RTR->RTS, RTS->RTS, any->RESET and any->ERR. PostSend is legal only in RTS, PostRecv in INIT, RTR
or RTS. The model assumes every QP has reached RTS and does not model the state machine. It also
leaves out requests posted in ERR (they are *flushed*: they complete with an error and do nothing),
memory windows (a finer-grained grant on top of a memory region), zero-length requests, and
timing.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M219` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures`) | what is known at the end does not imply that `ensures` | in `StepIsPermutation`: the `forall` statement with a witness (R1); in `Delivers`: the helper about every step count (R2); in `AllToAll`: the loop invariants (R4, W1) |
| possible violation of postcondition of forall statement (+ related location: the `exists` in `Receives`) | the body of the `forall` statement did not give its `ensures` for an arbitrary `j` | name the witness with an `assert` (R1), or call the helper lemma there (R2) |
| this invariant could not be proved to be maintained by the loop, on the **outer** invariant | after the node loop, the outer invariant at `s + 1` does not follow | the inner invariant for the senders already done in step `s` (R4, W1) |
| this invariant could not be proved to be maintained by the loop, on an **inner** invariant | the node loop forgot the cells it does not write in this pass | the other inner invariant: the senders not yet done are still at `s` (W1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | for the outer invariant: `out` must start at 0, `Held` after 0 steps (R3); for an inner one: at `i = 0` it must say what the outer invariant says |
| out-parameter 'out', which is subject to definite-assignment rules, might be uninitialized | the method never assigns `out` | allocate it (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `StepIsPermutation`

Statement: for a fixed step `s`, the map `i |-> Fwd(i, s, N)` is one-to-one (two senders never
have the same receiver) and onto (every node `j` has a sender: `Receives(j, s, N)`). `Receives` is a
`ghost predicate` whose body is `exists i :: 0 <= i < N && Fwd(i, s, N) == j`. Written inline, the
`exists` itself has a trigger (`Fwd(i, s, N)`), but the enclosing `forall j` of the `ensures` would
have none, which is a warning and so an error here. Wrapped in `Receives`, the `forall j` has the
trigger `Receives(j, s, N)`.

### Witnesses

**R1 · `assert P(t);` before an `exists` goal** changes the **context**. The verifier never invents
the value of an `exists`; it tries only terms already in the proof. Asserting the body at a concrete
term puts that term in, and the `exists` follows. In a `forall h | R(h) ensures Q(h) { … }`
statement the body runs for an arbitrary `h`, and afterwards `forall h :: R(h) ==> Q(h)` is known,
which is the lemma's `ensures`. One-to-one needs no help, because `Ahead` is linear (one `if`).
Placeholders: the dial `Ahead`/`Behind`, the ghost predicate `Reached(h, k, n)` (some hour `g` lands
on `h` after moving `k` forward), the witness `Behind(h, k, n)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall g1, g2 :: 0 <= g1 < n && 0 <= g2 < n && Ahead(g1, k, n) == Ahead(g2, k, n) ==> g1 == g2;` | ✓ known |
| probe `assert Reached(h, k, n);` | ✗ unknown |
| off R1 `assert Ahead(Behind(h, k, n), k, n) == h;` | ✗ forall postcondition `ensures Reached(h, k, n)` |

## Part 2 · `Delivers`

Statement: after all `N` steps every slot is filled, `Held(inp, j, i, N, N) == inp[i, j]`, so node
`j` holds every node's block for it. `Held(inp, j, i, s, N)` is 0 when `s == 0`; otherwise it is
`inp[i, j]` if step `s - 1` sends from `i` to `j` (`Fwd(i, s - 1, N) == j`), and
`Held(inp, j, i, s - 1, N)` if it does not.

### A helper about every step count

**R2 · a helper lemma about every step count, indexed by a distance** changes the **goal**. A
statement about the last step only is not provable: the verifier unfolds a recursive function one
step at a time, so from `Lit(h, p, n, n)` it gets only `Lit(h, p, n - 1, n)`, about which it knows
nothing. The helper states what holds after `k` steps for every `k`. The cells done after `k`
passes are not a prefix `0 .. k - 1` but the cells whose distance from the start is below `k`:
`Lit(h, p, k, n) == if Behind(p, h, n) < k then 1 else 0`. Dafny proves a helper like this by
induction on `k` by itself (*automatic induction*: it assumes the lemma at `k - 1`), so its body
stays empty. The last step is then the helper at `k = n`, where every distance is below `n`. In the
exercise the distance from sender `i` to receiver `j` is `Back(j, i, N)`, the step in which `i`
sends to `j`. Placeholders: the lamp sweep `Lit(h, p, k, n)` (hour `p` after `k` passes of a lamp
that starts at hour `h`: 1 once lit, 0 before), `Behind(p, h, n)` (how far `p` is ahead of `h`).

| Experiment | Verifier |
|---|---|
| probe `assert Lit(h, p, n - 1, n) == 1 \|\| Ahead(h, n - 1, n) == p;` | ✗ unknown |
| probe `assert Behind(p, h, n) < n;` | ✓ known |
| off R2 `R2_litAfter(n, h, p, n);` | ✗ postcondition `ensures Lit(h, p, n, n) == 1` |

## Part 3 · `AllToAll`

Statement: allocate a fresh `N x N` array2 `out`, run the first `steps` steps with the node loop
inside the step loop, in step `s` writing `out[Fwd(i, s, N), i] := inp[i, Fwd(i, s, N)]`, and prove
`out[j, i] == Held(inp, j, i, steps, N)` for all `i, j < N`. Writing `out` never changes `inp`,
because `out` is fresh.

### The 2-D result array

**R3 · `b := new int[m, n]((r, c) => e)`** changes the **context**: afterwards `b.Length0 == m`
(rows), `b.Length1 == n` (columns), `fresh(b)`, so `b != a` for every array the method was given,
and `b[r, c] == e` for every cell. A cell is `b[r, c]`, with index 0 below `Length0` and index 1
below `Length1`. A plain `b := new int[m, n];` gives the lengths and freshness, but the verifier
knows nothing about the cells. Placeholders: `a: array2<int>`, `m n: nat`, the value `7`.

| Experiment | Verifier |
|---|---|
| probe `assert b.Length0 == m && b.Length1 == n;` | ✓ known |
| probe `assert b != a;` | ✓ known |
| probe `b := new int[m, n];` | ✗ postcondition `ensures forall r, c :: 0 <= r < m && 0 <= c < n ==> b[r, c] == 7` |

### Nested loops

**R4 · nested `for` loops that write an array** change the **goal list** of the inner loop. The
inner loop writes `b`, so at its head every cell of `b` is forgotten. What the outer invariant says
about finished rows must be restated as an inner invariant, and a second inner invariant says
which cells of the current row are done. After the inner loop, the two together give the outer
invariant one row further. Placeholders: `b: array2<int>`, `b[r, c] == r - c`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == r' - c` | ✗ postcondition `ensures forall r, c :: 0 <= r < m && 0 <= c < n ==> b[r, c] == r - c` · ✗ invariant on entry `invariant forall r', c' :: 0 <= r' < r && 0 <= c' < n ==> b[r', c'] == r' - c'` |
| off R4 `invariant forall r', c' :: 0 <= r' < r && 0 <= c' < n ==> b[r', c'] == r' - c'` | ✗ invariant maintained `invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == r' - c` |
| off R4 `invariant forall c' :: 0 <= c' < c ==> b[r, c'] == r - c'` | ✗ invariant maintained `invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == r' - c` |

The last two rows are the point: whichever inner invariant is missing, the error is reported on
the **outer** invariant, the one the inner loop failed to rebuild.

### Worked combination

**W1 · R3 + R4: loops that follow a recursive spec function.** A table is painted pass by pass:
pass `t` paints, in every row `r`, the cell `t` hours ahead of `r` with `t + 1`, and
`Painted(r, c, k, n)` is cell `(r, c)` after passes `0 .. k - 1`. The table starts at 0, which is
`Painted` after 0 passes (R3). The outer invariant says the table *is* `Painted` after `k` passes,
for every cell. The row loop writes the table, so it restates that (R4), split by row: the rows
`r' < r` have had pass `k` (`Painted` after `k + 1` passes), the rows `r' >= r` have not (after
`k`). For the write the verifier unfolds `Painted(…, k + 1, n)` one pass by itself, so no lemma is
needed. The exercise has the same shape with senders for rows and `Held` for `Painted`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall r, c :: 0 <= r < n && 0 <= c < n ==> b[r, c] == Painted(r, c, k, n)` | ✗ postcondition `ensures forall r, c :: 0 <= r < n && 0 <= c < n ==> b[r, c] == Painted(r, c, n, n)` · ✗ invariant on entry `invariant forall r', c :: r <= r' < n && 0 <= c < n ==> b[r', c] == Painted(r', c, k, n)` |
| off W1 `invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == Painted(r', c, k + 1, n)` | ✗ invariant maintained `invariant forall r, c :: 0 <= r < n && 0 <= c < n ==> b[r, c] == Painted(r, c, k, n)` |
| off W1 `invariant forall r', c :: r <= r' < n && 0 <= c < n ==> b[r', c] == Painted(r', c, k, n)` | ✗ invariant maintained `invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == Painted(r', c, k + 1, n)` |

## Traps

- **The verifier never invents a witness.** `StepIsPermutation`'s onto clause fails with an empty
  body, and a `forall j` statement with an empty body fails with "possible violation of
  postcondition of forall statement". One `assert` that the sender `Back(j, s, N)` sends to `j`
  fixes it (R1).
- **An inline `exists` under a `forall` leaves the `forall` without a trigger.** Written as
  `ensures forall j :: 0 <= j < N ==> exists i :: 0 <= i < N && Fwd(i, s, N) == j`, Dafny warns
  "Could not find a trigger for this quantifier" on the `forall j` (the `exists` has the trigger
  `Fwd(i, s, N)`; the `forall j` has none), and warnings are errors here. That is why the spec wraps
  the `exists` in the ghost predicate `Receives`.
- **`Delivers` is about the last step only.** Its empty body fails, and so does any proof that
  only unfolds `Held`: the step count must become a variable in a helper lemma (R2).
- **The direction of the distance.** The step in which `i` sends to `j` is `Back(j, i, N)` (`j - i`
  wrapped). `Back(i, j, N)` is the step in which `j` sends to `i`; with it the helper fails. So does
  `<= s` for `< s`: after `s` steps the slots filled are those of steps `0 .. s - 1`.
- **The other helper shape needs a witness.** Indexed by step instead of distance
  (`forall t :: 0 <= t < s && Fwd(i, t, N) == j ==> Held(inp, j, i, s, N) == inp[i, j]`), the
  helper is also proved by itself, but then `Delivers`' `forall` statement fails: the verifier does
  not find the step `t` with `Fwd(i, t, N) == j`. `assert Fwd(i, Back(j, i, N), N) == j;` after the
  call (R1) closes it. The distance form needs nothing more.
- **A plain `new int[N, N]` is not `Held` after 0 steps.** Its cells are unknown, so the outer
  invariant fails "on entry". Start every cell at 0 with `new int[N, N]((_, _) => 0)` (R3).
- **The inner loop forgets every cell of `out`** (R4). Each of the two inner invariants is needed:
  without the one for senders done, the error is on the outer invariant; without the one for
  senders not yet done, it is on the other inner invariant.
- **The loop order is on the card, not in the spec.** The spec sees only what `out` holds at the
  end. A transpose (`out[j, i] := inp[i, j]` for every pair, by loops, by an aggregate
  `forall i, j | … { out[j, i] := inp[i, j]; }` or by an initializer lambda) fails when
  `steps < N`, because those slots must still be 0. But a loop-free aggregate `forall` (or an
  initializer lambda) that writes the closed form `if Back(j, i, N) < steps then inp[i, j] else 0`,
  followed by a `forall` statement that calls your helper, verifies: it uses the same ring-distance
  fact, but it is not the pairwise-exchange schedule. Write the step loop outside and the node loop
  inside.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `forall x :: R(x) ==> exists y :: P(x, y)` | `forall x \| R(x) ensures Q(x) { assert P(x, t); }` with `Q` a ghost predicate holding the `exists` | R1 |
| a one-to-one fact about a wrap-around helper | nothing: one `if`, linear, proved by itself | R1 |
| a fact about the last step of a recursive model | a helper lemma for every step count `k`, called at the last one | R2 |
| cells done "in order of distance" | `ensures F(…, k) == if Dist(p) < k then … else …` | R2 |
| ring distance from `i` to `j` (the step in which `i` sends to `j`) | `Back(j, i, N)` | R2 |
| a new `m x n` 2-D array with known cells | `b := new int[m, n]((r, c) => e);` (then `b.Length0 == m`, `b.Length1 == n`, `fresh(b)`, `b[r, c] == e`) | R3 |
| nested loops writing one array | restate the outer invariant inside, plus an invariant for the current row or step | R4 |
| loops that follow a recursive model `F(…, k)` | outer `b == F(k)` everywhere; inner: rows done at `k + 1`, the rest at `k` | W1 |
| receiver and sender in step `s` | `Fwd(i, s, N)` and `Back(j, s, N)` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
