# H083 · Go-Back-N with 3-bit sequence numbers: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices, `%`, `exists` and `forall`. From this topic: a protocol as a
ghost state machine (`Init`, named steps, `Next`) and the obligations of an inductive invariant
(M138, M127), splitting `Next` with `if … { } else if exists … { var … :| … }` (M127's R3), and
`InvAt`, the induction along a behavior (E108).
**New here:** designing the invariant yourself over two lossy FIFO channels, per-message facts
written by index, a fact about pairs of messages (the channel's order), window arguments for
numbers taken modulo a constant, ghost constructor fields, and one lemma per step.

The model in short. Packets are numbered `0, 1, 2, …` without bound, but the wire carries only
`k % N` with `N = 8` (3 bits). `base` is the oldest unacknowledged number, and the window is
`W = 7`: only numbers below `base + W` are ever sent. `nxt` is the next number to send and goes
back to `base` on a timeout;
`hi` is one above the highest number ever sent and never goes back. The receiver's `out` is what
it has delivered, so `|out|` is the number it expects next. A data message `D(w, v, k)` and an ack
`A(w, a)` carry their true number (`k`, `a`) as a **ghost** field: no step reads it, it is there
so that the invariant can say what the wire number stands for. The channels are **LossyFifo**:
`dc` (data) and `ac` (acks) are sequences, sending appends, receiving takes the head, and
`DropAt` loses any one element. They never reorder, which is what makes 3 bits enough.
**Safety:** `out <= input` (out is a prefix of input) and `base <= |out|` (acked implies
delivered).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the `ensures` that failed. Every row is a result the verifier really
gives on `guide.dfy`; `tools/guide_sync.py dafny H083` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in a step lemma, + related location at one conjunct of `Inv` (or at a half of `Safety`) | that step breaks that conjunct in the next state, as far as the verifier can tell | a role missing from `Inv`; the SKELETON's checkpoints say which role each report points to |
| a postcondition could not be proved, in `AcceptIsNext` or `AckIsTrue` | `Inv` does not put the message's ghost number in a window of fewer than `N` numbers | the missing bound (R3, R4): one from below and one from above, fewer than `N` apart |
| index out of range, inside `Inv` or a predicate it uses | `s.input[m.k]` (or similar) where `m.k < \|s.input\|` is not known | the bound as a conjunct *before* the indexing one |
| Verification out of resource (InvNext) | the six steps in one proof are too much for the resource limit | split `Next` and call one lemma per step |
| a precondition for this call could not be proved (related location: `Inv` in the callee's `requires`) | `Inv` of the argument is not known at that call | establish it first (the recursive `InvAt` call before the `InvNext` call) |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` | call the lemmas that give it at `k` (W2) |

---

## Part 1 · `Inv`

Statement: none; `Inv(s)` is yours (a hole with body `true // TODO`). It must hold at `Init`
(Part 2), make the two decoding facts true (Parts 3 and 4), be kept by every step (Part 5), and
give Safety (Part 6). Its roles are named in its comment: Safety itself, the order of the
sender's counters, the sender's window, the receiver against the sender, what each data message
says, the order of `dc`, what each ack says, and the order of `ac`. Working out the formula for
each role is the problem.

Safety alone is not inductive: from a safe state, `RecvData` can deliver a message whose payload
Safety knows nothing about, and `RecvAck` can move `base` to a number Safety knows nothing about.
So `Inv` has to talk about every message in flight.

### Per-message facts

**R1 · a per-element fact by index, `forall i :: 0 <= i < |q| ==> P(q[i])`,** changes the
**context** for every queue built from `q`: with the head removed (`q[1..]`), one element dropped
(`q[..j] + q[j + 1..]`) or one appended (`q + [x]`), the fact is known with no step. Written by
membership, `forall x :: x in q ==> P(x)`, it gives none of the three. In the guide the
membership `requires` stays when the step is off, and all three `ensures` fail. Placeholders:
`q: seq<int>`, `AllPos(q)` (every element positive, by index).

| Experiment | Verifier |
|---|---|
| off R1 `requires AllPos(q)` | ✗ postcondition `ensures AllPos(q[1..])` · ✗ postcondition `ensures AllPos(q[..j] + q[j + 1..])` · ✗ postcondition `ensures AllPos(q + [5])` |

### A fact about pairs

**R2 · a pairwise fact, `forall a, b :: 0 <= a < b < |q| ==> q[a] <= q[b]`,** changes the
**context** when the head is taken: every element behind `q[0]` is then known to be at least
`q[0]`, a bound that names the head. No fact about single elements gives that. The pairwise fact
survives removing the head, and dropping any element. Placeholders: `Sorted(q)` (the pairwise
fact), `Floor(lo, q)` (every element at least `lo`).

| Experiment | Verifier |
|---|---|
| off R2 `requires Sorted(q)` | ✗ postcondition `ensures Floor(q[0], q[1..])` · ✗ postcondition `ensures Sorted(q[1..])` |

### Worked combination

**W1 · R1 + R2:** a queue with a moving floor. `QInv(lo, q)` is `Floor(lo, q)` (by index) and
`Sorted(q)`. Pop makes the old head the new floor, Drop loses any element, Push appends an element
at least as big as the others and the floor. Without `Sorted`, Drop and Push still keep `QInv`,
but Pop does not: the floor moves up to `q[0]` and nothing says the rest is at least `q[0]`.

| Experiment | Verifier |
|---|---|
| off W1 `&& Sorted(q)` | ✗ postcondition `ensures QInv(q[0], q[1..])` |

The exercise has two moving bounds of this kind: one in `dc`, which moves when the receiver
takes its head, and one in `ac`, which moves when the sender takes its head. The guide's queue is
sorted; a channel that is not (`dc`, after a retransmission) needs a weaker pairwise fact, and
choosing it is part of designing `Inv`. One order that works: write the per-message lower bound
first, then ask what the pairwise fact must say so that, once the head leaves, the message behind
it meets that lower bound for the new floor.

## Part 2 · `InvInit`

Statement: `Init(s)` gives `Inv(s)`. In the start state both channels are empty and every counter
is 0, so every conjunct of a sensible `Inv` holds by itself: once `Inv` is right, the body is empty.
With `Inv` still `true` it verifies already, which proves nothing yet.

## Part 3 · `AcceptIsNext`

Statement: if the head of `dc` carries the wire number the receiver expects (`|out| % N`), its
ghost number is `|out|`. This is why the receiver may trust 3 bits. No step lemma has to call it
(the verifier redoes this arithmetic inside the RecvData step), but it is the cleanest test that
`Inv` has the data window: when it fails, a bound on the head's number is missing.

**R3 · `%` with a constant modulus** changes the **goal list**: nothing to write, but only inside
a window. Two times fewer than `K` hours apart with the same reading on a 12-hour clock are the
same time. The verifier proves it with no step once both window bounds are in the context. Without
the lower bound, the time could be `now - 12`. The `Stamp`'s true time `t` is a ghost field, as the
exercise's `k` and `a` are. Placeholders: `K = 12`, `x: Stamp` (reading `r`, ghost time `t`),
`now: int`.

| Experiment | Verifier |
|---|---|
| off R3 `requires now - K < x.t` | ✗ postcondition `ensures x.t == now` |
| probe `assert x.t % K == now % K;` | ✓ known |

The probe: equal readings are known either way. The window turns them into equal times. In the
exercise, `Inv` has to give the head's ghost number one bound below `|out|` and one above it,
fewer than `N` numbers apart.

## Part 4 · `AckIsTrue`

Statement: the head ack decodes to the number it was sent for:
`base + (w - base) % N == a`. The same test as Part 3, for acks.

**R4 · decoding from a lower bound,** `lo + (r - lo) % K`, changes the **goal list**: nothing to
write, but only inside a window. `%` is Euclidean, so `(r - lo) % K` is in `0 .. K - 1` even when
`r < lo`, and the decoded value is always in `lo .. lo + K - 1`. It is the true time only when the
true time lies there too. Placeholders: `lo: int`, `x: Stamp`.

| Experiment | Verifier |
|---|---|
| off R4 `requires x.t < lo + K` | ✗ postcondition `ensures lo + (x.r - lo) % K == x.t` |
| probe `assert 0 <= (x.r - lo) % K < K;` | ✓ known |

**R5 · a modulus that is a variable** is out of reach: the same fact as R3 with `m` for `K` runs
out of resource. So keep the modulus the constant `N`; a general helper "for any modulus m" will
not verify. Placeholders: `a b m: int`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert a == b;` | ✗ out of resource `R5_any_modulus(a: int, b: int, m: int)` |

## Part 5 · `InvNext`

Statement: one step keeps `Inv`. An empty body runs out of resource, and so does a split of
`Next` whose branches call nothing: the six steps together are too much for one proof. Split
`Next` as in M127's R3 (one `if` per step, `var j: nat :| …` for the two drops) and write one
lemma per step, with `requires Inv(s)` and that step, and `ensures Inv(s')`. Call each in its
branch. Once `Inv` is right, every step lemma's body is empty, so the time goes into `Inv`: when a
step lemma fails, its related location names the conjunct that step breaks, and the SKELETON's
checkpoints say which missing role causes which report. Use them backwards: a failure at the
RecvData step pointing at `out <= input` means the delivered payload is not known to be
`input[|out|]`, so ask what would make the head's number equal `|out|` (Part 3).

## Part 6 · `InvSafe`

Statement: `Inv(s)` gives `Safety(s)`. With Safety as a conjunct of `Inv`, the body is empty.

## Part 7 · `TraceSafe`

Statement (frozen): every state of every trace is safe. `TraceSafe` carries `{:induction
false}`, which turns off Dafny's automatic induction; the induction is a lemma you write.

**R6 · `{:induction false}` with a recursive call** `R6_at(t, k - 1);` changes the **context**:
the lemma's `ensures` at `k - 1` becomes known (the induction hypothesis), and with
`GNext(t[k - 1], t[k])` from the trace (the probe) it gives the `ensures` at `k`. Placeholders: a
counter machine `G(x)` that starts at 0 and moves by 2; `GTrace(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert GNext(t[k - 1], t[k]);` | ✓ known |
| off R6 `R6_at(t, k - 1);` | ✗ postcondition `ensures t[k].x % 2 == 0` |

Your `InvAt(t, k)` is the same shape: at `k == 0` call `InvInit`, otherwise the recursive call at
`k - 1` and then `InvNext` on the last step.

**W2 · R6 + a forall statement:** `forall k | 0 <= k < |t| ensures P(k) { … }` proves `P(k)` for
an arbitrary `k` (here by R6 at `k`), and afterwards the whole `forall k` is known. That is
`TraceSafe`'s body, with `InvAt` and `InvSafe` inside.

| Experiment | Verifier |
|---|---|
| off W2 `R6_at(t, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures t[k].x % 2 == 0 {` |

## Traps

- **Membership form.** `forall m :: m in s.dc ==> P(m)` looks the same as the index form, but it
  is not kept by `s.dc[1..]`, `s.dc + [m]` or a drop (R1). With the per-data facts written that
  way, a working proof gets six errors (SKELETON checkpoints).
- **Safety is not inductive.** `Inv := Safety` fails at both decoding milestones and at the
  RecvData and RecvAck steps.
- **`dc` is not sorted.** After a Timeout, Send appends a number below some already in `dc`, so
  R2's sorted fact is too strong for `dc`: written that way, the Send step fails at it (SKELETON
  checkpoints).
- **The window must be smaller than the number space.** With `W = 8` and `N = 8` (try it in a
  copy; the constants are frozen) both decodings fail: `base .. base + 8` holds two numbers with
  the same wire number. GBN needs `W <= N - 1`.
- **FIFO is what makes 3 bits enough.** The order-of-`dc` conjunct is a fact only a FIFO channel
  gives. Over a SetNetwork, which may hand back any old message, a stale copy of packet 0 can
  arrive when the receiver expects packet 8, with the same wire number 0, and be delivered in its
  place. Without that conjunct the RecvData step fails (SKELETON checkpoints). M140 shows the same
  failure for the alternating-bit protocol. With unbounded numbers on the wire the receiver's
  check would be exact, and no window or order fact would be needed.
- **`{:induction false}` on `TraceSafe`.** The attribute turns off Dafny's own induction, so the
  stub's empty body fails, and the induction along the trace is your `InvAt` (R6).
- **Index before value.** Inside `Inv`, `s.input[m.k]` needs `m.k < |s.input|` in an earlier
  conjunct, or the predicate itself is rejected with "index out of range".
- **Out of resource is not false.** `InvNext` with an empty body runs out of resource even with a
  perfect `Inv`. Split it into one lemma per step (Part 5). A helper over a variable modulus runs
  out of resource too (R5): keep `N`.
- **Ghost fields are for the proof.** `k` and `a` exist only for the verifier. The steps read the
  wire numbers, and your `Inv` ties each wire number to its ghost number.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** The verifier did not find a proof with what it
  knows; look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every element of a channel | `forall i :: 0 <= i < \|q\| ==> P(q[i])`, not `x in q ==> P(x)` | R1 |
| a bound that moves when the head is taken | a pairwise fact, `forall a, b :: 0 <= a < b < \|q\| ==> q[a] <= q[b]` | R2, W1 |
| same reading means same value | both window bounds: `now - K < x.t` and `x.t < now + K` | R3 |
| decode a reading from a lower bound `lo` | `lo + (x.r - lo) % K`, right when `lo <= x.t < lo + K` | R4 |
| a fact about `%` | a constant modulus; a variable one runs out of resource | R5 |
| a value the steps never read | a ghost constructor field, `datatype Stamp = Stamp(r: int, ghost t: int)` | R3 |
| a fact at every index of a trace | `lemma {:induction false} R6_at(t, k)` with `R6_at(t, k - 1);` | R6 |
| from "at k" to "for all k" | `forall k \| 0 <= k < \|t\| ensures P(k) { R6_at(t, k); }` | W2 |
| one step keeps `Inv`, too big for one proof | split `Next`, one lemma per step | Part 5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
