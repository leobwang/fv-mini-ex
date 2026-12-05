# H124 · RC transport with 24-bit PSNs over a lossy fabric: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices, multisets, `%`, `exists` and `forall`. From earlier problems:
E130's `Classify24` (24-bit PSN classification), a protocol as `Init`, a `Step` datatype,
`NextStep` and `Next`, naming the step with `var st :| NextStep(s, s', st); match st` (M211),
sequence extensionality (M020's R3), and from H083 one lemma per step and `InvAt`, the induction
along a trace.
**New here:** designing the invariant yourself over two multiset channels that lose, duplicate
and reorder; ghost true counters refined by 24-bit registers; a packet-lifetime bound that keeps
every packet's true PSN in a window; window arguments for `%` by the literal 2^24, stated as lemmas
over plain ints and called with the packet's fields; handing a step lemma its arithmetic as calls.

The model in short. Message `k` has the true PSN `k`, an unbounded count, but the wire carries
only `k % PSN_MOD` with `PSN_MOD = 2^24`. The requester keeps the 24-bit registers `una24` (oldest
unacknowledged PSN) and `nxt24` (next new PSN); the responder keeps `e24` (the ePSN, expected
PSN) and `delivered`. Their true values `una`, `nxt`, `E` are **ghost** fields, and so is the
true PSN `t` in every packet: the receiving steps `Respond` and `AckIn` read only 24-bit fields and
payloads, and your `Inv` ties each 24-bit field to its true value. The channels `data` and `acks`
are multisets (**channel model (a)**): a packet can be lost (`DropData`, `DropAck`), copied
(`DupData`, `DupAck`) or arrive in any order. The window `WINDOW = 2^22` limits `nxt - una`, and
**FabricLifetime** says no packet is still in flight once `LIFETIME = 2^22` newer PSNs have been
sent; Transmit waits for it. **Safe:** `delivered == sent[..E]` (in order, exactly once),
`una <= E` (acknowledged implies delivered) and `e24 == E % PSN_MOD`.

How this differs from H083 (Go-Back-N with 3-bit numbers): there the channels were FIFO, and the
order of the channel kept old copies from being mistaken for new ones. Here the fabric reorders,
so an old copy can turn up at any time; what keeps it from aliasing a new PSN is that it cannot be
older than `LIFETIME`, together with `Classify24`'s half-space rule.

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
gives on `guide.dfy`; `tools/guide_sync.py dafny H124` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in a step lemma, + related location at one conjunct of `Inv` (or one line of `Safe`) | that step breaks that conjunct in the next state, as far as the verifier can tell | a role missing from `Inv`; the SKELETON's checkpoints say which role each report points to |
| a precondition for this call could not be proved, at the call of your window or distance lemma | `Inv` does not put the packet's true PSN inside the window that lemma needs | the missing bound in the per-packet conjunct: one from below and one from above |
| a postcondition could not be proved, in `DataClassify` or `AckDecode` | the same, when the milestone has no lemma call yet | the window bounds, then the call (R2, R3) |
| Verification out of resource (a step lemma) | with a right `Inv`, the step's arithmetic is too much to find inside the whole state | hand it the arithmetic as calls: `DataClassify`, `AckDecode`, `ModAdd` (R4) |
| Verification out of resource (InvNext) | all eight steps in one proof are too much | one lemma per step label, each called in its case |
| index out of range, inside `Inv` or a predicate it uses | `s.sent[p.t]` where `p.t < \|s.sent\|` is not known | the bound as a conjunct *before* the indexing one |
| a precondition for this call could not be proved (related location: `Inv` in the callee's `requires`) | `Inv` of the argument is not known at that call | establish it first (the recursive `InvAt` call before the `InvNext` call) |
| possible violation of postcondition of forall statement | the body of the `forall` statement does not prove its `ensures` | call the lemmas that give it at `k` (W2) |

---

## Part 1 · `Inv`

Statement: none; `Inv(s)` is yours (a hole with body `true // TODO`). It must hold at `Init`
(Part 2), make the two 24-bit checks exact (Parts 3 and 4), be kept by every step (Part 5), and
give `Safe` (Part 6). Its roles are named in its comment: `Safe` itself, the order of the true
counters, each 24-bit register against its true counter, what each data packet says, and what
each ACK says. Working out the formula for each role is the problem.

`Safe` alone is not inductive: from a safe state, `Deliver` can accept a packet whose payload
`Safe` knows nothing about, and an old copy of a packet can carry exactly the 24 bits the
responder expects. `AckArrive` can move `una` past `E` if an ACK is believed to cover more than
was delivered. So `Inv` has to talk about every packet in flight.

### Per-packet facts

**R1 · a per-element fact over a multiset, `forall x :: x in m ==> P(x)`,** changes the
**context** for every multiset built from `m` by taking out a copy (`m - multiset{x}`) or putting
in a copy of an element already there (`m + multiset{x}`): both get the fact with no step. A new
element `y` needs `P(y)` itself. (Unlike H083's sequences, membership is the right form here: a
multiset has no indices.) If the fact names a bound `lo` and the bound moves up, nothing already in
the multiset is known to meet the new bound (the second probe). Placeholders: a jar `m` of deli
`Ticket`s (printed `digits`, ghost `num`), `AllAbove(m, lo)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires AllAbove(m, lo)` | ✗ postcondition `ensures AllAbove(m - multiset{x}, lo)` · ✗ postcondition `ensures AllAbove(m + multiset{x}, lo)` |
| probe `assert x.num >= lo;` | ✓ known |
| probe `assert AllAbove(m, lo + 1);` | ✗ unknown |

In the exercise the moving bound is `nxt`: Transmit raises it by one. A per-packet lower bound of
the form `nxt - LIFETIME <= p.t` survives that only because the step's guard, `FabricLifetime`,
says every packet in flight is already above the new bound.

### Worked combination

**W1 · R1 + R2:** the deli's board answers a ticket in the jar correctly. `Good(d)` says, for every
ticket in the jar (R1, through `TicketOK`), that it is printed right and lies within 10 of the
served number on both sides, which puts it inside R2's window, and then the verifier needs no step.
The step is the lower half of that bound. Without it an old ticket with the board's digits would
be called `Now`.

| Experiment | Verifier |
|---|---|
| off W1 `&& d.served - 10 <= x.num` | ✗ postcondition `ensures Call(x.digits, d.board) == CallInt(x.num, d.served)` |
| probe `assert d.served - HALF <= x.num < d.served + HALF;` | ✓ known |

The exercise's per-data conjunct has this shape: what the packet's 24 bits and payload mean,
plus a window for its true PSN. The upper end comes from `nxt` (only sent PSNs are in flight),
the lower end from the lifetime rule. The per-ack conjunct is the same with `E` at the top (an ACK
acknowledges only delivered PSNs). `AckPkt`'s ghost `t` is an `int`, not a `nat`, only because the
frozen `Respond` writes the re-ACK's `s.E - 1` without knowing `E > 0`; in a reachable state a
`Duplicate` needs `p.t < E`, so `E >= 1` and every ACK has `t >= 0`.

## Part 2 · `InvInit`

Statement: `Init(s)` gives `Inv(s)`. In the start state both channels are empty and every counter
and register is 0, so every conjunct of a sensible `Inv` holds by itself: once `Inv` is right, the
body is empty. With `Inv` still `true` it verifies already, which proves nothing yet.

## Part 3 · `DataClassify`

Statement: for a data packet in flight, `Classify24` on the 24-bit PSNs gives what `ClassifyInt`
gives on the true PSNs `p.t` and `E`. This is why the responder may trust 24 bits.

**R2 · `%` by a constant, inside a window,** changes the **goal list**: nothing to write, but only
with both window bounds in the context. `Call` on printed digits gives the true answer `CallInt`
exactly when the ticket's number lies less than `HALF` away from the board's number, on both sides.
Without the lower bound, `n` could be `b - FULL`: the same digits as `b`, so `Call` says `Now`, but
that customer was served long ago. Placeholders: `FULL = 100`, `HALF = 50`, `n` and `b` (true
numbers, both `>= 0`).

| Experiment | Verifier |
|---|---|
| off R2 `requires b - HALF <= n` | ✗ postcondition `ensures Call(n % FULL, b % FULL) == CallInt(n, b)` |
| probe `assert n % FULL == b % FULL ==> n == b;` | ✓ known |

In the exercise, state the same fact for `Classify24` and `ClassifyInt` as your own lemma over
plain ints (E130's `Agrees`: `0 <= t`, `0 <= e`, `-PSN_HALF <= t - e < PSN_HALF`), and call it with
`p.t` and `s.E`. A lemma over plain ints is small, so its empty body verifies quickly; the call's
precondition is then exactly the window your `Inv` must give. With a right `Inv`, an empty
`DataClassify` body verifies too, but it uses most of the resource limit.

## Part 4 · `AckDecode`

Statement: an ACK in flight passes the requester's 24-bit test exactly when it acknowledges
something new (`una <= a.t`), and then the 24-bit distance `d` is the true distance `a.t - una`.

**R3 · a distance on the printed digits, from a lower bound `lo`,** changes the **goal list**:
nothing to write, but only inside a window. Tickets `lo .. hi - 1` are open (`hi - lo <= 30`).
The printed distance `(r - lo % FULL) % FULL` from `lo` to a ticket is its true distance when the
ticket is open. A ticket below `lo` is stale: its printed distance wraps round to near `FULL`, so
it is never below the open span's distance, but only if the ticket is not too old (the step: at
most 40 below `hi`). `%` is Euclidean, so a negative difference lands in `0 .. FULL - 1` too: the
second probe. Placeholders: `n` (the ticket's true number), `lo`, `hi`.

| Experiment | Verifier |
|---|---|
| off R3 `requires hi - 40 <= n` | ✗ postcondition `ensures (n % FULL - lo % FULL) % FULL >= (hi % FULL - lo % FULL) % FULL` |
| probe `assert (hi % FULL - lo % FULL) % FULL == hi - lo;` | ✓ known |
| probe `assert (n % FULL - lo % FULL) % FULL == n - lo + FULL;` | ✓ known |

In the exercise `lo` is `una`, `hi` is `nxt`, the open span is at most `WINDOW`, and a stale ACK is
at most `LIFETIME + 1` below `nxt`. So its 24-bit distance is at least
`PSN_MOD - LIFETIME - 1 = 3 * 2^22 - 1`, far above the window. State this as your own lemma over
plain ints `t, lo, hi` with `requires 0 <= lo <= hi <= lo + WINDOW && hi - LIFETIME - 1 <= t < hi`,
and `t % PSN_MOD`, `lo % PSN_MOD` and `hi % PSN_MOD` in place of the three 24-bit values; call it
with `a.t`, `s.una`, `s.nxt`. Both bounds on `t` are needed: `t < hi` holds because an ACK
acknowledges only delivered (so sent) PSNs, and without it the lemma is false at `t == hi`
(`d == hi - lo` is not below the span, yet `lo <= t`): two postcondition errors, one per half of
its `ensures`. An empty `AckDecode` body runs out of resource. The distance lemma's own empty
body verifies, but its resource use swings with small changes elsewhere, up to the limit. Hand it
the `%` fact for a difference as calls (R4): `ModSub(x, y)`, ensuring
`(x % PSN_MOD - y % PSN_MOD) % PSN_MOD == (x - y) % PSN_MOD` with an empty body, called at
`(t, lo)` and `(hi, lo)`.

## Part 5 · `InvNext`

Statement: one step keeps `Inv`. Name the step (`var st :| NextStep(s, s', st); match st`) and
write one lemma per step label that changes a counter or adds a packet (Transmit, Retransmit,
Deliver, AckArrive), with `requires Inv(s) && NextStep(s, s', Transmit)` (and so on for each
label), `ensures Inv(s')`, called in its case. The case written out instead
(`p in s.data && Respond(s, s', p)`) works the same. Drops and duplicates need no lemma: R1 covers
them. An empty `InvNext` body, or a match whose cases call nothing, runs out of resource.

Every step lemma needs its arithmetic handed over as calls. With a right `Inv`, the Transmit and
Retransmit lemmas often verify with empty bodies, but how much resource they use swings with small
changes anywhere in the file, and they can run out (with `Inv` right, the empty Transmit lemma used
from 4% to 91% of the limit across solver seeds and two orders of `Inv`'s conjuncts; with its
call, under 2%). Deliver and AckArrive run out without their calls: their facts are there, but
finding them inside the whole state takes too long.

**R4 · a fact about `%` as its own lemma, called,** changes the **context**: the call adds the
lemma's `ensures` at the arguments given. `Shift(x, k)` (`(x % FULL + k) % FULL == (x + k) % FULL`)
verifies with an empty body on its own. Inside a step lemma about the whole deli the same fact is
one of many things to find, and the verifier runs out of resource first. The `Served` slip prints
`(board - 1) % FULL` with `board == served % FULL`, and `Good` wants `(served - 1) % FULL`.
Placeholders: the deli `d`, `d'`, a ticket `x` with `x.num < d.served`.

| Experiment | Verifier |
|---|---|
| off R4 `Shift(d.served, -1);` | ✗ out of resource `lemma R4_slip(d: Deli, d': Deli, x: Ticket)` |

The exercise's `ModAdd(x, k)` is `Shift` with `PSN_MOD`. Calls that make the step lemmas quick:

| Step lemma | Calls |
|---|---|
| Transmit | `ModAdd(s.nxt, 1);` (the new `nxt24`) |
| Retransmit(t) | `ModAdd(s.una, t - s.una);` (the resent PSN `(una24 + (t - una)) % PSN_MOD`) |
| Deliver | `DataClassify(s, p);` first, then `if p.t == s.E { ModAdd(s.E, 1); assert s.sent[..s.E + 1] == …; } else if p.t < s.E { ModAdd(s.E, -1); }` |
| AckArrive | `AckDecode(s, a); ModAdd(a.t, 1);` |

`DataClassify` settles which of `Respond`'s three answers happens; `AckDecode` settles whether the
ACK is new and by how much `una` moves. Without either call, or with `DataClassify` alone in the
Deliver lemma, that lemma runs out of resource.

## Part 6 · `InvSafe`

Statement: `Inv(s)` gives `Safe(s)`. With `Safe(s)` as a conjunct of `Inv`, the body is empty.

## Part 7 · `TraceSafe`

Statement (frozen): every state of every trace is `Safe`. `TraceSafe` carries `{:induction
false}`, which turns off Dafny's automatic induction; the induction is a lemma you write.

**R5 · `{:induction false}` with a recursive call** `R5_at(t, k - 1);` changes the **context**:
the lemma's `ensures` at `k - 1` becomes known (the induction hypothesis), and with
`GNext(t[k - 1], t[k])` from the trace (the probe) it gives the `ensures` at `k`. Placeholders: a
counter machine `G(x)` that starts at 0 and moves by 2; `GTrace(t)`.

| Experiment | Verifier |
|---|---|
| probe `assert GNext(t[k - 1], t[k]);` | ✓ known |
| off R5 `R5_at(t, k - 1);` | ✗ postcondition `ensures t[k].x % 2 == 0` |

Your `InvAt(t, k)` is the same shape: at `k == 0` call `InvInit`, otherwise the recursive call at
`k - 1` and then `InvNext` on the last step.

**W2 · R5 + a forall statement:** `forall k | 0 <= k < |t| ensures P(k) { … }` proves `P(k)` for
an arbitrary `k` (here by R5 at `k`), and afterwards the whole `forall k` is known. That is
`TraceSafe`'s body, with `InvAt` and `InvSafe` inside.

| Experiment | Verifier |
|---|---|
| off W2 `R5_at(t, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures t[k].x % 2 == 0 {` |

## Traps

- **`Safe` is not inductive.** `Inv := Safe(s)` fails at both 24-bit milestones, at the Deliver
  step and at the AckArrive step (SKELETON checkpoints).
- **The lower bounds are the point.** With the per-packet upper bounds alone, an old copy of a
  packet with the same 24 bits as the expected PSN would be accepted. Dropping just
  `nxt - LIFETIME <= p.t` gives one error, at your window lemma's call.
- **The lifetime rule covers ACKs too.** In a copy (it is frozen), delete the `acks` line of the
  `FabricLifetime` predicate (not Transmit's guard): the Transmit step then fails at the per-ack
  conjunct, one error. An ACK older than the window could look like a new one to `AckIn`.
- **Out of resource is not false.** `InvNext` with an empty body, `AckDecode` with an empty body,
  and the Deliver and AckArrive step lemmas without their calls all run out of resource with a
  perfect `Inv`; the Transmit and Retransmit lemmas and the distance lemma can, depending on the
  layout. Split, and hand over the arithmetic as lemma calls (R4).
- **Arithmetic over plain ints, then call.** A fact about `% PSN_MOD` stated over the state's
  fields drags the whole state into the proof. Stated over plain ints (E130's `Agrees`, `ModAdd`,
  `ModSub`) it verifies with an empty body, the distance lemma with two `ModSub` calls, and the
  call's precondition tells you what `Inv` must provide.
- **Never bv24.** Use `int` and `%` by the literal `PSN_MOD`; conversions between `bv24` and `int`
  run out of resource.
- **Ghost fields are for the proof.** `una`, `nxt`, `E` and every packet's `t` exist only for the
  verifier. The receiving steps read the 24-bit fields; your `Inv` ties each to its ghost value.
  The channels are ghost because their packets have a ghost field: Dafny accepts a multiset of such
  a datatype only in ghost state ("multiset argument type must support equality").
- **`{:induction false}` on `TraceSafe`.** The attribute turns off Dafny's own induction, so the
  stub's empty body fails, and the induction along the trace is your `InvAt` (R5).
- **Index before value.** Inside `Inv`, `s.sent[p.t]` needs `p.t < |s.sent|` in an earlier
  conjunct, or the predicate itself is rejected with "index out of range".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** The verifier did not find a proof with what it
  knows; look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every packet in a multiset channel | `forall p :: p in s.data ==> P(s, p)`, with `P` a ghost predicate | R1 |
| a lower bound that survives a counter moving up | a guard on the step that moves it (`FabricLifetime` on Transmit) | R1, W1 |
| a 24-bit comparison equals the true one | both window bounds: `-PSN_HALF <= t - e < PSN_HALF` | R2 |
| a 24-bit distance from a lower bound `lo` | `(t % M - lo % M) % M == t - lo` when `lo <= t < lo + M` | R3 |
| reject a stale value | it is at most `LIFETIME + 1` below `nxt`, so its distance wraps to `>= M - LIFETIME - 1` | R3 |
| a `%` fact a big step lemma cannot find | `lemma ModAdd(x: int, k: int) ensures (x % PSN_MOD + k) % PSN_MOD == (x + k) % PSN_MOD {}`, then `ModAdd(s.E, 1);` | R4 |
| the `%` fact for every 24-bit value a step writes | Transmit `ModAdd(s.nxt, 1)`, Retransmit `ModAdd(s.una, t - s.una)`, Deliver `ModAdd(s.E, ±1)`, AckArrive `ModAdd(a.t, 1)` | R4 |
| a 24-bit difference as one `%` | `lemma ModSub(x: int, y: int) ensures (x % PSN_MOD - y % PSN_MOD) % PSN_MOD == (x - y) % PSN_MOD {}` | R3, R4 |
| arithmetic over the state | a lemma over plain ints, called with the fields | R2, R3, R4 |
| one step keeps `Inv` | `var st :\| NextStep(s, s', st); match st` and one lemma per step label | Part 5 |
| unfold `sent[..E + 1]` | `assert s.sent[..s.E + 1] == s.sent[..s.E] + [s.sent[s.E]];` | Part 5 |
| a fact at every index of a trace | `lemma InvAt(t, k)` with the recursive call at `k - 1`, then `InvNext` | R5 |
| from "at k" to "for all k" | `forall k \| 0 <= k < \|t\| ensures P(k) { InvAt(t, k); … }` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
