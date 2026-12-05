# M140 · Alternating bit fails over a reordering network: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, `assert`, datatypes and datatype update
`d.(f := v)`, sequences, sets, `ghost predicate`, `exists` and `forall`; and E111's trace
mechanics: a protocol as a state machine over a set network, a step's witness assert at its
message, states as literals, a trace as a sequence literal. **New here:** a **counterexample
trace** (a run from `Init` to a state where `Safety` fails), choosing the schedule that gets
there, reusing an old message as a witness, a step whose update branches, and refuting a
sequence prefix `a <= b` at a concrete index.

**The domain in one paragraph.** The alternating-bit protocol (ABP) is the simplest reliable
transfer protocol: the sender stamps each data message with one bit, the parity of its index,
and resends it until it hears an ack of that bit; the receiver delivers a message only if its
bit is the one it expects next, and acks whatever bit it received. One bit is enough to tell
"the next message" from "a copy of the last one" **as long as the channel is FIFO**: copies of an
old message always arrive before anything newer. On a network that may reorder (here the
SetNetwork, which keeps every message ever sent), an old copy can arrive late and be taken for
new data. The exercise finds such a run. It is why real protocols number with many bits (E112's
half-space rule says how many a window may use) and bound how long a packet can live (TCP's
maximum segment lifetime), and why H082 proves ABP safe only over a FIFO channel.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments. An entry with only probes (R3) has
no step to toggle: its probes are the experiment.

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the line of a predicate that failed. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M140` checks that. To try a change to the
exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `forall` inside the trace predicate) | some consecutive pair of the trace is not known to be a `Next` step; usually a receive step whose message was never asserted | assert that step at its two states and its message (R2) |
| a postcondition could not be proved on this return path (+ related location: only the `!Safety(…)` part of the `ensures`) | every step is fine, but the verifier does not see that the last state breaks `Safety` | name the index where the prefix breaks (R1) |
| assertion might not hold, at `assert Step(s, s', m);` (+ related location: `m in s.net …` or a guard) | the message is not in `net`, is the wrong kind, or fails a guard (the bit an ack must carry, `i < \|input\|`) | fix the message, or the earlier state that should have sent it |
| assertion might not hold, at `assert Step(s, s', m);` (+ related location: `s' == s.(…)`) | your literal `s'` is not that step's result: a wrong branch of an `if` in the update, a wrong field, or a message missing from `net` | recompute `s'` from the update, taking the branch the literals decide (R3) |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | the method never assigns `t` (the stub) | end with `t := [s0, s1, …];` |

---

## Part 1 · `Counterexample`

Statement: the ABP state has the fixed stream `input = [10, 20, 30]`, the sender's index `i`, the
receiver's delivered stream `out`, and `net`. `Bit(k)` is `k % 2 == 1`. `Send` (no parameter)
puts `D(Bit(i), input[i])` into `net`. `Deliver(m)` takes a data message `m`, appends `m.v` to
`out` when `m.b == Bit(|out|)`, keeps `out` otherwise, and always adds the ack `A(m.b)` to `net`.
`GetAck(m)` takes an ack whose bit is `Bit(i)` and moves `i` on. `Safety` is `out <= input`: what
was delivered is a prefix of what was sent, so nothing wrong, duplicated or out of order was
delivered. A **counterexample** is a trace (`IsTrace`, as in E111) whose last state breaks
`Safety`; the `ensures` asks for exactly that. Nothing tells you the run: finding the schedule is
the exercise. Count the steps you take: each `Deliver` and `GetAck` needs its own witness assert.

### Refuting a prefix

**R1 · `assert a[k] != b[k];`** changes the **context**. `a <= b` (a is a prefix of b) means
`|a| <= |b|` and `a[k] == b[k]` at every `k < |a|`: a `forall`. Refuting it needs one `k` where it
fails, and the verifier does not search for one, even when `a` and `b` are known to be literals.
The assert puts the index in, and `!(a <= b)` follows. One case needs no index: `a` longer than
`b`, where the length part already fails. Placeholders: `a == [1, 2, 1]`, `b == [1, 2, 3]`.

| Experiment | Verifier |
|---|---|
| probe `assert a[..2] == b[..2];` | ✓ known |
| probe `assert !(a <= [1, 2]);` | ✓ known |
| off R1 `assert a[2] != b[2];` | ✗ postcondition `ensures !(a <= b)` |

The probes are the contrast: the first two elements agree, so only index 2 refutes the prefix;
a longer `a` is refuted by its length with no index.

### An old message, delivered again

**R2 · a message already used as a witness can be the witness again**; asserting the step at it
changes the **context**: the step is proved, hence `Next`. Receiving never removes a message from
a set network, so a message received long ago can be received again at any later point: a
duplicate that arrives out of order. The verifier still never picks it for you.
Placeholders: the guide's `G(sent, log, net)`, where `Serve(g, g', m)` logs a ping's number
unless it equals the last number logged, and always answers `Pong(n)`; a state that has served
`Ping(0)` and then `Ping(1)`.

| Experiment | Verifier |
|---|---|
| probe `assert Ping(0) in g.net;` | ✓ known |
| probe `assert GNext(g, g');` | ✗ unknown |
| off R2 `assert Serve(g, g', Ping(0));` | ✗ postcondition `exists m: Msg :: Serve(g, g', m)` |

`Ping(0)` is still in `net`, so the step is real, but `GNext` is not known until it is asserted
at `Ping(0)`.

### A step whose update branches

**R3 · an update `g.(f := if c then e1 else e2)`** changes the **goal** your literal must meet: on
literal states the verifier evaluates `c` by itself, so `g' == g.(…)` becomes an equality with the
one branch `c` selects, and **your** literal `g'` must be that branch's result. There is no step to
toggle: the probes are the experiment. In the guide, a `Serve` of `Ping(0)` right after logging 0 drops the
number (`g'` keeps the log); after logging 0 and then 1, the filter has forgotten the 0 and logs
it again. Placeholders: `g := G(1, [0], …)`, `h := G(2, [0, 1], …)`.

| Experiment | Verifier |
|---|---|
| probe `assert Serve(g, g, Ping(0));` | ✓ known |
| probe `assert Serve(g, g.(log := [0, 0]), Ping(0));` | ✗ unknown |
| probe `assert Serve(h, h, Ping(0));` | ✗ unknown |

The last probe is the domain point in miniature: a filter that remembers one thing about the past
is fooled by an old copy that arrives after something newer.

### Worked combination

**W1 · R2 + R3 + R1:** a counterexample to "the log never repeats a number" (`NoDup`). Plan the
run first: when does a filter that remembers one number accept `Ping(0)` again? Here: send two
pings, serve 0, serve 1, then serve the old `Ping(0)`. Six literal states that follow `Serve`'s branch (R3), one assert per `Serve` step,
`Ping(0)` twice (R2), and one assert naming the two positions that hold the same number, which is
R1's idea for a `forall` other than a prefix.

| Experiment | Verifier |
|---|---|
| probe `assert GNext(g1, g2);` | ✓ known |
| off W1 `assert Serve(g2, g3, Ping(0));` | ✗ postcondition `forall i :: 0 <= i < \|t\| - 1 ==> GNext(t[i], t[i + 1])` |
| off W1 `assert Serve(g3, g4, Ping(1));` | ✗ postcondition `forall i :: 0 <= i < \|t\| - 1 ==> GNext(t[i], t[i + 1])` |
| off W1 `assert Serve(g4, g5, Ping(0));` | ✗ postcondition `forall i :: 0 <= i < \|t\| - 1 ==> GNext(t[i], t[i + 1])` |
| off W1 `assert g5.log[0] == g5.log[2];` | ✗ postcondition `ensures GTrace(t) && !NoDup(t[\|t\| - 1].log)` |

The `Send` steps need nothing (the probe). The last row is R1 again: the trace is fine, and only
the refutation of the property is missing. The exercise has the same shape, with acks in the
schedule, the receiver's bit test as the filter, and a prefix as the property.

## Traps

- **Plan the run before writing literals.** The receiver's only memory is `Bit(|out|)`. Ask when
  that bit comes round to a value an old data message in `net` still carries.
- **`Deliver` always acks**, even when it keeps `out` unchanged, and receiving never removes a
  message: `net` only grows, so every later state holds every message sent so far.
- **The old copy is accepted, not dropped.** A last state whose `out` ignores the re-delivered
  message fails its `Deliver` assert, with the related location the `s' == s.(…)` line of
  `Deliver`: the literals decide the branch (R3).
- **`GetAck` needs the ack of the sender's current bit** (`m.b == Bit(i)`) and `i < |input|`. An
  ack of the other bit is in `net` but is not a `GetAck` step.
- **The verifier never picks the message.** One missing `Deliver` or `GetAck` assert gives one
  postcondition error, with the related location the `forall` inside `IsTrace`. Count your
  receive steps: each needs its assert.
- **`!(out <= input)` is not refuted by itself** when `out` is no longer than `input`, even on
  known literals. Without the index assert the postcondition fails with the related location only
  the `!Safety(…)` part of the `ensures`, nothing inside `Safety` (R1).
- **`Bit(k)` is true for odd `k`.** Bit 0 is `false`: the first data message is `D(false, 10)`.
- **One bit needs FIFO.** Over a reordering network ABP is unsafe; over a FIFO channel it is safe
  (H082). Real protocols use large number spaces plus a bound on packet lifetime.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| refute a prefix `a <= b` | `assert a[k] != b[k];` at an index where they differ | R1 |
| refute a "for all positions" property | assert the instance that breaks it: `assert g5.log[0] == g5.log[2];` | R1, W1 |
| a longer sequence is never a prefix | nothing: `!(a <= [1, 2])` is known from the lengths | R1 |
| receive a message a second time | assert the step at the same message again: `assert Serve(g, g', Ping(0));` | R2 |
| check an old message is still there | `assert Ping(0) in g.net;` (a set network never removes) | R2 |
| a step whose update has an `if` | write `g'` as the branch the literals select; nothing else | R3 |
| a counterexample | `ensures GTrace(t) && !NoDup(t[\|t\| - 1].log)`: a trace to a bad state | W1 |
| a parameterless step | nothing: checked on the literals | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
