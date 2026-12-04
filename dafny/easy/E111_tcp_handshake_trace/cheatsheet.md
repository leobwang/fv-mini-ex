# E111 · Three-way handshake trace: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `ensures`, `assert`, datatypes, sequences, sets,
`ghost predicate`, `exists` and `forall`. **New here:** a network protocol as a ghost state machine
(State, Init, one named step per protocol action with the received message as a parameter, Next)
over a set network; a trace (`IsTrace`) as a witness that a state is reachable; proving a step that
receives a message by asserting it at that message; datatype and set literals as states.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E111` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `forall` inside `IsTrace`) | some consecutive pair of the trace is not known to be a `Next` step; usually a receive step whose segment was never asserted | `assert SrvSyn(s1, s2, Syn(100));` and the like, one per receive step (R1) |
| assertion might not hold, at `assert Step(s, s', m);` (+ related location: `m in s.net …`) | the segment is not in `s.net`, is the wrong kind, or fails a guard (state, `ack`) | fix the segment, or the earlier state that should have sent it |
| assertion might not hold, at `assert Step(s, s', m);` (+ related location: `s' == s.(…)`) | your literal `s'` is not exactly the step's result: a wrong `rcv`, a wrong `st`, or a segment missing from `net` | recompute `s'` from the step's update (R2) |
| invalid formal-parameter name in datatype constructor | a field is named with a keyword, such as `seq` | rename it (`sn`) |

---

## Part 1 · `Handshake`

Statement: TCP's three-way handshake (RFC 9293 §3.5, normal case: no RST, no retransmission) is a
**ghost state machine**. A `State` holds the client `c`, the server `sv` and `net`. A
`Host(st, rcv)` has its connection state `st` and `rcv`, RCV.NXT: the next sequence number it
expects from the peer. A SYN uses up one sequence number, so the answer to `Syn(100)` acknowledges
101, and the answer to `SynAck(300, 101)` acknowledges 301. The **channel model** is the
SetNetwork: `net` is the set of every segment ever sent, sending is `net + {m}`, and receiving needs
`m in net` and never removes it. A segment may therefore be received never (loss), twice
(duplication) or in any order (reordering). Each protocol action is a named `ghost predicate`:
`Connect(s, s')` has no parameter, while `SrvSyn`, `CliSynAck` and `SrvAck` take the received
segment `m`. `Next(s, s')` joins them with `||`, with an `exists m` for each receive step.
`IsTrace(t)` says `t` is a run from `Init`: `t[0]` is initial and every consecutive pair is a
`Next` step. A trace that ends with both hosts `Established` is a **witness** that the handshake
can complete, which is the protocol's sanity check before any safety proof.

The classic picture of the run, one host moving per step:

| Step | Segment received | Client `c` | Server `sv` | Segment sent |
|---|---|---|---|---|
| (Init) | | `Closed`, rcv 0 | `Listen`, rcv 0 | |
| Connect | | `SynSent` | | `Syn(100)` |
| SrvSyn | `Syn(100)` | | `SynRcvd`, rcv 101 | `SynAck(300, 101)` |
| CliSynAck | `SynAck(300, 101)` | `Established`, rcv 301 | | `AckSeg(101, 301)` |
| SrvAck | `AckSeg(101, 301)` | | `Established` | |

### Naming a step: the witness for its message

**R1 · `assert Step(g, g', m);` at the concrete message** changes the **context**. `Next(g, g')`
may be true through `exists m :: Serve(g, g', m)`, and the verifier never invents a witness: it
tries only terms already in the proof. Asserting the step at the concrete message proves it there,
and the `exists`, hence `Next`, follows. The message must fit exactly, and must already be in `net`.
In the exercise, `SrvSyn`, `CliSynAck` and `SrvAck` each need one such assert. Placeholders: the
guide's ping/pong state `G(cli, served, net)` and `Serve(g, g', m)` (answer a received `Ping(n)`
with `Pong(n)`, count it).

| Experiment | Verifier |
|---|---|
| probe `assert GNext(g, g');` | ✗ unknown |
| probe `assert Serve(g, g', Ping(8));` | ✗ unknown |
| off R1 `assert Serve(g, g', Ping(7));` | ✗ postcondition `ensures GNext(G(Waiting, 0, {Ping(7)}), G(Waiting, 1, {Ping(7), Pong(7)}))` |

The first probe is the point: `g` and `g'` are concrete, and still `GNext(g, g')` is not known until
the step is asserted at `Ping(7)`. `Ping(8)` was never sent, so that step is false.

### States as literals

**R2 · datatype and set literals** change nothing: the verifier compares them with no step. A literal
`G(Waiting, 0, {Ping(7)})` equals the update `g.(cli := Waiting, net := g.net + {Ping(7)})` a step
writes, field by field, and two set literals are equal when they have the same members, in any
order. So a step **without** a parameter (the guide's `Send`, the exercise's `Connect`) needs no
assert: the verifier checks it on the literals by itself. The set network keeps what it delivered:
a `g'` whose `net` lost the `Ping` is not a `Serve` step. Placeholders: `Send(g, g')` (an idle
client sends `Ping(7)`), `g := G(Idle, 0, {})`.

| Experiment | Verifier |
|---|---|
| probe `assert g' == g.(cli := Waiting, net := g.net + {Ping(7)});` | ✓ known |
| probe `assert {Ping(7)} + {Pong(7)} == {Pong(7), Ping(7)};` | ✓ known |
| probe `assert Send(g, g');` | ✓ known |
| probe `assert Serve(g', G(Waiting, 1, {Pong(7)}), Ping(7));` | ✗ unknown |

### The trace

**R3 · a trace as a sequence literal, `t := [g0, g1];`** changes the **context**: the verifier knows
`|t|` and every `t[i]`, so the trace predicate's `forall` over consecutive pairs comes down to one
`Next` per pair, which it checks by itself: on the literals for a step without a parameter (R2),
from the assert for a step that receives a message (R1). `t[|t| - 1]` is the last state.
Placeholders: `GTrace(t)` (starts at `GInit`, consecutive states one `GNext` apart),
`g0 := G(Idle, 0, {})`, `g1 := G(Waiting, 0, {Ping(7)})`.

| Experiment | Verifier |
|---|---|
| probe `assert GTrace([g0, g1, g0]);` | ✗ unknown |
| probe `assert t[\|t\| - 1] == g1;` | ✓ known |
| probe `assert GNext(t[0], t[1]);` | ✓ known |

The first probe fails because it is false: no step takes the client back to `Idle`.

### Worked combination

**W1 · R3 + R2 + R1 + R1:** a whole ping/pong run from `GInit` to a done client: four literal states
(R2), `Send` checked by itself (R2), one assert for `Serve` at `Ping(7)` and one for `Hear` at
`Pong(7)` (R1), and the four states as a sequence literal (R3).

| Experiment | Verifier |
|---|---|
| probe `assert GNext(g0, g1);` | ✓ known |
| probe `assert GNext(g1, g2);` | ✗ unknown |
| off W1 `assert Serve(g1, g2, Ping(7));` | ✗ postcondition `ensures GTrace(t) && t[\|t\| - 1].cli == Done` |
| off W1 `assert Hear(g2, g3, Pong(7));` | ✗ postcondition `ensures GTrace(t) && t[\|t\| - 1].cli == Done` |

The two probes are the contrast: the parameterless `Send` step is known from the literals, the
`Serve` step is not until its message is asserted. The exercise is W1 with five states and three
receive steps.

## Traps

- **The verifier never picks the segment.** Five correct literal states are not enough: without
  the three receive-step asserts the postcondition fails, with the related location the `forall`
  inside `IsTrace`. One missing assert gives the same single error, so check all three.
- **`rcv` is the next number expected, not the last one seen.** After `Syn(100)` the server's
  `rcv` is 101. With 100 in `s2`, `assert SrvSyn(s1, s2, Syn(100));` fails, with the related
  location the `s' == s.(…)` line of `SrvSyn`.
- **The network never forgets.** Receiving keeps the segment in `net`, so `net` only grows, and the
  last two states hold all three segments. An `s2` whose `net` dropped `Syn(100)` fails the
  `SrvSyn` assert at the same `s' == s.(…)` line.
- **One host moves per step.** Each step's update `s.(c := …)` or `s.(sv := …)` leaves the other
  host as it was: copy its fields from the previous state.
- **`seq` is a keyword.** A segment field named `seq` gives "invalid formal-parameter name in
  datatype constructor"; this model calls it `sn`.
- **`t[|t| - 1]` in the `ensures` is safe** because `IsTrace(t)` comes first and gives
  `|t| >= 1`; `&&` reads left to right.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a concrete state | `var s := State(Host(SynSent, 0), Host(Listen, 0), {Syn(100)});` | R2 |
| a step with its received message | `ghost predicate SrvSyn(s: State, s': State, m: Seg) { m in s.net && … && s' == s.(…) }` | R1 |
| Next: some step, some message | `\|\| Connect(s, s') \|\| (exists m :: SrvSyn(s, s', m)) \|\| …` | R1 |
| prove a receive step is a `Next` step | `assert SrvSyn(s1, s2, Syn(100));` at the concrete segment | R1 |
| prove a parameterless step | nothing: the literals are checked by themselves | R2 |
| send / receive on a SetNetwork | `net + {m}` / `m in s.net`, never removed | R2 |
| a trace | `t := [s0, s1, s2, s3, s4];` | R3 |
| the last state | `t[\|t\| - 1]` | R3 |
| a reachability witness | a trace from `Init` whose last state has the property | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
