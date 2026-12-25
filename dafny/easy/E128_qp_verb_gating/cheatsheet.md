# E128 · Verb gating on a queue pair: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if` statements, datatypes, sequences and
`s + [x]`. **New here:** the InfiniBand queue-pair states and which verb each one allows, a method
with two out-parameters (a flag and a new value) specified by `ok == …`, `ok ==> …` and
`!ok ==> …`, datatype update `qp.(f := v)`, and membership in a set display `x in {A, B, C}`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E128` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path through the body, the values at the end break that `ensures` | read which clause: `ok == …` is a wrong test, `ok ==> …` a wrong or missing update, `!ok ==> …` a change made when the post is refused |
| out-parameter 'qp'', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning `qp'` (or `ok`) | assign the refusal answer `qp' := qp;` before the `if` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| unresolved identifier: Rts | the states are spelled `RESET`, `INIT`, `RTR`, `RTS`, `ERR` | copy the constructor names from the datatype |
| type of right argument to + (int) must agree with the result type (`seq<int>`) | `qp.sq + wr` adds an `int` to a sequence | wrap it: `qp.sq + [wr]` |

---

## Part 1 · `PostSend`

Statement: the model is InfiniBand's RC (reliable connected) transport. A queue pair (QP) is one end
of a connection: `QP(state, sq, rq)`, its state, its send queue `sq` and its receive queue `rq`.
Each queue lists the ids of the work requests (WRs) posted to it, oldest first. The states are
`RESET`, `INIT`, `RTR` (ready to receive), `RTS` (ready to send) and `ERR`. A verb checks the state
before it queues anything:

| Verb | Legal in | Queue |
|---|---|---|
| `PostSend` (`ibv_post_send`) | `RTS` | `sq` |
| `PostRecv` (`ibv_post_recv`) | `INIT`, `RTR`, `RTS` | `rq` |

A legal post appends `wr` at the end of its queue and changes nothing else; a refused post returns
the QP unchanged, with `ok == false`. Receives are legal before `RTS` so that the peer's first SEND,
which may arrive as soon as this side reaches `RTR`, never finds an empty receive queue. The model
refuses every post in `RESET` and `ERR`. Real verbs accept a post in `ERR` and flush it at once with
an error completion; that is not modeled, and neither are the SQD and SQE states.

### A flag and a new value

**R1 · two out-parameters with `ensures ok ==> …` and `ensures !ok ==> …`** changes the **goal
list**: every `ensures` must hold at the end, for both names at once. A clause `ok ==> F` is a goal
only on the paths where `ok` is true, and `!ok ==> G` only where it is false. So the usual body
computes `ok`, assigns the refusal answer, and changes it under `if ok`. Inside the `if` the
verifier knows `ok`, and therefore the test `ok` was computed from. After the `if` it knows only
what holds on both paths. Placeholders: `R1_Withdraw(bal, amt)`, "take `amt` out of the balance
`bal` only if it is covered", returning `bal'` and `ok`.

| Experiment | Verifier |
|---|---|
| off R1 `if ok { bal' := bal - amt; }` | ✗ postcondition `ensures ok ==> bal' == bal - amt` |
| probe `assert ok ==> amt <= bal;` | ✓ known |
| probe `assert bal' == bal;` | ✗ unknown |

The last probe sits after the `if`: on the path where `ok` held, `bal'` changed, so `bal' == bal` is
not known there. `!ok ==> bal' == bal` is.

### Changing one field

**R2 · `c.(orders := e)` (datatype update)** changes the **context**: the result is `c` with the
field `orders` replaced by `e`, and every field not named keeps `c`'s value. So it equals the
constructor written out in full, `Cafe(c.phase, e, c.crates)`, and the verifier sees that with no
step. `s + [x]` puts `x` at the end of `s` (the newest element); `[x] + s` puts it first.
Placeholders: the guide's café, `datatype Phase = Closed | Setup | Open | Cleanup` and
`datatype Cafe = Cafe(phase: Phase, orders: seq<int>, crates: seq<int>)`, and `x: int`.

| Experiment | Verifier |
|---|---|
| off R2 `c' := c.(orders := c.orders + [x]);` | ✗ postcondition `ensures c' == Cafe(c.phase, c.orders + [x], c.crates)` |
| probe `c' := c.(orders := [x] + c.orders);` | ✗ postcondition `ensures c' == Cafe(c.phase, c.orders + [x], c.crates)` |
| probe `assert c'.phase == c.phase && c'.crates == c.crates;` | ✓ known |
| probe `assert c'.orders[\|c'.orders\| - 1] == x;` | ✓ known |
| probe `assert c'.orders[0] == x;` | ✗ unknown |

In the exercise the update names one queue, `sq` for a send and `rq` for a receive; the state and
the other queue are kept by the update itself.

## Part 2 · `PostRecv`

Statement: the same shape as `PostSend`, with the receive queue `rq` and three legal states,
`INIT`, `RTR` and `RTS`. The `ensures` writes that test as membership in a set display.

### Three legal states

**R3 · `p in {Setup, Open, Cleanup}` (membership in a set display)** changes the **context**: it is
the same as `p == Setup || p == Open || p == Cleanup`. Compiled code may use it too, as a test on a
datatype whose constructors have no fields. Every `Phase` is exactly one of its four constructors,
so the verifier also turns `p != Closed` into that three-way disjunction. Placeholders:
`R3_Staffed(p)`, "someone is in the café", and the lemma `R3_NotClosed(p)`.

| Experiment | Verifier |
|---|---|
| off R3 `requires p != Closed` | ✗ postcondition `ensures R3_Staffed(p)` |
| probe `assert p == Setup \|\| p == Open \|\| p == Cleanup;` | ✓ known |
| probe `assert p in {Open, Cleanup};` | ✗ unknown |

In the exercise, compute `ok` with the same set display the `ensures` uses.

### Worked combination

**W1 · R1 + R2 + R3:** take an order only while the café is `Open`. `ok` is the test (R1), the
refusal answer is `c` itself, and under `if ok` the order is appended by an update (R2). The probe
is a wrong test written as a set display (R3) that also takes orders during `Setup`.

| Experiment | Verifier |
|---|---|
| probe `ok := c.phase in {Setup, Open};` | ✗ postcondition `ensures ok == (c.phase == Open)` |
| off W1 `if ok { c' := c.(orders := c.orders + [x]); }` | ✗ postcondition `ensures ok ==> c' == c.(orders := c.orders + [x])` |

`PostSend` is W1 with the QP's names: `RTS` for `Open`, `sq` for `orders`. `PostRecv` is W1 with
R3's three-state set display as its test and `rq` as its queue.

## Traps

- **RTR is not enough to send.** `ok := qp.state in {RTR, RTS};` fails `ok == (qp.state == RTS)`.
  RTR means the receive side is ready; the send side is ready only in RTS.
- **RTS is not the only state for receives.** `ok := qp.state == RTS;` in `PostRecv` fails
  `ok == (qp.state in {INIT, RTR, RTS})`: a receive posted in INIT or RTR is legal, and that is the
  point of posting receives early.
- **Append, do not prepend.** `qp.(sq := [wr] + qp.sq)` puts the new WR first; queues are oldest
  first, so the new one goes at the end. It fails `ok ==> qp' == qp.(sq := qp.sq + [wr])`.
- **The right queue.** A receive updates `rq`. `qp.(sq := qp.sq + [wr])` in `PostRecv` fails
  `ok ==> qp' == qp.(rq := qp.rq + [wr])`.
- **A refused post changes nothing.** The update without `if ok` fails `!ok ==> qp' == qp`.
- **Assign `qp'` on every path.** Assigning it only inside `if ok { … }` gives "out-parameter 'qp''
  … might be uninitialized" and fails `!ok ==> qp' == qp`. Assign `qp' := qp;` first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the legality test as a flag | `ok := qp.state == RTS;` | R1 |
| the refusal answer, on every path | `qp' := qp;` before the `if` | R1 |
| change the value only when legal | `if ok { qp' := …; }` | R1 |
| replace one field, keep the others | `qp.(sq := e)` | R2 |
| append at the end of a queue | `qp.sq + [wr]` (not `[wr] + qp.sq`) | R2 |
| "the state is one of these three" | `qp.state in {INIT, RTR, RTS}` | R3 |
| QP states and verbs | `PostSend` in `RTS` only; `PostRecv` in `INIT`, `RTR`, `RTS` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
