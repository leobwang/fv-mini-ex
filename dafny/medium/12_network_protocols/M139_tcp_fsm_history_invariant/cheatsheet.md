# M139 · TCP connection FSM keeps its history straight: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, `match`, `if`, sequences and slices `s[1..]`. **New here:** a protocol endpoint as a
transition function (`match` on a (state, event) pair, with a catch-all), ghost datatype fields, a
fold over an event sequence, strengthening a property that one step does not keep into an inductive
one, and a helper lemma whose induction hypothesis covers every start state, not only the initial
one.

**The domain in one paragraph.** TCP (RFC 9293) is the Internet's reliable byte-stream protocol.
Each endpoint keeps a connection state (RFC 9293 Figure 5: CLOSED, LISTEN, SYN-SENT, SYN-RECEIVED,
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING, LAST-ACK, TIME-WAIT) and moves between
states on application calls (OPEN, CLOSE) and on segments it receives. A connection opens with SYN
segments (the three-way handshake of E110) and each direction closes with its own FIN; an ACK
acknowledges a SYN or a FIN. An **active open** connects: the endpoint sends its SYN (SYN-SENT). A
**passive open** waits in LISTEN for a peer's SYN. The active side's reply from the peer is one
segment carrying both the peer's SYN and an ACK of ours ("SYN,ACK": `RcvSynAck`); the passive side
finishes on a plain ACK of its SYN (`RcvAckOfSyn`). TIME-WAIT holds the connection for twice the maximum segment lifetime
(2·MSL) after both FINs, so old segments die out before the same connection can be reused. The
state names promise a history: ESTABLISHED means the handshake finished and nobody has closed;
CLOSE-WAIT means the peer closed and we have not; TIME-WAIT means both sides closed and our FIN
was acknowledged. The exercise records that history in ghost flags and proves that the figure's
arcs keep every promise, for every sequence of events, including reopening after a close.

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
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M139` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the lemma call or step that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the argument is not known to satisfy the callee's `requires` | at a recursive call on `Step(s, e)`: one step from a state with your predicate does not give your predicate |
| related location: this proposition could not be proved, pointing **inside** a predicate | Dafny unfolded the predicate and names the conjunct that failed | read that conjunct: for a step, it is the state the step **leads to**; its facts are missing in a state that leads there |
| several errors on one line | one per conjunct that failed; Dafny stops reporting at five | fix one, re-run: more may appear |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not smaller in the default measure | a `decreases` clause with a measure that does shrink (R4) |
| a ghost field is allowed only in specification contexts | a compiled `predicate`/`function` reads a `ghost` field | declare it `ghost predicate` |
| assertion might not hold | the asserted fact is not known there (a probe) | the step that would supply it |

---

## Part 1 · `HistorySafe`

Statement: after any sequence of events from `Start`, `Safety` holds. `Safety` constrains three
states only. It is true of every reachable state, but one `Step` from an arbitrary state does not
keep it: an arc into `TimeWait` sets one flag, and the other two have to be there already. So the
proof is an inductive invariant of your own, a predicate with facts for the states that lead into
`Safety`'s states, and for the states that lead into those, and a helper lemma that carries it
along a whole run. `Run` takes the first event and continues from the state after it, so the
helper must speak of every state with your predicate, not only `Start`.

### One step of a transition function

**R1 · a function defined by `match (g.m, e)`** changes the **context** wherever `GStep(g, e)`
appears: Dafny unfolds it at a symbolic `g` and `e` and splits the pair into the listed cases and
the catch-all, so a lemma about one step needs no body when its facts suffice. A flag the arc does
not set keeps its old value, so what holds after a step depends on what held before. Placeholders:
the vending machine `G(m, coin, pushed)`; `GStep` from `Paid` on `Push` goes to `Vending` and sets
`pushed`, not `coin`; `GSafe(g)` is `g.m == Vending ==> g.coin`.

| Experiment | Verifier |
|---|---|
| off R1 `requires g.coin` | ✗ postcondition `ensures GSafe(GStep(g, e))` |
| probe `assert GStep(g, Push).m == Vending;` | ✓ known |
| probe `assert GStep(g, Push).coin == g.coin;` | ✓ known |

**R2 · strengthening a property** changes the **goal list** of the one-step lemma
`P(g) ==> P(GStep(g, e))`: it must hold from every state with `P`, reachable or not. `GSafe` alone
fails from `Paid` without a coin, a state no run reaches but the lemma must cover. Adding the fact
the predecessor needs, one conjunct per mode, makes the predicate inductive: the hypothesis is
stronger, and so is what must be proved again after the step. Placeholders: `R2_inv(g)` with the
`Vending` line and the `Paid` line.

| Experiment | Verifier |
|---|---|
| off R2 `&& (g.m == Paid ==> g.coin)` | ✗ postcondition `ensures R2_inv(GStep(g, e))` · ✗ precondition `R4_run(GStep(g, es[0]), es[1..]);` |
| probe `assert forall h: G :: GSafe(h) ==> GSafe(GStep(h, e));` | ✗ unknown |

Without the `Paid` line, R4's recursive call fails too: its `requires` is the one-step fact. That is
the form the error takes in the exercise if your predicate misses a fact.

### Carrying the invariant along a run

**R3 · a left fold `GRun(g, es)`** changes the **context**: it unfolds to
`GRun(GStep(g, es[0]), es[1..])`, a run of the rest from a **different** start state. It does not
unfold to "all but the last event, then one step"; that would be a lemma of its own. Placeholders:
`g: G`, `es: seq<GEv>` with `|es| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert GRun(g, es) == GRun(GStep(g, es[0]), es[1..]);` | ✓ known |
| probe `assert GRun(g, es) == GStep(GRun(g, es[..\|es\| - 1]), es[\|es\| - 1]);` | ✗ unknown |

**R4 · a generalized helper lemma** changes the **context** of the induction. Its hypothesis
holds of every state with the invariant, so the recursive call may pass the state after the first
event (R3). A lemma about `GStart` alone would get the hypothesis for `GRun(GStart, es[1..])`, a run
that does not happen. `{:induction false}` keeps Dafny from finding the call itself, and
`decreases |es|` replaces the default measure `(g, es)`, whose first component does not shrink.
The lemma about `GStart` is then one call. Placeholders: `R4_run(g, es)` and `R4_start(es)`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|es\|` | ✗ termination `R4_run(GStep(g, es[0]), es[1..]);` |
| off R4 `R4_run(GStep(g, es[0]), es[1..]);` | ✗ postcondition `&& (g.m == Vending ==> g.coin)` · ✗ postcondition `&& (g.m == Paid ==> g.coin)` |
| off R4 `R4_run(GStart, es);` | ✗ postcondition `ensures GSafe(GRun(GStart, es))` |

The first parameter is a datatype, so without the `decreases` there is one termination error, as in
the exercise.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a kettle, `K(m, filled)`: filled (`Off` to `Ready`), switched on
(`Heating`), clicked off when it boils (`Boiled`), poured (back to `Off`, empty). The property: a
boiled kettle was filled. Work backwards: `Boiled` is entered only from `Heating`, and `Heating`
only from `Ready`, so both need the fact as well. Then the generalized run lemma, used at the
start.

| Experiment | Verifier |
|---|---|
| off W1 `&& (k.m == Heating ==> k.filled)` | ✗ precondition `&& (k.m == Boiled ==> k.filled)` |
| off W1 `&& (k.m == Ready ==> k.filled)` | ✗ precondition `&& (k.m == Heating ==> k.filled)` |
| off W1 `W1_run(KStep(k, es[0]), es[1..]);` | ✗ postcondition `&& (k.m == Boiled ==> k.filled)` · ✗ postcondition `&& (k.m == Heating ==> k.filled)` · ✗ postcondition `&& (k.m == Ready ==> k.filled)` |
| off W1 `W1_run(K(Off, false), es);` | ✗ postcondition `ensures KRun(K(Off, false), es).m == Boiled ==> KRun(K(Off, false), es).filled` |

Read the first two rows together: deleting the `Heating` line breaks the `Boiled` line, and
deleting the `Ready` line breaks the `Heating` line. The related location names the state a step
**enters**; the fact is missing one state earlier. The exercise is the same chase over more states.

## Traps

- **`Safety` alone is not inductive.** With only `Safety`'s three lines as your predicate, the
  helper's recursive call fails: "a precondition for this call could not be proved", related
  locations the `Established` and `TimeWait` lines (five errors). Each names a state whose
  predecessors lack facts.
- **The related location names the target, not the culprit.** A missing fact shows up on the line
  of the state the step leads to. With the `Listen` facts missing, the error points at the
  `SynRcvd` line, because `Listen` steps into `SynRcvd` on `RcvSyn`.
- **A false fact fails too.** Adding a line that some reachable state violates, such as "`LastAck`
  implies `finAcked`" (`CloseWait` enters `LastAck` before any ACK of our FIN), gives one
  precondition error at the recursive call, related location that new line. Not every state needs
  a line: `Closed` and `LastAck` need none.
- **The reset on open is load-bearing.** The frozen `Step` starts every open from `Closed` with all
  flags false: a new connection. On a copy where an active open keeps the old flags
  (`s.(st := SynSent, synSent := true)`), `Safety` is false: after AppOpenActive, RcvSynAck,
  AppClose, RcvAckOfFin, RcvFin, Timeout2MSL, AppOpenActive, RcvSynAck the endpoint is Established
  with `finSent` still true. `tools/check-file` on such a copy of a finished solution reports two
  precondition errors at the recursive call, related location the `SynSent` line.
- **Ghost fields need ghost predicates.** The flags are `ghost`, so a plain `predicate` that reads
  them is rejected before verification ("a ghost field is allowed only in specification contexts",
  one error per use). Write `ghost predicate`.
- **`decreases` on the helper.** The recursive call passes `Step(s, evs[0])` for the state, so the
  default measure, which compares the state first, fails ("cannot prove termination; try supplying a
  decreases clause" at the call, one error). Measure the event list instead (R4).
- **Automatic induction can hide the step.** Without `{:induction false}`, once the helper has its
  `decreases`, Dafny finds the recursive call itself and the helper verifies with an empty body.
  That proof is fine, but the experiments in R4 assume you write the call.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: look for the missing fact (usually a state's line in your predicate), not a bug in the
  statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what one step of a `match` function gives | nothing: Dafny unfolds `GStep(g, e)` and splits the cases | R1 |
| a flag the arc does not set | it keeps its value: `GStep(g, Push).coin == g.coin` | R1 |
| a property one step does not keep | add a conjunct per predecessor state: `&& (g.m == Paid ==> g.coin)` | R2, W1 |
| which state lacks a fact | the related location is the state stepped **into**; look at the states that enter it | W1 |
| a fold peels the first element | `GRun(g, es) == GRun(GStep(g, es[0]), es[1..])` is known | R3 |
| induction along a run from any state | `lemma {:induction false} R4_run(g, es) requires R2_inv(g) ensures R2_inv(GRun(g, es))` | R4 |
| termination when the first parameter does not shrink | `decreases \|es\|` | R4 |
| the statement about the initial state | one call: `R4_run(GStart, es);` | R4 |
| a predicate over ghost fields | `ghost predicate` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
