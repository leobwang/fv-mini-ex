# H088 · DHCP leases never double-assign an address: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 and R3
also have steps inside the predicates `RoomInv` and `WInv`). Toggle its step and watch the same
errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequence update `s[i := v]`, sets, `forall`/`exists`, `if`. A protocol as a state machine (`Init`,
one predicate per action, `Next`, `Safety`) over a set network, and the three obligations of an
inductive invariant, as in M138. **New here:** designing the inductive invariant yourself; a timed
fact over an integer clock (each value past, or backed by a record); an invariant about messages in
flight that a receiver would still accept; fresh transaction ids through a counter bound; finding
which step breaks a conjunct with one branch per action; and an induction over the indices of a
trace with a `forall` statement.

**The domain in one paragraph.** DHCP (RFC 2131) hands out IP addresses. A client broadcasts a
request carrying a transaction id `xid` that it picks at random; the server answers with an
address and a lease time, echoing the `xid` so the client can match the answer to its request.
The address is the client's only until the lease runs out, and the server may lend it to someone
else after that. Nothing synchronizes the two sides: the answer can be delayed, duplicated or
lost, so the client never knows how long the answer took. RFC 2131 §4.4.1 therefore has the
client measure the lease from the time it *sent* the request, which can only shorten the lease
compared to the server's record, never lengthen it. The exercise is one server, 3 clients, 2
addresses, one global clock and no renewal (RENEW/REBIND), and it proves that no address is ever
held by two clients at once, for any delays, duplicates and losses and any lease times.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H088` checks that. To try a change
to the exercise itself, copy `problem.dfy` (or your solution) and run `tools/check-file <copy>` on
it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the lemma knows at that return does not give that `ensures` | the call or conjunct that supplies the missing fact |
| related location: this proposition could not be proved, pointing **inside** `Inv` at a conjunct | in `InvNext`: some step, from some state `Inv` allows, breaks that conjunct | find the step (R4), then a new conjunct that rules out that state (R3) |
| the same, pointing at `Safety`'s `forall` (in `InvSafe`) | `Inv` does not say enough about who holds what | the conjunct about `Bound` clients (R1) |
| assertion might not hold, in one `if Step(…) { assert …; }` branch | that step breaks the asserted fact | R4: the failing branch names the step |
| a precondition for this call could not be proved (at a lemma call such as `InvNext(…)`) | the lemma's `requires` (here `Inv` of the earlier state) is not known there; one error per conjunct | the call that gives it: the induction hypothesis (R5) |
| index out of range / function precondition could not be proved, inside `Inv` | `s.cl[c]` or `Covered(s, …)` is used before `WF(s)` is known, or `c` is an `int` instead of a `Client` | put `WF(s)` first, and type the bound variable (`forall c: Client ::`) |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv`

Statement: `Inv` is yours; its body is `true` in the stub, which makes `InvInit`, `InvNext` and
`InvAt` pass and `InvSafe` fail. `Safety` holds in every reachable state but is not inductive: from
a state where an `Ack` in the network would hand an address to a second client, `Bind` breaks it.
`Inv` is the facts that rule such states out, and each must itself be kept by every step. The
milestone `Covered(s, c, a, e)` names the one idea most of them share: client `c` believing it may
use address `a` until time `e` cannot clash with anyone. It is used twice: for every `Bound`
client, and for every `Ack` its client would still accept, with the expiry `Bind` will compute.

### A timed fact

**R1 · a timed fact, "each value is past, or backed by the current record",** changes the
**goal** of the next-state lemma: after each step every value must again be past or backed. Being
past is about the clock alone, and a tick keeps it by itself, because `now` only grows. Being
backed ties the value to a record. When a step replaces the record, its guard must make every value
backed by the old record past: the old record had run out, and the value was no later than its
end. Placeholders: the guide's room `G(now, holder, until, badge)` with two people `Who` (0 and 1);
`GBook(w, d)` needs `now >= until` and sets `holder := w`, `until := now + d` and
`badge[w] := now + d`. `RoomInv` splits the two cases by person: the badge of anyone but the holder
has run out, and the holder's badge ends no later than `until`. The room has exactly one record
and it always names someone; the exercise has one record per address, which may be `None`, so
there you choose a different way to say "past or backed".

| Experiment | Verifier |
|---|---|
| off R1 `&& (forall w: Who :: w != g.holder ==> g.badge[w] <= g.now)` | ✗ postcondition `ensures GSafe(g)` · ✗ forall postcondition `forall k \| 0 <= k < \|t\| ensures GSafe(t[k]) { W1_inv(t, k); }` |
| off R1 `&& g.badge[g.holder] <= g.until` | ✗ postcondition `&& (forall w: Who :: w != g.holder ==> g.badge[w] <= g.now)` · ✗ postcondition `ensures RoomInv(t[k])` |
| probe `lemma R1_safe_only(g: G, g': G) requires GSafe(g) && GNext(g, g') ensures GSafe(g') {}` | ✗ unknown |
| probe `lemma R1_no_guard(g: G, g': G, w: Who, d: nat) requires RoomInv(g) && g' == g.(holder := w, until := g.now + d, badge := g.badge[w := g.now + d]) ensures RoomInv(g') {}` | ✗ unknown |

Without the past case nothing says that a non-holder's badge is shut, so `GSafe` does not
follow. Without the backed case `GBook` breaks the past case: the old holder becomes a non-holder,
and nothing says its badge ended by `until`. The related location is the line the step broke, not
the missing one (R3). The first probe is why an invariant is needed at all: `GSafe` alone is not
kept. The second is a booking without the guard `now >= until`: then the old holder's badge may
still open the door. In the exercise the server's guard is `Free`, and which client a record
backs is part of the record.

### Fresh ids

**R2 · a bound on ids, `forall x :: x in S ==> x.id < next`,** changes the **context**: no member
has the id `next`, so every fact keyed on `x.id == next` holds vacuously, whatever it says. A step
that hands out `next` and then raises it by 1 keeps the bound. That is how a fresh id works: a new
record keyed on `next` cannot pick up an old member. Placeholders: `S: set<Tag>` with
`Tag(id, v)`, the counter `next: int`, any bound `cap`.

| Experiment | Verifier |
|---|---|
| off R2 `requires forall x :: x in S ==> x.id < next` | ✗ postcondition `ensures forall x :: x in S && x.id == next ==> x.v <= cap` |
| probe `assert forall x :: x in S + {Tag(next, cap + 1)} ==> x.id < next + 1;` | ✓ known |

In the exercise the members are the messages in `net`, the counter is `nextXid`, and the keyed fact
is the one about `Ack`s whose client is `Pending` with the same `xid`. `SendRequest` gives a client
a new `xid`; without the bound, an old `Ack` might carry it.

### A supporting conjunct

**R3 · a supporting conjunct** changes the **goal list** of the next-state lemma: the lemma may
assume it before the step and must prove it again after. `w.lap >= 0` alone is not kept: `WRead`
stores `now - start`, and nothing says `start` is in the past. The conjunct marked R3 says so. When
it is missing, the error's related location names the conjunct the step **broke**
(`w.lap >= 0`), not the one that is missing: read it as "what must be true before the step for it
to keep this line?". Placeholders: the stopwatch `W(now, start, lap)` with steps `WTick`,
`WJump(d)`, `WPress` and `WRead`.

| Experiment | Verifier |
|---|---|
| off R3 `&& w.start <= w.now` | ✗ postcondition `&& w.lap >= 0` |

In the exercise a recorded time also has to be in the past: `Grant` at time `now` gives the lease
`now + dur`, and the `Ack` it sends is harmless for its client only if the client's `sentAt` is at
most `now`.

## Part 2 · `InvNext`

Statement: from `Inv(s)` and one `Next` step, prove `Inv(s')`. `Next` is in the `requires`, so
once `Inv` is right Dafny names each step's parameters and checks every conjunct by itself: the
body stays empty. The work is reading the failures while `Inv` is wrong.

**R4 · one `if Step(w, w') { assert P(w'); }` per step** changes the **goal list**: each branch is
its own goal, and the failing assert sits in the branch of the step that breaks `P`. A step with a
parameter gets `if exists d: nat :: Step(w, w', d) { … }`, the same form as in `Next`. A failed
assert is assumed after it, so the lemma's own postcondition error goes away; delete the branches
once you have read them. Placeholders: the stopwatch, with only `w.lap >= 0` known before the step.

| Experiment | Verifier |
|---|---|
| probe `if WTick(w, w') { assert w'.lap >= 0; }` | ✓ known |
| probe `if exists d: nat :: WJump(w, w', d) { assert w'.lap >= 0; }` | ✓ known |
| probe `if WPress(w, w') { assert w'.lap >= 0; }` | ✓ known |
| probe `if WRead(w, w') { assert w'.lap >= 0; }` | ✗ unknown |

In the exercise the four branches are `Tick`, `SendRequest` (one client), `Grant` (a message, an
address and a lease time) and `Bind` (a message). Use them once `Inv` already has its `Bound`
conjunct: with `Inv := Safety` every branch fails, even `Tick`'s, because Dafny does not match
`Holds` after a step with `Holds` before it.

## Part 3 · `TraceSafe`

Statement: `Safety` at every state of every trace. `TraceSafe` carries `{:induction false}`, and
the milestone `InvAt` (`Inv` at index `k`) is the induction: `InvInit` at 0, and `InvAt` at
`k - 1` plus `InvNext` for the step from `t[k - 1]` to `t[k]`.

**R5 · an induction over an index, `lemma {:induction false} L(t, k)` with the call `L(t, k - 1)`,**
changes the **context**: `L`'s `ensures` at `k - 1` becomes known (the induction hypothesis), and
with the link between `t[k - 1]` and `t[k]` Dafny gets it at `k`. `{:induction false}` stops Dafny
from looking for the hypothesis by itself, so the call is visibly the step. Then
`forall k | R(k) ensures Q(k) { L(t, k); }` gives the fact at every index at once. Placeholders:
`Doubling(t)`: `t[0] == 0` and each element 2 more than the one before; the fact `t[k] % 2 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert t[k - 1] % 2 == 0;` | ✗ unknown |
| off R5 `R5_even(t, k - 1);` | ✗ postcondition `ensures t[k] % 2 == 0` |
| off R5 `forall k \| 0 <= k < \|t\| ensures t[k] % 2 == 0 { R5_even(t, k); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> t[k] % 2 == 0` |

The probe sits just before the recursive call: the fact at `k - 1` is not known until the call.

### Worked combination

**W1 · R1 + R5:** `GSafe` holds in every state of every run of the room. `W1_inv` proves
`RoomInv` at every index by induction on `k`; Dafny unfolds `GInit`, `GNext` and `RoomInv` by
itself, so `R1_init` and `R1_next` need no call. `W1_safe` uses it at every index at once.

| Experiment | Verifier |
|---|---|
| off W1 `W1_inv(t, k - 1);` | ✗ postcondition `\|g.badge\| == 2` · ✗ postcondition `&& (forall w: Who :: w != g.holder ==> g.badge[w] <= g.now)` · ✗ postcondition `&& g.badge[g.holder] <= g.until` |
| off W1 `forall k \| 0 <= k < \|t\| ensures GSafe(t[k]) { W1_inv(t, k); }` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> GSafe(t[k])` |

Without the recursive call, every conjunct of `RoomInv` fails at `k`. The exercise has the same
shape. Because its `InvNext` and `InvSafe` verify with empty bodies once `Inv` is right, Dafny
unfolds them by itself and their calls can go; the recursive call cannot.

## Traps

- **The client counts from when it sent, not from when it heard.** In a scratch copy of your
  finished solution, change `Bind` to `Bound(m.a, s.now + m.dur)`: `InvNext` fails at the `Bound`
  conjunct. That model is really unsafe, in 7 steps: client 0 asks at time 0 and gets address 0
  for 1 tick, but the `Ack` is delayed; at time 1 client 1 asks, the server lends address 0 to it
  (the old lease has run out) and client 1 binds until 2; then client 0's late `Ack` arrives and,
  counted from receipt, also binds until 2. Both hold address 0 at time 1.
- **A reused `xid` revives an old answer.** In a copy, make `SendRequest` keep `nextXid` instead of
  raising it: `InvNext` fails at "every `xid` in `net` is below `nextXid`". Then an `Ack` from an
  old request matches a new one, and the client counts it from the new, later send time. Real
  clients pick `xid` at random for this reason; the counter is the model of "never reused".
- **The guard `Free` is what moves the old owner out.** Deleting `&& Free(s, a)` from `Grant` in a
  copy gives two `InvNext` errors (the `Ack` conjunct and the `Bound` conjunct).
- **Expiry is strict on one side only.** `Holds` uses `now < exp` and `Free` uses `now >= exp`,
  so at `now == exp` the old client no longer holds and the server may lend again. With
  `now <= exp` in `Holds` (in a copy) `InvSafe` fails: both could hold at the same tick.
- **Safety alone is not inductive**, and the first error does not name the missing fact. Start with
  `Inv := Safety`, then add one conjunct per failure; the related location names the conjunct a step
  broke (R3), and per-action branches name the step (R4).
- **Type every bound variable over a subset type.** `forall c :: s.cl[c].Bound? ==> …` makes `c`
  an `int`, and `s.cl[c]` is then "index out of range". Write `forall c: Client ::`, and keep
  `WF(s)` as the first conjunct so later conjuncts may index and may call `Covered` and `Holds`.
- **The `Ack` fact is conditional on the client still waiting for it.** An `Ack` for an `xid` the
  client no longer waits for can never be used; claim nothing about it, or the conjunct is false
  after a client starts over.
- **`{:induction false}` on `InvAt` and `TraceSafe`** means the induction is a call you write. Here
  Dafny would not find it anyway: `InvAt` with an empty body fails with or without the attribute.
- **A passing `assert` is a known fact for the lines after it**, and a failing one is assumed after
  it. Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. In `InvNext` the missing fact is usually a conjunct of `Inv`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact that survives the clock and a replaced record | every value is past (`<= now`) or backed by the current record (`<= its end`), as in `RoomInv` | R1 |
| a guard that retires the old record | the step requires `now >= until`, so every value it backed is already past | R1 |
| a fresh id cannot match an old member | `forall x :: x in S ==> x.id < next`, kept by handing out `next` and raising it | R2 |
| a recorded time is not in the future | a conjunct `start <= now`, as in `WInv` | R3 |
| read which conjunct broke | the related location of the next-state error names the conjunct a step broke | R3 |
| find which step breaks a conjunct | one `if WRead(w, w') { assert …; }` per step; `if exists d: nat :: WJump(w, w', d) { … }` for a step with a parameter | R4 |
| an invariant at every index of a trace | `lemma {:induction false} L(t, k)` with `if k > 0 { L(t, k - 1); }` | R5 |
| a lemma's fact at every index | `forall k \| 0 <= k < \|t\| ensures Q(k) { L(t, k); }` | R5 |
| Safety in every reachable state | `Inv` with `Init ==> Inv`, `Inv && Next ==> Inv'`, `Inv ==> Safety` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
