# H086 · FIN takes a sequence number: graceful close: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R1 and R2 are
the predicates `BoxInv` and `MeterInv` and the lemma after each). Toggle its step and watch the
same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, sets, `exists` and `forall`; a protocol as a ghost state
machine (`Init`, named steps, `Next`) over a set network, and the three obligations of an
inductive invariant (the topic's mediums, M138, M139). **New here:** designing the inductive
invariant yourself from counterexamples to induction; a conjunct indexed by a connection state; a
conjunct about every message in a set that only grows (a stale copy of a growing number); the
sequence prefix `r <= d`; a named predicate quantified over nodes, which fires only on its own
term; and the induction over a trace.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H086` checks that. To try a
SKELETON checkpoint, copy `problem.dfy` (or your solution) anywhere and run
`tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, in `InvNext` (+ related location "this proposition could not be proved" at one conjunct of `Inv`) | some step, from a state your `Inv` allows, breaks that conjunct, or a forall fact the proof needs did not fire | a conjunct that rules the bad old state out (R1, R2), or a forall statement (R4) |
| possible violation of postcondition of forall statement (+ related location at a line of `DirInv`) | the body of the forall statement does not prove that line for an arbitrary node | mention the old fact at that node (R4); if it still fails, `Inv` is missing a conjunct |
| the same error with no related location | the column points at the `ensures` (or the part of it) that failed | read the column, then as above |
| a postcondition could not be proved, in `InvSafe` (+ related location Safety's forall line) | `Inv` does not give that safety fact, or `DirInv` was not mentioned at the right node | a conjunct that implies it; the forall statement of Part 3 |
| a precondition for this call could not be proved (+ related location at a conjunct of `Inv`) | a lemma that requires `Inv` is called where `Inv` is not known | call the lemma that gives it first (R5) |
| Verification out of resource (InvNext) | the proof search gave up, here from instantiating `DirInv` at both nodes in every step | prove each conjunct of `s'` for an arbitrary node in a forall statement (R4, W1) |
| five errors, and more after fixing them | Dafny lists at most five errors per lemma | fix those, re-run, read the next ones |

---

## Part 1 · `Inv` (and the milestone `DirInv`)

Statement: `Inv(s)` is yours (its body is `true` in the stub), and so is `DirInv(s, x)`, the facts
about one direction: x's bytes and FIN going to `y = Peer(x)`, and y's acks coming back. `Safety`
holds on every run but is not inductive (the first-guess checkpoint): `Inv` is `Safety`'s facts plus
the facts that make them inductive. The `Inv` SKELETON lists the nine roles of the solution.

The protocol's argument, which `Inv` must capture: each node numbers its bytes
`0 .. |D[x]| - 1`, and its FIN takes the next number, `|D[x]|`. A receiver accepts a byte or the
FIN only at the number it expects next (`RcvNxt`), so accepting the FIN means every byte before it
is in. An ack carries the receiver's `RcvNxt`, which counts the FIN as one more number, so the ack
`|D[x]| + 1` says "all of your data and your FIN". That is why `FinWait2`, `TimeWait` and `Closed`
(all past the ack of the node's own FIN) can promise the peer has everything. Simultaneous close
goes `FinWait1 → Closing → TimeWait`: the peer's FIN arrives before the ack of one's own.

**R1 · a state-indexed conjunct `ph == P ==> fact`** changes the **context** and the **goal** of the
step lemma: the lemma may assume it of the old state, and must prove it again of the new one. A
property of one state (`Sealed`) can fail the step lemma from a state that leads into it
(`Locked`), even when no run reaches the bad version of that state. The error's related location
names the conjunct that broke. The fix is a fact about the state *before*: here, "a Locked box holds
3 items". Each state that leads into the one you care about needs its own line, back to a step that
establishes the fact. Placeholders: the guide's `Box(ph, items)` with phases
`Open → Locked → Sealed`, steps `Fill`, `Lock` (needs 3 items) and `Seal`.

| Experiment | Verifier |
|---|---|
| off R1 `&& (b.ph == Locked ==> b.items == 3)` | ✗ postcondition `&& (b.ph == Sealed ==> b.items == 3)` |
| probe `assert Seal(Box(Locked, 0), Box(Sealed, 0));` | ✓ known |
| probe `assert BoxInv(Box(Locked, 0));` | ✗ assertion `&& (b.ph == Locked ==> b.items == 3)` |

The first probe is the counterexample to induction: from `Box(Locked, 0)`, `Seal` gives a sealed
empty box. The second shows the strengthened invariant excludes that state, at the new line. In the
exercise, roles 8 and 9 are such lines over the connection states: read `OnFin` and `OnAckOfFin`
for which states are entered by which event. `TimeWait` is entered two ways (from `FinWait2` on the
peer's FIN, and from `Closing` on the ack), and each way must leave the facts `Safety` asks.

**R2 · a conjunct about every member of a growing set, `forall v :: v in reports ==> v <= c`**
changes the **context** and the **goal**. A report is a stale copy of the counter: it equalled `c`
when it was made, and `c` only grows, so it stays at most `c`. Then a reported 5 proves `c >= 5`.
Without the conjunct, a state no run reaches (a 5 reported while `c == 0`) breaks the goal.
Placeholders: `Meter(c, reports, full)` with steps `Inc`, `Report` and `Read` (a reported 5 sets
`full`).

| Experiment | Verifier |
|---|---|
| off R2 `&& (forall v :: v in m.reports ==> v <= m.c)` | ✗ postcondition `&& (m.full ==> m.c >= 5)` |
| probe `assert Read(Meter(0, {5}, false), Meter(0, {5}, true), 5);` | ✓ known |
| probe `assert MeterInv(Meter(0, {5}, false));` | ✗ assertion `&& (forall v :: v in m.reports ==> v <= m.c)` |

In the exercise, `net` is such a set: every message ever sent stays in it. Role 5 is R2 exactly (an
ack is a stale `RcvNxt`, and `RcvNxt` never decreases). Roles 1 and 2 have the same shape with a
truthfulness fact instead of a bound: a message's fields agree with the sender's frozen stream, so
they stay true however old the message is.

**R3 · the sequence prefix `r <= d`** changes the **context**. `r <= d` says `r` is a prefix of `d`
(`|r| <= |d|` and `r == d[..|r|]`). The verifier knows three facts about it with no step: the length
bound, that appending `d`'s next element `d[|r|]` keeps a prefix, and that a prefix of full length
is `d` itself. Appending any other value is not known to keep it. Placeholders: `r d: seq<int>`
with `r <= d`.

| Experiment | Verifier |
|---|---|
| probe `assert \|r\| <= \|d\|;` | ✓ known |
| probe `assert \|r\| < \|d\| ==> r + [d[\|r\|]] <= d;` | ✓ known |
| probe `assert \|r\| == \|d\| ==> r == d;` | ✓ known |
| probe `assert r + [7] <= d;` | ✗ unknown |

In the exercise, role 3 is the prefix, `RecvSeg` appends `m.v`, and role 1 says `m.v` is the byte at
`m.sn == |rcvd|`: the second probe's shape. Role 4 gives the full length once the FIN is in: the
third probe's shape, which is `Safety`'s equality.

## Part 2 · `InvNext`

Statement: from `Inv(s)` and one `Next` step, prove `Inv(s')`. `Next` is in the `requires`, so the
verifier names each step's node and message by itself. With a good `Inv`, every step's own facts go
through; what is missing is the use of role 7.

That work is the price of the `DirInv` milestone, not of the protocol: `Inv` quantifies a named
predicate, which fires only on its own term (R4). With roles 1–5 written inline in `Inv` instead
of role 7 (the message facts indexed by `m.src`, the stream facts as `forall x: Node ::` lines, no
`DirInv`), `InvNext` and `InvSafe` verify with empty bodies. The milestone trades that for stating
each direction once; either way the real work is the invariant.

**R4 · `assert Below(a, b, i);` inside a forall statement** changes the **context**. A forall fact
whose body is a named predicate, `forall i: Two :: Below(a, b, i)`, is used only at a term
`Below(a, b, t)`. A concrete slot (`Below(a, b, 0)`, the probe) has one. The goal `Below(a, c, i)`
for an arbitrary `i` has none, so the fact never fires there. The forall statement
`forall i: Two ensures Below(a, c, i) { … }` names an arbitrary `i`; the assert puts the term in.
Placeholders: `type Two = i: int | 0 <= i < 2`, the named predicate `Below(a, b, i)` (`a[i] <= b[i]`).

| Experiment | Verifier |
|---|---|
| probe `assert Below(a, b, 0);` | ✓ known |
| off R4 `assert Below(a, b, i);` | ✗ forall postcondition `forall i: Two ensures Below(a, c, i) {` |

A probe of the goal's unfolding inside the forall statement, placed before the step, would verify:
the step's term `Below(a, b, i)` is in the same proof, and a term can fire a forall fact even for
an earlier line. So test such a fact with the step commented out, not with a probe above it.

### Worked combination

**W1 · R2 + R4:** `PStep` keeps `PInv`. `Pair(cs, reps)` holds two meters' counters and the set of
every report `Rep(i, v)`. `Stale(p, i)` is R2's stale-copy conjunct for one meter, and `PInv` states
it for both (`forall i: Two :: Stale(p, i)`), as `Inv` states `DirInv` for both nodes. The step
lemma proves `Stale(p', i)` for an arbitrary `i` in a forall statement, and mentions the old fact
`Stale(p, i)` so that `PInv`'s forall fires (R4).

| Experiment | Verifier |
|---|---|
| probe `assert forall i: Two :: Stale(p, i);` | ✓ known |
| probe `assert Stale(p', i);` | ✗ assertion `forall r :: r in p.reps && r.who == i ==> r.v <= p.cs[i]` |
| off W1 `assert Stale(p, i);` | ✗ forall postcondition `forall r :: r in p.reps && r.who == i ==> r.v <= p.cs[i]` |

The old fact is known for every `i` (the first probe), yet the new one is not (the second): nothing
fires the old fact at the forall statement's `i` until it is mentioned. In the exercise, `DirInv`
plays `Stale`, and role 9 needs its own forall statement too: its proof uses role 5 of `DirInv`.
Asserting `DirInv(s, 0)` and `DirInv(s, 1)` instead (both nodes, no forall statement) runs out of
resource: every step then has both directions' facts to combine.

## Part 3 · `InvSafe`

Statement: from `Inv(s)`, prove `Safety(s)`. At a `Done` node `x`, `Safety` asks about both
directions: what `Peer(x)` received of `D[x]` (`DirInv(s, x)`) and what `x` received of
`D[Peer(x)]` (`DirInv(s, Peer(x))`). The `finRcvd` parts are roles 8 and 9 as they stand. The
streams are R3's "prefix of full length", once `DirInv` fires at both nodes (R4): a forall statement
over the `Done` nodes whose body mentions `DirInv` at `x` and at `Peer(x)`. No new entry.

## Part 4 · `TraceSafe`

Statement: for every trace `t` (`IsTrace(t)`: `Init` at `t[0]`, `Next` between neighbours), every
state is safe. `TraceSafe` is `{:induction false}`, so the induction is a call you write: the
milestone `InvAt` proves `Inv` at every index, and `TraceSafe` turns it into `Safety` with
`InvSafe`.

**R5 · a recursive lemma call on an index** changes the **context**: `R5_at(b, k - 1)` is the
induction hypothesis, the fact at `k - 1`, from which the neighbour `requires` gives the fact at
`k`. `R5_all` has the shape of `TraceSafe`: a forall statement with an `ensures`, calling `R5_at`
at every index. Placeholders: `b: seq<int>` with `b[0]` even and each element 2 more than the one
before.

| Experiment | Verifier |
|---|---|
| probe `assert b[k] == b[k - 1] + 2;` | ✓ known |
| off R5 `R5_at(b, k - 1);` | ✗ postcondition `ensures b[k] % 2 == 0` |
| off R5 `R5_at(b, k);` | ✗ forall postcondition `forall k \| 0 <= k < \|b\| ensures b[k] % 2 == 0 {` |

The probe is the step from `k - 1` to `k`: known from the `requires`. What is missing without the
call is the fact at `k - 1` itself. In the exercise the step is `InvNext(t[k - 1], t[k])`, and the
base case `k == 0` needs nothing (`Init` unfolds into a good `Inv` by itself).

## Traps

- **Accepting a FIN at any number is a real bug.** Delete `m.sn == |s.rcvd[x]|` from `RecvFin` in a
  scratch copy of the solution and `InvNext` fails at role 4. No invariant repairs it: with
  `D[0] == [5]` and `D[1] == []`, node 0 sends `Fin(0, 1)`, node 1 accepts it with nothing received
  (`CloseWait`), sends its own FIN (`LastAck`), node 0 accepts that and acks `1`, and node 1 is
  `Closed` without the byte 5.
- **The FIN must take a number.** Make `RecvAck` take `Ack(peer, |D[x]|)` (the ack of the last
  byte, as if the FIN had no number) and `InvNext` fails at role 9's forall statement. A real run:
  both streams empty; node 0 sends `Fin(0, 0)`; node 1, which has not received it, acks `0`; node 0
  goes to `FinWait2`, accepts node 1's `Fin(1, 0)`, and is in `TimeWait` while node 1 never got
  node 0's FIN. Only `|D[x]| + 1` tells "my data" from "my data and my FIN".
- **The sender's order does not matter here, the numbers do.** `SendSeg` may send any byte, again
  and in any order, and the network reorders anyway. Safety rests on the receiver's guards and the
  FIN's number, so the invariant says nothing about what was sent when.
- **Strengthen, do not weaken.** When `InvNext` fails at a conjunct, the fix is almost never to
  drop it: `InvSafe` needs `Safety`'s facts. Add the fact about the old state that the failing step
  needs (R1, R2).
- **`forall x: Node :: DirInv(s, x)` is known and still does not fire** (R4). Mention
  `DirInv(s, x)` inside a forall statement over `x`. Asserting both concrete nodes in `InvNext`
  runs out of resource instead. This comes from quantifying the named predicate; an inline `Inv`
  (Part 2) has no such step.
- **Index with care.** `DirInv` indexes `s.D[x]` and `s.rcvd[Peer(x)]`, so it needs `WF(s)` (the
  milestone's `requires WF(s)`); keep `WF(s)` the first conjunct of `Inv`, before the line that
  uses `DirInv`.
- **`TraceSafe` is `{:induction false}`.** Here the empty body fails either way; the attribute
  makes sure the only induction hypothesis is the one your call supplies.
- **`InvInit` needs no body, and `InvAt` needs no `InvInit` call.** With a good `Inv`, `Init`
  unfolds into it by itself. A failing `InvInit` means a conjunct is false at `Init`.
- **A passing `assert` is a known fact for the lines after it**, and a term a later line mentions
  can fire a forall fact for an earlier one (R4). Run probes one at a time.
- **Five errors at a time.** Dafny reports at most five errors per lemma.
- **"Could not be proved" does not mean false.** In `InvNext` the missing fact is usually a
  conjunct of `Inv`, or a forall fact that did not fire.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact that holds in one state and fails the step lemma | a line for each state that leads into it: `(b.ph == Locked ==> b.items == 3)` | R1 |
| read which conjunct broke | the related location of the step-lemma error | R1 |
| a bound on stale copies of a growing number | `forall v :: v in m.reports ==> v <= m.c` | R2 |
| a fact about every message of one kind | `forall r :: r in p.reps && r.who == i ==> …` | R2 |
| `r` is a prefix of `d` | `r <= d`; length, append-next and full-length-equality need no step | R3 |
| make `forall i: T :: P(s, i)` fire at an arbitrary `i` | `forall i: T ensures Q(i) { assert P(s, i); }` | R4 |
| a quantified named predicate, proved of the new state | `forall i: Two ensures Stale(p', i) { assert Stale(p, i); }` | W1 |
| a fact at every index of a sequence, by induction | `if k > 0 { R5_at(b, k - 1); }` | R5 |
| turn the per-index lemma into a `forall` fact | `forall k \| 0 <= k < \|b\| ensures … { R5_at(b, k); }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
