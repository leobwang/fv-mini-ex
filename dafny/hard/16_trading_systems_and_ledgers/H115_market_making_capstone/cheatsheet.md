# H115 · Market maker against an adversarial market: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and slices; a recursive lemma call as an induction hypothesis (M185); a
`{:induction false}` lemma. **New here:** a pure state-machine step built from `var` bindings and
datatype updates, a value stored into a `nat` field under a guard, an invariant stronger than the
safety property (worst-case exposure), a head-first sum on an append, a lemma call inside the
branch where an event really happens, and an induction over every event sequence the market can
send.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H115` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the lemma call or assert that supplies the missing fact |
| Related location: this proposition could not be proved | points into a predicate's body (`Safe`, your `Inv`, `NoCross`) at the conjunct that fails; one error per failing conjunct | read the conjunct: it names what the step breaks |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` (often `requires Inv(s)` when the induction hypothesis is missing) | the recursive call, or a stronger invariant |
| destructor 'v' can only be applied to datatype values constructed by 'Some' | `o.v` read where `o.Some?` is not known | move the read inside the branch that tests `o.Some?` (R1, R5) |
| value does not satisfy the subset constraints of 'nat' | an `int` stored into a `nat` (a `var x: nat`, the `leaves` field) where `>= 0` is not known | compute it under the guard that makes it `>= 0` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

In the frozen test lemmas (`QuoteTests`, `KillTests`, `CancelTests`) the error sits at the `{}`
and the related location is the first `ensures` line that fails. Only that one is reported: a
wrong `OnTick` makes the later lines follow from a false one.

---

## Part 1 · `OnTick`

Statement: on a `Tick(mid)`, update the kill flag and re-quote. On a side whose Old slot is free,
the Live quote always moves there, even when the new quote would be the same (its cancel is then
in flight, and it can still fill); on a side whose Old slot is busy, Live and Old stay as they
were; an Old quote is never touched; pos, cash and fills never change. A new bid goes at `mid - 1` for
`Min(Q, room)` lots, with `room = L - pos - Lv(bid)`, when the Old slot is free, the strategy is
not killed, `room > 0`, and `mid - 1` is below both of our asks (`Below(mid - 1, s.ask)` and
`Below(mid - 1, s.askOld)`); otherwise a side with a free Old slot has no Live quote at all
(`TickNoBid`, `TickNoAsk`: no 0-lot order). Asks mirror it at `mid + 1`. Mark-to-market value:
`cash + pos * mid` (what we would have if we closed the position at the mid price); below
`-MAXLOSS` the kill switch fires and stays on, and from then on every Live quote whose Old slot is
free is cancelled and not replaced (`TickKill`'s second line). The frozen lemmas after the body are
the tests, with frozen `{}` proofs.

### Building the new state

**R1 · `var h := e; b.(hold := h)`** changes the **context**: the result's `hold` is `h`, and
every field the update does not name equals `b`'s, with no step. So `OnTick` never names `pos`,
`cash` or `fills`, and `TickKeeps`' first line needs nothing. Reading a field of an optional
value (`h.item` in the guide, `o.v` in the exercise) adds the goal that it was built by the
constructor that has the field. Placeholders: a box office `b: Box`, seats `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert t.sold == b.sold && t.takings == b.takings;` | ✓ known |
| probe `assert t.hold.item.seats == n;` | ✓ known |
| probe `assert R1_open(b, 0).hold.item.seats == 0;` | ✗ unknown (rejected: destructor 'item' can only be applied to datatype values constructed by 'Has') |

The second probe is known because `R1_probe`'s `requires` makes `R1_open` take its then-branch;
with `n = 0` the hold stays `Empty` and has no `item`.

**R2 · a value stored into a `nat`** changes the **goal**: the verifier must prove it is `>= 0`.
`Hold(1, Smaller(n, room))` stores into `seats: nat`; inside `if room > 0 then … else …` the guard
is known in the then-branch, so it passes. The same expression bound before the `if` has no guard.
In the exercise the guard is longer (not killed, `room > 0`, below both asks) and the field is
`Quote`'s `leaves`; the shape is the same. Placeholders: `room = CAP - sold - Held(hold)`.

| Experiment | Verifier |
|---|---|
| probe `var seats: nat := Smaller(n, room);` | ✗ unknown (value does not satisfy the subset constraints of 'nat') |

## Part 2 · `RunSafe`

Statement: from `S0`, for every sequence of events, `Safe` holds: `-L <= pos <= L`, none of our
bids (Live or Old) at or above one of our asks (Live or Old), and `pos == SPos(fills)`,
`cash == SCash(fills)`. `Safe` is not inductive. The milestones: your `Inv`, `SumsAppend`,
`FillInv`, `RunInv`; `TickInv` is a test of `OnTick` against your `Inv`, with no step.

### The invariant

**R3 · strengthening an invariant** changes the **goal list**. The property you want ("never
more than `CAP` seats sold") is not kept by a payment: a payment turns held seats into sold
seats, and the property says nothing about the held ones. An invariant that also counts what may
still happen (`sold + Held(hold) <= CAP`) is kept, and implies the property. In the exercise,
ask which of our quotes can still fill, and for how many lots (the GOAL's fill/cancel race).
Placeholders: `Pay_`, the frozen payment (a no-op for a payment that cannot happen).

| Experiment | Verifier |
|---|---|
| off R3 `&& b.sold + Held(b.hold) <= CAP` | ✗ postcondition `ensures R3_Ok(Pay_(b, n))` |

In the exercise the miss shows in `FillInv`: with `Inv = Safe` two errors, related location
`-L <= s.pos <= L`; counting only the Live slots on both sides, four errors (both halves of
the pos bound, both worst-case conjuncts: pos 7 with a Live bid of 3 and an Old bid of 3 meets
the Live-only count, and filling the Old 3 leaves pos 10 with the Live 3 still resting);
Live-only on the bid side alone, two.

### The ledger

**R4 · `assert (s + [x])[1..] == s[1..] + [x];` plus the recursive call** changes the
**context**. `Total` (like `SPos` and `SCash`) peels off the **first** element, so `Total(s + [x])`
unfolds to `s[0] + Total((s + [x])[1..])`. The assert rewrites that tail as `s[1..] + [x]`, where
the recursive call (the induction hypothesis, made explicit by `{:induction false}`) applies.
Placeholders: `s: seq<nat>`, `x: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |
| off R4 `R4_append(s[1..], x);` | ✗ postcondition `ensures Total(s + [x]) == Total(s) + x` |

`SumsAppend` has two `ensures`; each step's absence fails both (two errors).

**R5 · a lemma call inside the branch where the event happens** changes the **context**: the
lemma's `ensures` holds at exactly those arguments. They must be the terms the function builds
(the guide's `n`, appended to `takings`; in the exercise, the exact record `DoFill` appends to
`fills`), and may read `item` (or `v`) only where the branch guard says the constructor.
Placeholders: `b: Box` whose books balance.

| Experiment | Verifier |
|---|---|
| probe `R4_append(b.takings, b.hold.item.seats);` | ✗ unknown (rejected: destructor 'item' can only be applied to datatype values constructed by 'Has') |
| off R5 `R4_append(b.takings, n);` | ✗ postcondition `ensures Pay_(b, n).sold == Total(Pay_(b, n).takings)` |

In `FillInv`, name the slot first (`var o := Get(s, side, slot);`) and test it as `DoFill` does
(`o.Some? && 0 < q <= o.v.leaves`).

### The run

**R6 · induction over a run defined by its last event** changes the **context**. `Play(b, reqs)`
(like `Run(s, es)`) is `Do(Play(b, p), reqs[|reqs| - 1])` for a nonempty run, with `p` the run
without its last request. The recursive call on `p` gives the fact for `Play(B0, p)`; the last
request must keep it. Here the request keeps it by itself. Placeholders: `reqs: seq<Req>` (a
request: `Reserve(n)`, `Pay(n)` or `Lapse`), `B0` the empty box office.

| Experiment | Verifier |
|---|---|
| off R6 `R6_takings(reqs[..\|reqs\| - 1]);` | ✗ postcondition `ensures forall k :: 0 <= k < \|Play(B0, reqs).takings\| ==> Play(B0, reqs).takings[k] > 0` |

### Worked combination

**W1 · R3 + R5 + R6:** never more than `CAP` seats sold, and the books balance, after every
sequence of requests. Induct on the stronger `W1_Inv` (R3, R6); a `match` on the last request
gives one goal per kind of request, and only the payment needs a lemma (R5); the property then
follows from `W1_Inv` by one call.

| Experiment | Verifier |
|---|---|
| off W1 `W1_run(p);` | ✗ postcondition `ensures W1_Inv(Play(B0, reqs))` · ✗ precondition `requires b.sold == Total(b.takings)` |
| off W1 `R5_books(b, n);` | ✗ postcondition `ensures W1_Inv(Play(B0, reqs))` |
| probe `assert Play(B0, reqs).sold <= CAP;` | ✗ unknown |
| off W1 `W1_run(reqs);` | ✗ postcondition `ensures Play(B0, reqs).sold <= CAP` |

The exercise is W1 with three kinds of event: `Filled` needs `FillInv` (the guide's payment),
`Tick` may call `TickInv` and needs nothing else, `CancelAck` needs nothing (like `Lapse`). Without
the recursive call in `RunInv` the checker shows five errors at the `Tick` case (related locations:
`Safe`'s pos bound and its `NoCross` lines), not the guide's mix: "a precondition for this call
could not be proved" at `TickInv`'s call if that case calls it, "a postcondition could not be
proved on this return path" at `case Tick(mid) => {}` if it does not. Five is where Dafny cuts the
list off (its default error limit per lemma), not the number of missing facts: nothing about the
prefix is known, so every conjunct of `Inv` is missing in every case of the `match`.

## Traps

- **The Old slot can still fill.** An `Inv` that counts only Live quotes fails in `FillInv`: a
  cancel in flight does not stop the exchange from filling the quote first. Count both slots.
- **Never drop a Live quote you cannot cancel.** When the Old slot is busy, a second cancel
  cannot be sent, so the Live quote must stay, killed or not. Replacing it (or setting it to
  `None` on a kill) hides an order that still rests at the exchange: `TickKeeps` fails.
- **Cancel and replace, even an identical quote.** Keeping the Live quote when the new one
  equals it (`if s.bidOld.None? && nb != s.bid then …`) is safe, but it is not the strategy:
  `TickKeeps`' Old-slot line says a free Old slot always receives the Live quote. One error.
- **A kill pulls the quotes.** Leaving the Live quotes resting when killed (they keep filling
  after the loss limit) fails `TickKill`'s second line and `TickNoBid`/`TickNoAsk`. Computing the
  new quote as `None` when killed and moving the Live quote to the free Old slot does it, with
  the same update as every other tick.
- **No quote means `None`, not 0 lots.** When the guard fails, the Live slot is `None`.
  Keeping the room test only in the size (`if room > 0 then Min(Q, room) else 0`) fails
  `TickNoBid` alone; `Some(Quote(mid - 1, 0))` in place of every `None` also fails
  `TickKill`'s second line, `KillTests`' second line and `TickInv` twice (a 0-lot bid at
  `mid - 1` still counts as crossing an ask at or below it): 5 errors.
- **The room counts the Live quote.** It moves to Old and can still fill, so the new size is
  bounded by `L - pos - Lv(bid)`, not `L - pos`.
- **Check the new bid against both asks.** An Old ask from an earlier tick can sit at or below
  `mid - 1` (an Old ask at 99, mid 100). The new ask at `mid + 1` is always above the new bid.
- **The kill test is strict.** `cash + pos * mid < -MAXLOSS`; exactly `-MAXLOSS` still quotes
  (`KillTests`' first line).
- **`Min(Q, room)` is a nat only under `room > 0`.** Written outside the guard as
  `var size: nat := Min(Q, room);` it gives "value does not satisfy the subset constraints of
  'nat'". An untyped `var size := Min(Q, room);` there is an `int` and is fine: only its use
  in `Quote(…, size)` must be under the guard. In the frozen spec a nat is negated as `-(f.qty as int)`; write it that way if you
  need it.
- **A `{}` milestone that verifies is not done.** With the stub's `Inv` = `true`, every lemma
  about `Inv` (the `TickInv` test included) passes. Only `RunSafe` (and `SumsAppend`) show errors until `Inv` is written.
- **Only the first failing `ensures` of a test lemma is reported.** Fix it and the next may
  appear.
- **`{:induction false}` on `SumsAppend` and `RunInv`.** Without it Dafny makes the recursive
  call by itself and both verify without it (measured). Keep the attribute to practice R4 and R6;
  it is outside the frozen spec, so deleting it is allowed.
- **A passing `assert` is a known fact for the lines after it.** Probes are cumulative: run one at
  a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new state with some fields changed | `s.(f := x, g := s.f)`; unnamed fields stay | R1 |
| read an optional value's field | inside `if o.Some? …` / `o.Some? && … o.v …` | R1 |
| a size stored into a `nat` field | `if room > 0 then Some(Quote(px, Min(Q, room))) else None` | R2 |
| an inductive invariant | the safety property plus what may still happen (every resting lot filled) | R3 |
| a head-first sum after an append | `assert (s + [x])[1..] == s[1..] + [x];` then the call on `s[1..]` | R4 |
| a fact about the record a function appends | the lemma call at that exact record, inside its branch | R5 |
| induction over a run defined by its last event | `L(es[..\|es\| - 1]);` then `match es[\|es\| - 1]` | R6 |
| the property from the invariant | `RunInv(es);` in `RunSafe` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
