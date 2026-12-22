# E145 · A hashed timing wheel fires exactly the due timers and loses none: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the declaration **Rn** there. Toggle
its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, datatypes, sequences, sets and `in`.
**New here:** the state-machine style this topic uses (a state datatype, an invariant `Inv`, a step
function from the old state to the new one), changing several fields of a datatype value at once,
replacing one element of a sequence, and a constant modulus as a slot number.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E145` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value the body returns is not known to satisfy that `ensures` | the related location names the field that is wrong or missing in the update (R1, R2) |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing `ensures`, here the `forall` of `Inv` | a slot still holds a timer that is no longer after `now` (R2) |
| index out of range | the index in `s.slots[k]` or `s.slots[k := v]` is not known to be in `0 .. \|s.slots\| - 1` | take the index `% W` (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| a call to a ghost function is allowed only in specification contexts | the body uses `Pending`, which exists only for the verifier | read the slot instead (R3) |

---

## Part 1 · `Tick`

Statement: a **timer** `Timer(id, due)` must fire at the integer time `due`. The **state**
`St(now, slots, fired)` holds the clock `now`, the wheel `slots`, a sequence of `W = 8` sets of
timers, and `fired`, the timers that fired at time `now`. The **invariant** `Inv(s)` says: there are
`W` slots; a timer in slot `k` has `due % W == k`; and it is due in the window
`now + 1 .. now + W`. `Pending(s)` is the union of the slots, the timers still waiting. `Tick(s)` is
the state one tick later. Its four `ensures`: `Inv` still holds; the clock is one further; a timer
is in `fired` exactly when it was pending and due at the new time (never early, never late); and a
timer is still pending exactly when it was pending and not due then (none is lost). Without the last
one, a `Tick` that empties the whole wheel would pass.

### A new state from the old one

**R1 · a datatype update `g.(f := e1, h := e2)`** changes the **context**: the result has the listed
fields set, and every field not listed is known to equal `g`'s. Values never change in place: the
update is a new value, and `g` inside `e1` and `e2` is still the old one. So a step function can
read the old state in every field of the update, in any order. Placeholders:
`Game(points, level, lives)`; a level-up adds 100 points, raises `level` by one and keeps `lives`.

| Experiment | Verifier |
|---|---|
| off R1 `, level := g.level + 1` | ✗ postcondition `ensures R1_LevelUp(g).level == g.level + 1` |

With the step off, `level` is not listed, so it is known to keep its old value: the `ensures` that
wants a new one fails, and the other two hold.

### Replacing one slot

**R2 · a sequence update `s[k := v]`** changes the **context**: the result has the same length, `v`
at `k`, and every other element equal to `s`'s. It also adds the **goal** that `k` is an index of
`s`. It is a new sequence, and `s` keeps its value. Placeholders: `s: seq<nat>`, an index `k`, and
the new value `0`. For a sequence of sets the value that empties a slot is the empty set `{}`.

| Experiment | Verifier |
|---|---|
| off R2 `r := s[k := 0];` | ✗ postcondition `ensures \|r\| == \|s\| && r[k] == 0` |
| probe `assert r[k] == s[k];` | ✗ unknown |
| probe `r := s[\|s\| := 0];` | ✗ index `r := s[\|s\| := 0];` |

### Which slot

**R3 · `x % m` with a constant `m > 0`** changes the **context**: the remainder is known to lie in
`0 .. m - 1`, also for a negative `x`, so it is a valid index into a sequence of length `m`.
Different numbers can share a remainder (1 and 8 modulo 7), but not two numbers in one window of
`m` consecutive integers. So inside the window `n + 1 .. n + m`, the remainder of `n + 1` belongs to
`n + 1` alone. This is why the wheel works: `Inv` keeps every due time in such a window, so one slot
holds timers with one due time only. Placeholders: `m = 7` (days of the week), integers `n` and `x`.

| Experiment | Verifier |
|---|---|
| off R3 `requires n < x <= n + 7` | ✗ postcondition `ensures x == n + 1` |
| probe `assert 0 <= x % 7 < 7;` | ✓ known |
| probe `assert n % 7 != (n + 1) % 7;` | ✓ known |
| probe `assert (n + 1) % 7 == n % 7 + 1;` | ✗ unknown |

The second probe says that a day and the day after it never share a slot. The last one is false when
`n % 7 == 6`: the remainder wraps around to 0. Add first, then take the remainder.

### Worked combination

**W1 · R1 + R2 + R3:** a street has `D = 3` rubbish bins, and on day `d` the truck empties bin
`d % D`. `Street(day, bins, load)` holds the day, the number of bags in each bin and what the truck
took last. Name the bin (R3), then one update moves to the next day, reads the load from the old
bins, and empties that bin (R1, R2). Nothing is proved by hand: the `ensures` follow from the body.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= k < \|r.bins\|;` | ✓ known |
| probe `assert r.day < \|r.bins\|;` | ✗ unknown |
| off W1 `, bins := r.bins[k := 0]` | ✗ postcondition `ensures forall j :: 0 <= j < D ==>` |

The exercise has the same shape with one difference: the truck empties the bin of the day it starts
from, while `Tick` fires the timers of the time it moves **to**.

## Traps

- **Old time or new time.** `s.now % W` is the slot of the time that has already passed. With it, two
  `ensures` fail: `Inv(Tick(s))` (timers due at the new time stay in the wheel) and the one about
  `fired`.
- **`s.now % W + 1` is not `(s.now + 1) % W`.** At `s.now % W == 7` the first is 8, "index out of
  range"; the second wraps to 0 (R3).
- **Read the slot from the old state.** If you empty the slot first, `var e := s.(slots := …);`, and
  then set `fired` from `e.slots[k]`, nothing fires, and the `ensures` about `fired` fails. In one
  update of `s` this cannot happen, because every right-hand side reads the old `s` (R1).
- **Empty one slot, not the wheel.** `slots := seq(W, i => {})` keeps `Inv`, moves the clock and fires
  the right timers. Only the last `ensures`, no timer is lost, rejects it.
- **`Pending` is ghost.** Using it in the body is rejected before verification ("a call to a ghost
  function is allowed only in specification contexts"). Reading every waiting timer is also what the
  wheel is there to avoid: the due ones are exactly one slot.
- **One error can hide others.** A failed `ensures` is assumed for the ones after it. The stub `s`
  gets one error, on the clock, although it also fires the wrong timers. Fix it, then read the next.
- **`s[k := v]` is an expression, `a[k] := v` a statement.** A sequence is a value, so
  `slots := s.slots[k] := {}` does not parse.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. In this exercise, though, no proof text is needed: an error means the body is wrong.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new state with some fields changed | `s.(f := e1, g := e2)` | R1 |
| keep a field | do not list it in the update | R1 |
| replace one element of a sequence | `s[k := v]` | R2 |
| empty one slot of a sequence of sets | `s[k := {}]` | R2 |
| a slot number for any integer time | `t % W` (in `0 .. W - 1`, also for negative `t`) | R3 |
| the slot of the next time | add first, then take `%` | R3 |
| one slot, one due time | due times lie in one window of `W` consecutive integers | R3 |
| name a value inside a function body | `var k := e;` before the result expression | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
