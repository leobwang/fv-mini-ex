# E128 · Earliest legal ACT: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E046: ghost predicates (specs may use them, code may not). Dafny basics: methods with
out-parameters, `requires`/`ensures`, `if` statements, datatypes and `const`. **New here:** a
running maximum built with `if` statements, and a minimality postcondition ("no earlier value
works"), on a cycle-counter timing model.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E128` checks that. A probe that is not an
`assert` (W1's `t := t + 1;`) is a broken alternative: its row lists what it breaks.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: `ensures CanAct(b, now, t)`, and a line of `CanAct`) | the answer is too early: it is below the bound on that line of `CanAct` | raise `t` to that bound with one more `if` (R1) |
| a postcondition could not be proved on this return path (+ related location: the `forall` ensures) | the answer is legal but late: some earlier cycle is legal too | make `t` exactly the largest bound, not more (R2) |
| out-parameter 't', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub: no path assigns `t` | assign `t := now;` first |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | rejected before verification: code tested the ghost `CanAct` (a `while !CanAct(…)` search loop), so the loop body became ghost | compute the bounds directly; `CanAct` belongs in the `ensures` only |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `EarliestAct`

Statement: a DRAM bank opens a row with **ACT** (activate) and closes it with **PRE** (precharge).
Time is a `nat` cycle counter. The timing rules are a named JEDEC subset, scaled down (not real
DDR4/HBM cycle counts):

| Rule | Meaning | Bound on the ACT cycle `t` |
|---|---|---|
| now | a command cannot issue in the past | `t >= now` |
| tRP = 4 | PRE to the next ACT, same bank (the row must finish closing) | `t >= lastPre + tRP` |
| tRC = 12 | ACT to the next ACT, same bank (a whole row cycle) | `t >= lastAct + tRC` |

`Bank(lastAct, lastPre)` holds the cycles of the bank's last ACT and last PRE. `CanAct(b, now, t)` is
the three bounds together. `EarliestAct(b, now)` returns the **first** legal cycle: `CanAct` holds
at `t`, and at no `u` with `now <= u < t`. The second clause rules out "wait forever": any large
enough `t` satisfies the first.

The record may hold any values. In a history where the last PRE was itself legal (at least
tRAS = 8 cycles after the last ACT), `lastPre + tRP >= lastAct + tRAS + tRP = lastAct + tRC`, so
tRC never binds; it does here, and real parts may have tRC larger than tRAS + tRP, which is why
controllers check both.

### A running maximum

**R1 · `if t < x { t := x; }`** changes the **context**: afterwards the verifier knows `t >= x`, that
`t` is still at least its old value, and that `t` is either its old value or `x`. Started at
`t := a`, it leaves `t` the larger of `a` and `x`. Dafny has no built-in `max`; one such line per
bound builds the maximum of any number of bounds, in any order. Placeholders: `a x: int`, the
out-parameter `t`.

| Experiment | Verifier |
|---|---|
| off R1 `if t < x { t := x; }` | ✗ postcondition `ensures t >= a && t >= x` |
| probe `assert t == a \|\| t == x;` | ✓ known |
| probe `assert t == x;` | ✗ unknown |

The first probe is what R2 needs: the maximum *is* one of the bounds.

### "No earlier value works"

**R2 · `ensures forall u: nat :: u < t ==> !Ok(a, x, u)`** (minimality) changes the **goal list**: one
more goal, about every earlier value. The verifier takes an arbitrary `u < t` and must find a rule
of `Ok` that `u` breaks (`!Ok` of a conjunction is "some conjunct fails"). Being at or above every
bound does not give that: `a + x` is legal too, and late. What gives it is `t` **equal** to one of
the bounds, so every `u < t` is below that bound. In the guide `Ok(a, x, t)` is `t >= a && t >= x`.
Placeholders: `a x t: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires t == a \|\| t == x` | ✗ postcondition `ensures forall u: nat :: u < t ==> !Ok(a, x, u)` |
| probe `assert Ok(a, x, a + x);` | ✓ known |
| probe `assert t > 0 ==> !Ok(a, x, t - 1);` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** a pedestrian light. The walk signal may start at tick `t` when `t >= now` and
`t >= lastRed + CLEAR` (`CLEAR = 5` ticks after the car light turned red). `W1_first_walk` starts at
`now` and raises `t` to the one timing bound (R1); then `t` is legal and equal to one of the two
bounds, so both postconditions verify with no further step (R2).

| Experiment | Verifier |
|---|---|
| off W1 `if t < l.lastRed + CLEAR { t := l.lastRed + CLEAR; }` | ✗ postcondition `ensures CanWalk(l, now, t)` |
| probe `t := t + 1;` | ✗ postcondition `ensures forall u: nat :: now <= u < t ==> !CanWalk(l, now, u)` |

Without the raise, `t = now` may be too early (first postcondition). One tick too late, the tick
before is legal (second postcondition). The exercise is W1 with one more bound, so one more `if`.

## Traps

- **Start at `now`, not at `0`.** `t := 0;` followed by the two raises fails the first postcondition
  on the `t >= now` line of `CanAct`: `now` is a bound like the other two.
- **Every bound needs its own raise.** Leaving out one `if` fails `ensures CanAct(b, now, t)`, and the
  related location names the line of the bound that was skipped. Do not drop the tRC rule because a
  legal history would imply it: the record here may hold any values.
- **An `if` / `else if` chain is not a maximum.** "If the ACT bound is above `now` take it, else if
  the PRE bound is, take that" stops at the first bound above `now` and may miss a larger one: the
  first postcondition fails on the skipped bound's line. Use separate `if` statements.
- **Legal is not enough.** `t := now + b.lastPre + tRP + b.lastAct + tRC;`, or `<=` with `+ 1` in the
  ifs, gives a legal cycle that is too late: the `forall` postcondition fails. `t` must equal the
  largest bound.
- **`CanAct` is ghost.** A search loop `while !CanAct(b, now, t) { t := t + 1; }` is rejected before
  verification ("assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context"). Compute the bounds directly.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the larger of `t` and a bound `x` | `if t < x { t := x; }` | R1 |
| the largest of several bounds | `t := first;` then one `if t < x { t := x; }` per bound | R1 |
| "t is legal" | `ensures P(t)` | |
| "t is the first legal value at or above lo" | `ensures forall u: nat :: lo <= u < t ==> !P(u)` | R2 |
| what makes the minimality goal verify | `t` legal and equal to one of the bounds | R2 |
| the first legal tick under lower bounds | start at `now`, raise to each bound | W1 |
| ACT timing in this topic | `t >= now`, `t >= lastPre + tRP` (4), `t >= lastAct + tRC` (12) | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
