# E021 · Distance on nat: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E001: methods with an out-parameter, `ensures`, assignment, `if … else`, and proving
`P || Q` one side per path. **New here:** `nat` (the integers `>= 0`, a subset type of `int`), and
subtraction on `nat`s, whose result is an `int`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E021` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| value does not satisfy the subset constraints of 'nat' | an `int` value (here a difference `x - y`) is stored where a `nat` is expected, and the verifier does not know it is `>= 0` | subtract only where the smaller-from-larger order is known: inside an `if` whose guard says so (R2), or under a `requires` (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path through the method, what the verifier knows at the end does not imply that `ensures` | find the path (which branch of the `if`) and fix the value assigned there |
| out-parameter 'd', which is subject to definite-assignment rules, might be uninitialized at this return point | on some path the method never assigns `d` | assign `d` in every branch |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Dist`

Statement: return `d`, the distance between the naturals `a` and `b`: adding `d` to one of them
gives the other.

### Subtraction on nat

**R1 · `x - y` on two `nat`s** is `int` subtraction: the result is an `int` and may be negative.
Dafny has no saturating subtraction ("monus") on `nat`. Storing the result where a `nat` is
expected (`var n: nat := x - y;`, a `nat` out-parameter, a `nat` argument) adds a **goal**:
`x - y >= 0`, the subset check of `nat`. When it fails the message is "value does not satisfy the
subset constraints of 'nat'". In the guide the result `r` is an `int`, so the goal is written out as
`ensures r >= 0`, and `requires y <= x` puts the fact that proves it in the **context**.
Placeholders: `x y: nat`, the result `r: int`, `ensures r >= 0` and `ensures r + y == x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires y <= x` | ✗ postcondition `ensures r >= 0` |
| probe `var n: nat := x - y;` | ✓ known |
| probe `var m: nat := y - x;` | ✗ unknown (value does not satisfy the subset constraints of 'nat') |

With `y <= x` known, `x - y` fits in a `nat`; `y - x` is `<= 0` there, and the verifier cannot show
it is `>= 0` (it is only when `x == y`).

### A guard that proves the subtraction fits

**R2 · `if y <= x { … }`** changes the **context**: inside the branch the guard is known, so
`x - y` fits in a `nat` there. Before the `if`, and after it, the guard is not known (after it, only
what holds on both paths is). Placeholders: `stock order: nat`, the result `left: nat` (what is
left after the order, or `0` when the order is too big), starting at `0`.

| Experiment | Verifier |
|---|---|
| probe `var early: nat := stock - order;` | ✗ unknown (value does not satisfy the subset constraints of 'nat') |
| probe `assert stock - order >= 0;` | ✓ known |
| off R2 `left := stock - order;` | ✗ postcondition `ensures order <= stock ==> left + order == stock` |
| probe `assert left + order == stock;` | ✗ unknown |

The same subtraction is rejected before the `if` and accepted inside it: the guard is the only
difference. After the `if`, `left + order == stock` holds on one path only.

### Worked combinations

**W1 · R1 + R2:** the times of a train trip, `depart`, `arrive` and `connect`. The ride
`arrive - depart` is an `int` result that `requires depart <= arrive` proves `>= 0` for the whole
method (R1). The wait `connect - arrive` is stored in the `nat` `wait`, and fits only inside
`if arrive <= connect` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `requires depart <= arrive` | ✗ postcondition `ensures ride >= 0` |
| probe `var early: nat := connect - arrive;` | ✗ unknown (value does not satisfy the subset constraints of 'nat') |
| off W1 `wait := connect - arrive;` | ✗ postcondition `ensures arrive <= connect ==> wait + arrive == connect` |
| probe `var total: nat := connect - depart;` | ✓ known |

Inside the branch the context holds both `depart <= arrive` (from the `requires`) and
`arrive <= connect` (from the guard), so `connect - depart` fits as well: the verifier chains the
two facts by itself. Before the `if`, the wait is rejected: nothing orders `arrive` and `connect`.

The exercise combines the two: an `if … else` on which input is larger (R2), and in each branch a
subtraction of the smaller from the larger, which the guard makes fit in the `nat` result (R1). On
each path one side of the ensures' `||` holds (E001 W1).

## Traps

- **There is no saturating "monus" on `nat`.** `a - b` on `nat`s is the `int` difference; storing
  a negative difference in a `nat` is rejected by the subset check ("value does not satisfy the
  subset constraints of 'nat'"), not rounded up to `0`.
- **The error points at the subtraction, not at the `ensures`.** `d := a - b;` with no split gives
  only the subset error, on `a - b`.
- **Swapped branches fail in both.** `if a >= b { d := b - a; } …` subtracts the larger from the
  smaller on each path: one subset error per branch.
- **Every path must assign the out-parameter.** An `if` without `else` gives "out-parameter 'd' …
  might be uninitialized at this return point", plus the postcondition error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a natural number | `x: nat` (an `int` known to be `>= 0`) | R1 |
| subtract two `nat`s into a `nat` | `x - y`, where `y <= x` is known | R1 |
| make `y <= x` known | `requires y <= x`, or inside `if y <= x { … }` | R1, R2 |
| the difference whatever the order | `if a >= b { … a - b … } else { … b - a … }` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
