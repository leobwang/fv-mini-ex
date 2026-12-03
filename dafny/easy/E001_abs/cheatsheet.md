# E001 · Absolute value: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** reading code: `int` values and the operators `+ - < <= > >= == && || !`. In Dafny `int`
is unbounded (no overflow), so `-x` is always the mathematical negation. **New here:** methods with
an out-parameter and `ensures`, assigning the out-parameter, and `if … else`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E001` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path through the method, what the verifier knows at the end does not imply that `ensures` | find the path (which branch of the `if`) and fix the value assigned there |
| out-parameter 'y', which is subject to definite-assignment rules, might be uninitialized at this return point | on some path the method never assigns `y` | assign `y` in every branch |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Abs`

Statement: return `y`, the absolute value of `x`: `y` is not negative, and `y` is `x` or `-x`.

### The method and its result

**R1 · `method M(x: int) returns (r: int) ensures Q` and `r := e;`** The `ensures` lines
(**postconditions**) are the **goal list**: each must hold at the end of the method, about the
final value of the out-parameter `r` (and the input `x`). An assignment `r := e;` changes the **context**: afterwards the verifier
knows `r == e`, and it forgets what `r` was before. (`requires P` would add `P` to the context at
the start; Abs has none.) Placeholders: `x: int`, the result `r`, `ensures r == x + 1` and
`ensures r > x`.

| Experiment | Verifier |
|---|---|
| probe `assert r == x;` | ✓ known |
| off R1 `r := r + 1;` | ✗ postcondition `ensures r == x + 1` |
| probe `assert r == x + 1;` | ✓ known |

Without the step, `r == x` at the end, so both `ensures` are false, yet only the first is reported:
after a failure the verifier assumes that `ensures` and goes on, and `r == x + 1` gives `r > x`.

### Splitting on a condition

**R2 · `if c { A } else { B }`** changes the **context**: inside `A` the verifier knows `c`, inside
`B` it knows `!c`. Each way through the method is a separate **path**, and every `ensures` is proved
on each path. After the `if`, it knows only what holds on both paths. Braces are required; parentheses
around `c` are not. Placeholders: `x: int`, `r` starts as `x`, the guard `x < 0`.

| Experiment | Verifier |
|---|---|
| probe `assert r >= 0;` | ✗ unknown |
| probe `assert -x > 0;` | ✓ known |
| off R2 `r := 0;` | ✗ postcondition `ensures r >= 0` |
| probe `assert x >= 0;` | ✓ known |
| probe `assert r == 0;` | ✗ unknown |

Before the `if`, `r >= 0` is unknown (x may be negative); inside the branches the guard and its
negation are known; after the `if`, `r == 0` holds on one path only, so it is unknown.

### Worked combinations

**W1 · R1 + R2:** clamp `x` into the closed range 0 to 10. Dafny chains comparisons:
`ensures 0 <= r <= 10` means `0 <= r && r <= 10`. The second `ensures` is a disjunction:
`r == x || r == 0 || r == 10`. On each path one side of `||` is enough, and different paths may prove
different sides, just as Abs's `y == x || y == -x`.

| Experiment | Verifier |
|---|---|
| off W1 `if r < 0 { r := 0; }` | ✗ postcondition `ensures 0 <= r <= 10` |
| probe `assert 0 <= r;` | ✓ known |
| probe `assert r == x \|\| r == 0;` | ✓ known |
| off W1 `if r > 10 { r := 10; }` | ✗ postcondition `ensures 0 <= r <= 10` |
| probe `assert r == 10;` | ✗ unknown |

After the first `if`, the verifier knows the disjunction `r == x || r == 0` (one side per path),
but not which side holds.

The exercise combines the two: an `if … else` on the sign of `x` (R2), an assignment to `y` in each
branch (R1), and on each path one side of the `||` (W1).

## Traps

- **Every path must assign the out-parameter.** A branch without `y := …` gives "out-parameter 'y'
  … might be uninitialized at this return point", plus postcondition errors on that path (here on
  both `ensures`).
- **Only the first failing `ensures` on a path may be reported.** After an error the verifier assumes
  that clause; fix it and the next one can appear.
- **`int` is unbounded.** `-x` never overflows; there is no `INT_MIN` case as in C.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a method with a result | `method M(x: int) returns (r: int)` | R1 |
| a promise about the result | `ensures Q` (may mention `x` and `r`) | R1 |
| set the result | `r := e;` | R1 |
| two cases | `if c { … } else { … }` (braces required) | R2 |
| prove `P \|\| Q` | make one side true on each path | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
