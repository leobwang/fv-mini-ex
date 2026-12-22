# M293 · A collision impulse conserves momentum and never creates energy: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_share_small`, R2 `R2_any_strip` and `R2_two_strips`, R3 `R3_exact`,
R4 `R4_only_if`, R5 `R5_witness`, W1 `W1_cut`, W2 the method `W2_cut`). Toggle its step and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, `if`, `assert`.
**New here:** moving a nonlinear fact (one with products or quotients of variables) into a lemma of
its own, on few variables; a parameter in place of a complicated term; exact division by a
variable; a lemma call that is allowed only in one case; a lemma that returns a witness.

**Symbols.** All numbers are integers. Body 1 is on the left, body 2 on the right.

| Name | Meaning |
|---|---|
| `m1`, `m2` | the masses, `> 0` |
| `p1`, `p2` | the momenta, mass times velocity `v1`, `v2` (positive: to the right) |
| `en`, `ed` | the restitution is `e = en / ed`, with `0 <= en <= ed` and `ed > 0` |
| `Params(..)` | these conditions on the masses and on `en`, `ed` |
| `Closing(..)` | `d = m2 * p1 - m1 * p2`, which is `m1 * m2 * (v1 - v2)`: positive when the bodies approach |
| `Impulse(..)` | `J`: 0 if `d <= 0`, otherwise `((ed + en) * d) / (ed * (m1 + m2))`, rounded down |
| `Ke2(..)` | `p1 * p1 * m2 + p2 * p2 * m1`, the kinetic energy times `2 * m1 * m2` |
| `RoundedUp(j, ..)` | `j` is the same quotient, rounded up |

The collision takes `J` from `p1` and adds it to `p2`. Two examples:

| `p1, p2` | `m1, m2` | `e` | `d` | `J` | new momenta | `Ke2` before, after |
|---|---|---|---|---|---|---|
| 6, 0 | 2, 1 | 1/2 | 6 | 18 / 6 = 3 | 3, 3 | 36, 27 |
| 5, 1 | 1, 1 | 1 | 4 | 8 / 2 = 4 | 1, 5 | 26, 26 |

The second is Newton's cradle: equal masses, `e = 1`, and the momenta are exchanged.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M293` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Verification out of resource (`Name`) | the verifier gave up on that lemma or method. In this problem it usually means that a nonlinear fact is missing. The error points at the name, not at the hard line. Exception: in `RoundingUpGains` with an empty body, it only means that the results have no values yet | put the fact into its own lemma and call it (R1, R2, R3). `RoundingUpGains`: assign the numbers (R5) |
| Verification of `Name` timed out after 30 seconds (the limit can be increased …) | the same, only by the clock | the same; do not raise the limit |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`, or the `ensures` is false for the values you return | the missing call (R4), or other values (R5) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the called lemma's `requires` is not known at these arguments | move the call into the case where it holds (R4, W1) |
| out-parameter 'p2', which is subject to definite-assignment rules, might be uninitialized at this return point | a result was never assigned | assign it (R5) |
| ghost variables such as j are allowed only in specification contexts | compiled code uses a value that came from a ghost function | repeat the function's formula in code (W2) |

---

## Part 1 · `EnergyNeverCreated`

Statement: for all allowed parameters, `Ke2` after the impulse is at most `Ke2` before. On paper,
with `s = m1 + m2`, an impulse `j` changes `Ke2` by `j * (s * j - 2 * d)`. Without rounding,
`j = (1 + e) * d / s <= 2 * d / s`, so the bracket is `<= 0`. Rounding down makes `j` smaller but
not negative, so the sign stays. The verifier does not find this in one go: the goal mixes a
quotient, squares and six variables.

### The fact about the quotient

**R1 · a fact about a quotient, as a lemma on a few plain variables** changes the **goal**: the
verifier has only these variables to look at. The guide's `Share(x, g, h)` is the part `g / h` of a
length `x`, rounded down. For `g <= h` it is at most `x`. The proof has three moves, with
`n = g * x` and `j = n / h`:

1. what a quotient means: `n == h * j + n % h`, and `0 <= n % h`, so `h * j <= n`;
2. multiply the comparison `g <= h` by `x`: `MulLe(g, h, x)` gives `n <= h * x`;
3. cancel `h` from `h * j <= h * x`: if `j` were at least `x + 1`, then `MulLe(x + 1, j, h)` would
   give `h * j >= h * (x + 1)`, a contradiction.

The verifier can find move 1 or move 3 by itself, but not both, and not move 2. Writing all three
means the proof does not depend on that. Placeholders: `x > 0`, `0 <= g <= h`, `h > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `MulLe(g, h, x);` | ✗ out of resource `lemma R1_share_small` |
| probe `assert h * j <= h * x;` | ✓ known |

In the exercise the divisor is a product, `ed * s`, and only `ed` is cancelled. Regroup it first:
`assert q * j == ed * (s * j);`.

### The fact about the squares

**R2 · a parameter in place of a complicated term** changes the **goal**. `R2_any_strip` says that
cutting a strip of width `j` off `k` square sheets of side `x` makes their area no larger, for
**any** `j` from `0` to `2 * x`. It does not say where `j` comes from, so there is no quotient in its
goal, and an empty body proves it. `R2_two_strips` then uses it for a `j` that is a sum of two
rounded quotients. Without the call, the quotients, their definitions and the squares are in one
goal, and the verifier gives up. Placeholders: `Area(k, x) = k * x * x`, two shares `g / h` and
`f / e`, each at most 1.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= Share(x, g, h) + Share(x, f, e) <= 2 * x;` | ✓ known |
| off R2 `R2_any_strip(k, x, Share(x, g, h) + Share(x, f, e));` | ✗ out of resource `lemma R2_two_strips` |

### Worked combination

**W1 · R1 + R2 under a condition:** the sheets have side `a - b`, which may be negative. Then
`Share` is 0 and there is nothing to do. For the other case, both calls stand under `if x > 0`. The
first call's `ensures` are the second call's `requires`.

| Experiment | Verifier |
|---|---|
| probe `R1_share_small(x, g, h);` | ✗ precondition `requires x > 0 && 0 <= g <= h && h > 0` |
| off W1 `R1_share_small(x, g, h);` | ✗ out of resource `lemma W1_cut` |

The probe is the same call before the `if`. `EnergyNeverCreated` has W1's shape, with `d` for `x`.

## Part 2 · `EqualMassesSwap`

Statement: for `m1 = m2 = m`, `en = ed` and `p1 > p2`, the impulse is exactly `p1 - p2`: the division
has no remainder.

**R3 · an exact division** changes the **context**. The verifier does not cancel a variable divisor
by itself. Name the divisor `m`, state the numerator as `x * m` in an `assert`, and call the given
`DivModUnique(x * m, m, x, 0)`: its `ensures` says `(x * m) / m == x`. Placeholders: the divisor
`m = b * a` with `a, b > 0`, and the numerator `a * (b * x)`.

| Experiment | Verifier |
|---|---|
| probe `assert (x * m) / m == x;` | ✗ out of resource `lemma R3_exact` |
| off R3 `DivModUnique(x * m, m, x, 0);` | ✗ out of resource `lemma R3_exact` |

## Part 3 · `Resolve`

Statement: return the momenta after the impulse. The first `ensures` fixes `q1` as
`p1 - Impulse(..)`, the second one (momentum is conserved) then fixes `q2`. The energy clause and the
swap clause are the two lemmas above.

**R4 · a lemma call inside `if c { … }`** changes the **context**: `c` is known at the call, so a
`requires` that holds only in this case can be proved. After the block the verifier knows
`c ==> (the ensures)`, which is the shape of the goal. Placeholders: `m >= 0`, and `c` is `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `R3_exact(x, 1, m);` | ✗ precondition `requires a > 0 && b > 0` |
| off R4 `R3_exact(x, 1, m);` | ✗ postcondition `ensures m > 0 ==> (1 * (m * x)) / (m * 1) == x` |

**W2 · R4 + W1 in a method:** `Share` is ghost, so the code repeats its formula, with the same case
split. The verifier unfolds `Share` and sees the same number. The area clause comes from `W1_cut`,
and the last clause from `R3_exact`, called only when `g == h` and `x > 0`.

| Experiment | Verifier |
|---|---|
| off W2 `if x > 0 { j := (g * x) / h; }` | ✗ postcondition `ensures y == a - b - Share(a - b, g, h)` |
| probe `assert j == Share(x, g, h);` | ✓ known |
| off W2 `W1_cut(k, a, b, g, h);` | ✗ out of resource `method W2_cut` |
| off W2 `R3_exact(x, 1, h);` | ✗ out of resource `method W2_cut` |

## Part 4 · `RoundingUpGains`

Statement: there is a collision for which the quotient, rounded up instead of down, increases `Ke2`.
So with the wrong rounding, two bodies that approach can leave the collision with more energy than they
brought. (Bodies that do not approach are not affected: their impulse is 0.)

**R5 · a lemma with out-parameters** (`lemma L() returns (a: int, b: int)`) changes the **goal**.
"There are numbers with this property" is stated by returning them. The `ensures` speak about the
values you assign, and the verifier only evaluates them. Each `ensures` is a goal of its own, so a
wrong guess tells you which one it breaks. The guide's example: halving two numbers separately,
rounding down, can lose something. Its first line, `a, b := 1, 2;`, is a wrong guess, which the
step overwrites. The last probe is a guess that breaks the other `ensures`.

| Experiment | Verifier |
|---|---|
| off R5 `a, b := 1, 3;` | ✗ postcondition `ensures (a + b) / 2 > a / 2 + b / 2` |
| probe `assert (a + b) / 2 == 2 && a / 2 + b / 2 == 1;` | ✓ known |
| probe `a, b := 0, 1;` | ✗ postcondition `ensures a > 0 && b > 0` |

In the exercise, look for the numbers on paper. The change of `Ke2` is `j * (s * j - 2 * d)`, so a
gain needs `s * j > 2 * d`.

## Traps

- **"Out of resource" does not mean "false", and it does not name the hard line.** Here it is the
  normal message for a missing nonlinear fact. Do not raise the limit.
- **Nonlinear proofs can verify by luck.** The verifier may find a fact in one version of a proof
  and give up after a harmless change. If a proof verifies without a step of the SKELETON, that is
  correct, but keep the step: then the proof does not depend on the search.
- **The same facts written as asserts inside `EnergyNeverCreated` are fragile.** All six variables
  and the squares stay in view. One such version verified, and adding two more true asserts to it
  gave "out of resource". The boundary of a lemma hides what a fact does not need.
- **State the quotient helper on `d`, `s`, `en`, `ed`,** not on masses and momenta. At the call you
  pass `Closing(..)` and `m1 + m2`.
- **Regroup before you cancel.** `(ed * s) * j` and `ed * (s * j)` are equal, but `MulLe` speaks
  about the second form only.
- **`Impulse` has two cases.** Code that always computes the quotient is wrong for `d <= 0`: bodies
  that move apart would be pulled together. The first `ensures` of `Resolve` fails.
- **Rounded up is not `Impulse(..) + 1`** when the division is exact. `RoundedUp` asks for the
  smallest `j` with `j * q >= n`, so an exact quotient stays as it is.
- **`{:isolate_assertions}` on `RoundingUpGains` is part of the spec.** Dafny then proves each
  `ensures` in a separate run of the solver, so a wrong guess is reported on the `ensures` it breaks.
  Without the attribute, the wrong guess `1, 0, 1, 1, 0, 1, 1` ended in some runs with "out of
  resource" instead, which names no `ensures`. Correct numbers verified either way. You do not have
  to do anything about it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what a quotient `j = n / q` means, `q > 0` | `assert n == q * j + n % q;` (and `0 <= n % q < q` is known) | R1 |
| multiply `a <= b` by `c >= 0` | `MulLe(a, b, c);` | R1 |
| cancel `c > 0` from `c * a <= c * b` | `if a > b { MulLe(b + 1, a, c); }` | R1 |
| a fact about squares of a complicated term | a lemma for any `j`, with bounds on `j` as `requires`; pass the term at the call | R2 |
| `n / q` without a remainder | `assert n == x * q; DivModUnique(x * q, q, x, 0);` | R3 |
| a lemma whose `requires` holds only in one case | `if c { L(..); }` | R4, W1 |
| a ghost function's value in code | repeat its formula, with its case split | W2 |
| "there are numbers such that …" | `lemma L() returns (a: int, b: int) ensures …` and `a, b := 1, 3;` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
