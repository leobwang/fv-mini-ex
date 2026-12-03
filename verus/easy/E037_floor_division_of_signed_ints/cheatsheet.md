# E037 · Floor division of signed ints: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i64` and `int`, `assert`, `if`/`else`
and `return` in exec code. **New here:** exec `/` and `%` on signed integers (Rust's, rounding
toward zero) against spec `/` and `%` on `int` (rounding down), and where the two agree.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E037` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | at that return, what the verifier knows does not imply the clause; here: the exec value differs from the spec's `x / 2` for some `x` | find the `x` where exec and spec division disagree (R1, R2) and handle them in their own branch |
| assertion failed | the asserted fact is not known there; for a literal fact such as `assert(-17i64 / 10 == -1);` it means the fact is false in spec arithmetic | remember that `assert` is spec code: `/` there rounds down (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

A postcondition about plain arithmetic may show no tree, only the clause as the verifier sees it,
e.g. `r == old(x) / 2`: `old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `half_floor`

Statement: for every `x: i64`, return `r: i64` with `r == x / 2`, where `x / 2` in the `ensures`
is spec division on `int`: the floor of `x / 2` (rounded toward −∞), so `-7` gives `-4`.

### Division

**R1 · exec `/` versus spec `/`.** The goal `r == x / 10` is one text with two meanings: in exec
code, `x / 10` on `i64` is Rust's division: it rounds toward zero, so `-17 / 10` is `-1`. In spec
code (`requires`, `ensures`, `assert`) the same text is division on `int`, which rounds down, so
`-17 / 10` is `-2`. This holds even for `i64` literals and variables in an `assert`: spec code
computes on `int`. A postcondition `r == x / 10` about an exec `x / 10` therefore holds only where
the two agree, which is for `x >= 0`. The step is the `requires x >= 0`: it changes the
**context**, adding the fact that restricts `x` to the values where exec and spec division agree.
In the probes, `-17int` is the literal -17 of type `int` and `-17i64` is -17 of type `i64`.
Placeholders: `x: i64`, the divisor `10`.

| Experiment | Verifier |
|---|---|
| off R1 `x >= 0,` | ✗ postcondition `r == x / 10,` |
| probe `assert((-17int) / 10 == -2);` | ✓ known |
| probe `let q: i64 = -17i64 / 10; assert(q == -1);` | ✓ known |
| probe `assert(-17i64 / 10 == -1);` | ✗ unknown |

The second probe computes `q` in exec code (rounding toward zero) and then asks about the stored
value. The third writes the division inside the `assert`, so it is spec division, which gives `-2`.

### Remainder and exact division

**R2 · exec `%` versus spec `%`.** The step is the `requires x % 10 == 0`: it changes the
**context**, adding a fact that restricts `x` to another set of values where exec and spec `/`
agree. In exec code `x % 10` on `i64` takes the sign of `x`: `-17 % 10` is `-7`, and in general
it lies in `-9..=9`. In spec code `x % 10` on `int` always lies in `0..=9`: `-17 % 10` is `3`. The two are `0` for exactly the same `x`, and
for such `x` the division is exact, so exec and spec `/` agree whatever the sign of `x`. Spec `/`
and `%` by a positive literal are linear arithmetic, so the verifier knows all of this by itself;
the only work is choosing where the two meanings meet. Placeholders: `x: i64`, the divisor `10`.

| Experiment | Verifier |
|---|---|
| off R2 `x % 10 == 0,` | ✗ postcondition `r == x / 10,` |
| probe `assert((-17int) % 10 == 3);` | ✓ known |
| probe `let m: i64 = -17i64 % 10; assert(m == -7);` | ✓ known |
| probe `assert(-17i64 % 10 == -7);` | ✗ unknown |

### Worked combinations

**W1 · R2 and a branch on the sign:** the remainder of `x` by 10 the spec's way, from the exec
remainder `m = x % 10`. Where `m` is negative it is exactly 10 below the spec's remainder, so that
branch returns `m + 10` (which cannot overflow: `m > -10`).

| Experiment | Verifier |
|---|---|
| probe `assert(m >= 0);` | ✗ unknown |
| off W1 `return m + 10;` | ✗ postcondition `d == x % 10,` · ✗ postcondition `0 <= d < 10,` · ✘ `d == old(x) % 10` |

The exercise is the quotient's version of the same idea: find where the exec result already
agrees with the spec (R1, R2), and correct it by a constant where it does not.

## Traps

- **Returning `x / 2` directly fails for odd negative `x`** (R1): exec `-7 / 2` is `-3`, the spec's
  is `-4`. Verus reports "postcondition not satisfied" on the `ensures`.
- **`assert` is spec code.** `assert(-7i64 / 2 == -3);` fails even though the exec expression
  `-7i64 / 2` is `-3`: inside `assert` the division is on `int` and rounds down (R1).
- **Testing oddness with exec `x % 2 == 1` misses every negative odd `x`**: there exec `x % 2` is
  `-1` (R2). A branch on `x < 0 && x % 2 == 1` is never taken, and the postcondition fails. Test
  `x % 2 == 0` (or `!= 0`) instead.
- **The correction is applied after dividing.** `x / 2 - 1` cannot overflow, since `x / 2` is at
  least `i64::MIN / 2`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| floor division by `d > 0` in spec code | `x / d` (on `int`, rounds down) | R1 |
| the same in exec code, `x: i64` | `x / d` rounds toward zero: equal to the spec's for `x >= 0` | R1 |
| remainder in spec code | `x % d`, always in `0..d` | R2 |
| remainder in exec code, `x: i64` | `x % d` has the sign of `x`, in `-(d-1)..=d-1` | R2 |
| "the division is exact" in exec code | `x % d == 0` (the same `x` as the spec's `x % d == 0`) | R2 |
| the spec's remainder from the exec one | `if m < 0 { m + d } else { m }` with `m = x % d` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
