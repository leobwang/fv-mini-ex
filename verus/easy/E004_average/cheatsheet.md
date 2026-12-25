# E004 · Average without overflow: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `proof fn`, `assert`.
**New here:** the overflow goal of exec arithmetic versus unbounded spec arithmetic (`as int`), and
which facts about `/` and `%` the verifier knows by itself. The guide also uses `nat`, the spec type
of the integers >= 0; E008 (*Powers of two*) is the first exercise that needs it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E004` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; the ✘ line (`a + b < 18446744073709551616`) is the range check that failed | a bound in `requires` (R1), or rearrange so the large value is never formed in that type (R2) |
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the end does not imply that clause | for this exercise: the returned expression is not the floor of the average for some inputs |
| assertion failed | the asserted fact is not known there | the step that would supply it (R2: `by (nonlinear_arith)` for a variable divisor) |

A postcondition about plain arithmetic shows no ✔/✘ tree, only the clause as the verifier sees it,
e.g. `r == (old(a) + old(b)) / 2`: `old(a)` is the parameter `a` as it was passed in.
`18446744073709551616` is `2^64`, one more than `u64::MAX`.

---

## Part 1 · `average`

Statement: return `r: u64` with `r == (a as int + b as int) / 2`, the floor of the average of `a`
and `b`, for **every** pair of `u64` values (there is no `requires`).

### Overflow goals and `int`

**R1 · exec arithmetic and `as int`** change the **goal list**: every exec `+ - *` on a machine
integer adds an overflow goal, here `x + 3 < 2^64`. Spec code (`requires`, `ensures`, `assert`)
computes on `int`, which is unbounded: `x as int + 3` (and even `x + x` in an `assert`) adds no
goal. A `requires` bound discharges the overflow goal. The exercise has no `requires` and its spec
is frozen, so its exec code must never form a value above `u64::MAX` *in `u64`* (a wider type such
as `u128` could hold it). Placeholders: `x: u64` with `requires x <= u64::MAX - 3`.

| Experiment | Verifier |
|---|---|
| off R1 `x <= u64::MAX - 3,` | ✗ overflow `x + 3` · ✘ `x + 3 < 18446744073709551616` |
| probe `assert(x as int + 3 <= u64::MAX);` | ✓ known |
| probe `assert(x + x == 2 * x);` | ✓ known |
| probe `let bad: u64 = x + x;` | ✗ overflow `let bad: u64 = x + x;` · ✘ `x + x < 18446744073709551616` |

The first probe is the overflow goal written as spec: it holds because of the `requires`. The
second is spec arithmetic on `int`, so `x + x` above `u64::MAX` is no problem there; the third is
the same sum in exec code, where nothing bounds `x` enough.

### Division and remainder

**R2 · `/` and `%`** change the **goal**. By a **literal** they are linear arithmetic, which the
verifier does by itself: `x == 2 * (x / 2) + x % 2`, `x % 2 < 2` and `x / 2 + x / 2 <= x` are
known with no step. So an expression built from `/ 2` and `% 2` is proved equal to another one,
and its overflow goals are discharged, without any proof line. On `u64`, `/` and `%` never
overflow. By a **variable** `d` the product `d * (x / d)` is nonlinear, and the verifier does not
connect `x / d` with `x % d` until a step supplies it:
`assert(F) by (nonlinear_arith) requires d > 0;`. Placeholders: `x: nat, d: nat` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == 2 * (x / 2) + x % 2);` | ✓ known |
| probe `assert(x % 2 < 2);` | ✓ known |
| probe `assert(x / 2 + x / 2 <= x);` | ✓ known |
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |
| off R2 `assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires d > 0;` | ✗ postcondition `x == d * (x / d) + x % d,` |

Every divisor in the exercise is the literal `2`, so it needs no step of this kind: once the
returned expression is right and forms no large value, it verifies as written.

## Traps

- **The obvious `(a + b) / 2` is rejected** with "possible arithmetic underflow/overflow" on `a + b`
  (✘ `a + b < 18446744073709551616`): for `a = b = u64::MAX` the sum does not fit (R1).
- **The spec's `a as int + b as int` is not exec code.** It is an `int` and never overflows; copying
  it into the body as `a + b` on `u64` brings the overflow goal back (R1).
- **The halves alone are not enough.** `a / 2 + b / 2` is one too small when `a` and `b` are both
  odd: "postcondition not satisfied".
- **`(a + b) % 2` has the same problem as `(a + b) / 2`:** it still forms `a + b`. Combine the
  remainders `a % 2` and `b % 2` instead.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a sum that cannot overflow (spec) | `a as int + b as int` in `ensures`/`assert` | R1 |
| make an exec `x + k` safe | a bound such as `requires x <= u64::MAX - k` | R1 |
| no bound available | rearrange so no intermediate value exceeds the type, e.g. with `/ 2` and `% 2` | R2 |
| split `x` by 2 | `x == 2 * (x / 2) + x % 2` (known automatically) | R2 |
| the same split by a variable `d > 0` | `assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires d > 0;` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
