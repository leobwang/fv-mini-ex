# E005 · Saturating add: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` as an expression and early
`return`, `u32`/`u64`, arithmetic in spec code on `int`. **New here:** the overflow and underflow
goals of exec `+` and `-`, the constant `u64::MAX` (usable in exec code and in specs), and
rearranging an overflow test so that it cannot overflow itself.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E005` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on an exec `x + y`) | nothing in the context rules out `x + y` going above the type's maximum | test first, with a comparison that cannot overflow (R2) |
| possible arithmetic underflow/overflow (on an exec `c - y`) | nothing in the context rules out `y > c`, so the result could go below 0 | a fact `y <= c`: a `requires`, an earlier test, or `c` the type's maximum (R1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | some path returns a value that clause rules out | the branch that handles that case (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree, `old(x)` is the parameter `x` as it was passed in. Verus writes `u64::MAX` as
`18446744073709551615` and `u32::MAX` as `4294967295`, and an overflow check on `u32` as
`x + y < 4294967296`.

---

## Part 1 · `sat_add`

Statement: for `a, b: u64`, return `a + b` when the integer `a + b` is at most `u64::MAX`
(`2^64 - 1`), and `u64::MAX` otherwise.

### Safe subtraction

**R1 · an exec subtraction `c - y`** changes the **goal list**: on an unsigned type it adds an
underflow goal, "the result is not below 0", so the context must contain `y <= c`. In the guide a
`requires` supplies it. When `c` is the type's maximum, as in `u32::MAX - y`, the fact `y <= c`
holds for every `y` of that type, so that subtraction never underflows and needs nothing.
Placeholders: `cap, used: u32` with `requires used <= cap`.

| Experiment | Verifier |
|---|---|
| off R1 `used <= cap,` | ✗ overflow `cap - used` · ✘ `0 <= cap - used` |
| probe `let bad: u32 = used - cap;` | ✗ overflow `let bad: u32 = used - cap;` · ✘ `0 <= used - cap` |
| probe `let full: u32 = u32::MAX - used;` | ✓ known |

### A test that cannot overflow

**R2 · `if y <= c - x { … x + y … }`** changes the **context** of each branch. The test
`x + y <= c` written in exec code is itself an overflowing `+`. Moved to the other side,
`y <= c - x` is safe by R1 and means the same thing. After it, the branch that adds knows
`x + y <= c` (as integers), so its `+` cannot overflow, and the code after the branch knows
`x + y > c`. Placeholders: a buffer length `len`, a growth `n` and a capacity `cap`, all `u32`,
with `requires len <= cap`; the buffer grows only when it fits.

| Experiment | Verifier |
|---|---|
| probe `if len + n <= cap { return len + n; }` | ✗ overflow `len + n` · ✘ `len + n < 4294967296` |
| off R2 `if n <= cap - len { return len + n; }` | ✗ postcondition `len + n <= cap ==> r == len + n` · ✘ `r == old(len) + old(n)` |
| probe `assert(len + n > cap);` | ✓ known |

The last probe sits after the step: execution only gets there when the test was false, so the
verifier knows the sum (as an integer) is above `cap`. In the exercise the capacity is `u64::MAX`,
so no `requires` is needed for the subtraction.

## Traps

- **In the `ensures`, `a + b` is an `int`**, so `a + b > u64::MAX` is a real condition there. In the
  body, `a + b` is a `u64` addition, and the verifier asks for proof that it does not overflow.
- **Testing for overflow by computing the sum overflows.** `if a + b > u64::MAX` in exec code fails
  on the `a + b` in the test. Rearrange so that only a subtraction from `u64::MAX` appears (R2).
- **`u64::MAX - b` is always safe; `b - a` or `a - b` is not** (R1). Subtract from the maximum.
- **`>=` instead of `>` also verifies.** When `a + b == u64::MAX`, both branches return the same
  value.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a subtraction that cannot underflow | `c - y` with `y <= c` known (a `requires`, a test) | R1 |
| the largest `u64` / `u32` | `u64::MAX` / `u32::MAX` (exec and spec) | R1 |
| a subtraction from the maximum: always safe | `u64::MAX - b` | R1 |
| "does `x + y` fit under `c`?" without overflow | `y <= c - x` (with `x <= c`) | R2 |
| what the adding branch knows | `x + y <= c`, as integers | R2 |
| what the other branch knows | `x + y > c`, as integers | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
