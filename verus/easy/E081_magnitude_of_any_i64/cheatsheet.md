# E081 · Magnitude of any i64: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E001: `verus! { … }`, `requires`/`ensures`, exec vs spec code, overflow goals on exec
arithmetic, spec arithmetic on `int`, if-expressions. **New here:** what Verus knows about a
signed-to-unsigned cast `x as u64`, the asymmetry of a signed range at its minimum, and choosing the
type an addition is computed in.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E081` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `note: recommendation not met: value may be out of range of the target type` on a cast | the cast's value is unknown, because its operand may not fit the target type | make the operand's range known at the cast: a branch condition or `requires` (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` or unary `-` may leave its type's range | a fact that rules out the bad values (R2), or compute in a type with room (R3) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes exec and spec `-x` as `0 - x`, and a cast whose value it does not know as
`clip(u32, …)` ("`…` forced into the range of `u32`, value unknown when it does not fit"). For an
overflow the bound shown is the first value out of range: for `i32`, `0 - x < 2147483648` means
"`-x` is at most `2^31 - 1`".

---

## Part 1 · `magnitude`

Statement: for any `x: i64`, return `r: u64` with `r == x` when `x >= 0` and `r == -x` when `x < 0`,
both read over `int`. There is no precondition, so `x == i64::MIN` is allowed, and its magnitude
`2^63` fits in `u64` but not in `i64`. `i128` is banned.

### Casting a signed value to unsigned

**R1 · `x as u32` for a signed `x`** changes the **context** only when `x` is known to fit: then
`r == x` is known. For a value that may lie outside `u32`'s range (a negative `x`) the cast's value
is **unknown**: Verus gives it no meaning (it does not assume two's-complement wrapping) and adds
the note "value may be out of range of the target type". So a signed-to-unsigned cast needs
`x >= 0` known at the cast, from a `requires` or a branch condition. Placeholders: `x: i32`, the
result `r == x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires x >= 0,` | ✗ postcondition `r == x` |
| probe `assert((-1i32) as u32 == 0xFFFF_FFFFu32);` | ✗ unknown |

The probe asks for the two's-complement value of the cast, which Rust computes at run time. Verus
does not know it: even for a literal, an out-of-range cast has no value in the proof.

### The minimum has no negation

**R2 · the asymmetry of a signed range** changes the **goal**: `i32` ranges over
`-2^31 ..= 2^31 - 1`, one further below zero than above, so exec `-x` has an overflow goal that
fails at `i32::MIN` even when `x < 0` is known. `-(x + 1)` has none for `x < 0`: `x + 1` lies in
`-2^31 + 1 ..= 0`, and its negation in `0 ..= 2^31 - 1`. The `requires x < 0` is what keeps
`x + 1` itself in range. In spec code the negation of the minimum is a plain `int`. Placeholders:
`x: i32` with `x < 0`, the result `r == -x - 1`.

| Experiment | Verifier |
|---|---|
| off R2 `requires x < 0,` | ✗ overflow `-(x + 1)` · ✘ `x + 1 < 2147483648` |
| probe `let bad: i32 = -x;` | ✗ overflow `let bad: i32 = -x;` · ✘ `0 - x < 2147483648` |
| probe `assert(-(i32::MIN as int) == 0x8000_0000);` | ✓ known |

### Adding in the type that has room

**R3 · the type an addition is computed in** decides its overflow **goal**. After the cast,
`y as u32 + 1` is a `u32` addition, with room up to `2^32 - 1`. The same `+ 1` computed in `i32`
before the cast overflows at `i32::MAX`. So add after widening into the type that has room.
Placeholders: `y: i32` with `y >= 0`, the result `r == y + 1`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = (y + 1) as u32;` | ✗ overflow `let bad: u32 = (y + 1) as u32;` · ✘ `y + 1 < 2147483648` |

The exercise puts the three together at 64 bits: R1 in the nonnegative branch; in the negative
branch R2 to negate safely, R1 to cast the result, and R3 to add back the 1 in `u64`.

## Traps

- **`-i64::MIN` does not fit in `i64`** (R2). The range is `-2^63 ..= 2^63 - 1`; unary `-` gets an
  overflow goal like `+`, `-` and `*`, and it fails at the minimum even inside `if x < 0`.
- **`x as u64` of a negative `x` has an unknown value** (R1). At run time Rust reinterprets the
  bits (two's complement), but Verus does not model that: the proof knows nothing about the result.
  Cast only values known to fit.
- **The `+ 1` must come after the cast** (R3). `(-(x + 1) + 1) as u64` is `(-x) as u64` again, and
  overflows in `i64` at the minimum.
- **`unsigned_abs`, `abs`, `wrapping_neg` and `checked_neg` are not supported** at this Verus
  version: calling them is a compile error ("is not supported"), so there is no library shortcut.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cast a signed value to unsigned, exactly | `x as u64` where `x >= 0` is known (branch or `requires`) | R1 |
| negate a negative value without overflow | `-(x + 1)`, which lies in `0 ..= MAX` | R2 |
| the minimum's magnitude `2^63` | build it in `u64`: `(-(x + 1)) as u64 + 1` | R2, R3 |
| an addition that cannot overflow | compute it in a type with room: cast first, then add | R3 |
| the negation of `i64::MIN` in spec code | `-(x as int)`: an `int`, never overflows | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
