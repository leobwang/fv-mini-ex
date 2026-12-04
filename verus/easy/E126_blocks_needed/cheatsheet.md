# E126 · KV blocks for a sequence: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u32`/`u64`, `spec fn`.
**New here:** the overflow goal of an exec `+` and a test that removes it, what the verifier knows
about `/` and `%` by a literal (and does not know by a variable), and the topic's block count
`blocks(len)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E126` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; the tree shows the bound not proved (`x + 7 < 4294967296` ✘) | a test before the `+` (R1), a `requires` bound (W1), or a formula that adds nothing to the large value (R2) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing case in the code, such as the round-up when there is a remainder (W1) |
| assertion failed | the asserted fact is not known there, e.g. the division equation for a variable divisor | a `vstd::arithmetic::div_mod` lemma (not needed here: the exercise divides by a literal) |

In the ✔/✘ tree `old(len)` is the parameter `len` as it was passed in.

---

## Part 1 · `blocks_needed`

Statement: vLLM's paged KV cache stores the keys and values of a sequence in blocks of `B = 16`
tokens. A sequence of `len` tokens occupies `blocks(len) = (len + 15) / 16` blocks, which is
`len / 16` rounded up (`/` on `int` in a spec fn is floor division): 0 blocks for `len = 0`, 1 for
`len = 1..16`, 2 for `len = 17..32`. Return `blocks(len)` for every `u64` `len`, with no
precondition. Every KV-cache and scheduler problem of this topic reuses `blocks`.

### Overflow in the obvious formula

**R1 · exec `+`** changes the **goal list**: it adds the goal that the sum stays in its type's
range, `x + 7 < 2^32` for a `u32`, which fails for the 7 largest values. The goal is on the `+`
itself, so dividing the sum afterwards does not help: `(x + 7) / 8` overflows too. A test before the
addition removes the goal: after `if x > 0xFFFF_FFF8 { return …; }` the verifier knows
`x <= 0xFFFF_FFF8`. Placeholders: `x: u32`; for large `x` the function returns `u32::MAX`
instead.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = (x + 7) / 8;` | ✗ overflow `let bad: u32 = (x + 7) / 8;` · ✘ `x + 7 < 4294967296` |
| off R1 `return 0xFFFF_FFFF;` | ✗ overflow `x + 7` · ✘ `x + 7 < 4294967296` |

The probe sits before the test, which is why it fails. The exercise's spec cannot be changed, so
it has no `requires` to bound `len`, and its answer at `len = u64::MAX` is a real number of
blocks, not a cap: there the formula must avoid the `+ 15` altogether (R2).

### Division and remainder by a literal

**R2 · exec `/` and `%` by a literal** change the **context**: for `x / 8` and `x % 8` the
verifier knows `x == 8 * (x / 8) + x % 8` and `0 <= x % 8 < 8`. So `x / 8 <= u32::MAX / 8`, and
`x / 8 + 1` cannot overflow. Neither operation adds an overflow goal, only "the divisor is not 0",
which holds for `8`. By a **variable** `d > 0` the verifier knows only the bounds
`0 <= x % d < d` and `x / d <= x`, not the equation. Placeholders: `x: u32`, `d: u32` with
`d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == 8 * (x / 8) + x % 8);` | ✓ known |
| probe `assert(x % 8 < 8);` | ✓ known |
| probe `assert(x / 8 <= 0x1FFF_FFFF);` | ✓ known |
| probe `assert(x % d < d);` | ✓ known |
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |

The equation is what links the floor quotient to the rounded-up one, so with a literal divisor
the exercise needs no proof text at all. Exec `/` on unsigned integers agrees with spec `/` on
`int`, so `len / 16` in code means the same as `len / 16` in an `ensures`.

### Worked combinations

**W1 · R1 + R2:** round `x` up to a multiple of 8, `round8(x) = 8 * ((x + 7) / 8)`. Start from `x`
rounded down, `x - x % 8`, which is `8 * (x / 8)` by R2, and add 8 when the remainder is not 0.
Here the **result** itself passes `u32::MAX` for `x > 0xFFFF_FFF8`, so a bound is needed, and it
is a `requires`. The subtraction and the test need nothing.

| Experiment | Verifier |
|---|---|
| off W1 `x <= 0xFFFF_FFF8,` | ✗ overflow `r = r + 8;` · ✘ `r + 8 < 4294967296` |
| probe `assert(r == 8 * (x / 8));` | ✓ known |
| off W1 `r = r + 8;` | ✗ postcondition `r == round8(x as int),` |

The exercise is W1 counting groups instead of rounding: the quotient instead of `x - x % 8`, and
`+ 1` instead of `+ 8`. Its result is at most `u64::MAX / 16 + 1`, so it needs no `requires`.

## Traps

- **`len + 15` overflows** (R1) for the 15 largest `u64` values, and the frozen spec has no
  `requires` to exclude them. The spec fn may write `(len + 15) / 16` because spec arithmetic is
  on `int`; exec code may not.
- **Floor division alone is one block short** whenever `len % 16 != 0`: a sequence of 17 tokens
  needs 2 blocks, not 1 (W1's second step).
- **Literal, not variable** (R2): the reasoning is automatic because the divisor is the literal
  `16`. Later problems of this topic with a runtime block size need a `div_mod` lemma.
- **Widening also works**: `((len as u128 + 15) / 16) as u64` verifies, since the quotient fits
  in `u64`. The quotient-plus-remainder form needs no wider type.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x / k` rounded up, `x` unbounded | the quotient `x / k`, plus 1 when `x % k != 0` | R2, W1 |
| an `x + c` that may overflow | test first: `if x > MAX - c { return …; }`, then `x + c` | R1 |
| facts about `/`, `%` by a literal `k` | known: `x == k * (x / k) + x % k`, `0 <= x % k < k` | R2 |
| the same facts by a variable `d` | only `0 <= x % d < d`, `x / d <= x`; the equation needs a lemma | R2 |
| `x` rounded down to a multiple of `k` | `x - x % k` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
