# M024 · 64×64→128 multiply from 32-bit halves: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `as int`, `spec fn`,
`proof fn`; E083 (`/` and `%` by a literal power of two split a word exactly, and a product bound
must be tight enough for what is added after it); M021 (`assert … by (nonlinear_arith) requires …`
sees only its own `requires`). R1 recalls the last one. **New here:** a helper `proof fn` that
proves a product bound once and is called once per product (R1, R2); multiplying out a product of a
split number (R3); adding partial products column by column with a carry, so that no exec sum
leaves its type (R4).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every ✘ |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M024` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause; fix that clause, not every ✘ in the tree | in a lemma: the nonlinear step (R1). In the exercise: the multiplied-out product (R3), or a carry that never reached the high word (R4) |
| possible arithmetic underflow/overflow (`✗ overflow` in the rows) | an exec `+` or `*` may leave `u64` (`u32` in the guide) | before a product of halves: the lemma call (R2). Before a sum: add halves column by column, never whole partial products (R4) |
| assertion failed | the asserted fact is not known at that point | the step that supplies it: a lemma call (R2) or a `nonlinear_arith` step (R1, R3) |
| precondition not satisfied (`failed precondition` on a lemma's `requires`) | at the call, an argument is not known to be a half (`< 2^32`) | split with `%` and `/` by the literal, not with `>>` (R2) |
| requires not satisfied (on a fact in a `nonlinear_arith` `requires` list) | that fact is not known at this point | for `a == a1 * 0x1_0000_0000 + a0`: split with `%` and `/` by the literal (R2), not with a truncating cast |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast such as `a as u32` whose value Verus does not know | split with `%` by the literal instead |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for an overflow, the range test that failed; for a postcondition, start from the clause marked `failed this postcondition` |

In the trees Verus writes the function's parameters as `old(a)`, `old(b)`, and literals in
decimal: `65536` is 2^16, `4294967296` is 2^32 and `18446744073709551616` is 2^64. An overflow tree
shows the range test that failed, such as `wl * vh < 4294967296` (the product must stay below
2^32). `clip(u64, e)` is `e` cast to `u64`: the tree prints an exec sum of `u64`s that way.

---

## Part 1 · `mul_wide_halves`

Statement: for `a, b: u64`, return the product `a * b` (up to 128 bits) as two words, `r.0` high and
`r.1` low, with `r.0 * 2^64 + r.1 == a * b` over unbounded integers. Since `r.1 < 2^64`, that pins
both words down. No `u128`: with `K = 2^32`, split `a == a1 * K + a0` and `b == b1 * K + b0`; then

`a * b == a1*b1 * K^2 + (a0*b1 + a1*b0) * K + a0*b0`,

and each of the four partial products is below `(K - 1)^2 + 1`, so it fits in `u64`. The guide does
the same one width down: `u32` words, 16-bit digits, `K = 2^16`, `(K - 1)^2 = 0xFFFE_0001`.

### A bound for every product of halves

**R1 · a `proof fn` whose body is `assert(F) by (nonlinear_arith) requires A, B;`** changes the
**goal** of every caller: instead of the bound `x * y <= 0xFFFE_0001`, a caller proves only the
lemma's `requires`, that both arguments are digits. The bound itself is proved once, in the
lemma. Inside its body the lemma's own `requires` are not visible to `nonlinear_arith`, so list them
again in the step's `requires`. Without them it knows only the type range, `x, y < 2^32`, which
bounds `x * y` by `(2^32 - 1)^2`: too large. Placeholders: `x y: u32`, both `< 0x1_0000`. In the
exercise: `x y: u64`, both `< 0x1_0000_0000`, bound `0xFFFF_FFFE_0000_0001`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y <= 0xFFFE_0001);` | ✗ unknown |
| probe `assert(x * y <= 0xFFFE_0001) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(x * y <= 0xFFFE_0001) by (nonlinear_arith) requires x < 0x1_0000, y < 0x1_0000;` | ✗ postcondition `x * y <= 0xFFFE_0001` |

### Splitting a word and calling the lemma

**R2 · `wl = w % 0x1_0000`, `vh = v / 0x1_0000`, then `proof { r1_digit_product(wl, vh); }`**
changes the **context**. By a literal divisor Verus knows by itself that
`w == (w / 0x1_0000) * 0x1_0000 + w % 0x1_0000` and that both digits are `< 0x1_0000`, so the
lemma's `requires` hold. The call adds the lemma's `ensures`, and the exec product `wl * vh` then has
no overflow goal left. The halves stay `u32` (`u64` in the exercise): no cast is needed. A shift
`v >> 16` gives a digit whose value Verus does not know (E083). Placeholders: `w v: u32`, the low
digit of `w` and the high digit of `v`.

| Experiment | Verifier |
|---|---|
| probe `assert(w == w / 0x1_0000 * 0x1_0000 + wl);` | ✓ known |
| probe `assert(vh < 0x1_0000);` | ✓ known |
| probe `assert(v >> 16u32 == vh);` | ✗ unknown |
| off R2 `proof { r1_digit_product(wl, vh); }` | ✗ overflow `wl * vh` · ✘ `wl * vh < 4294967296` |

The tree's `4294967296` is 2^32: the product must stay below it to fit in `u32`. In the exercise,
call the lemma once for each of the four partial products, before computing them.

### Multiplying out

**R3 · `assert(x * y == xh * y * K + xl * y) by (nonlinear_arith) requires x == xh * K + xl;`**
changes the **context**. Verus knows `x == xh * K + xl` (linear: `K` is a literal), but it does not
distribute `* y` over that sum by itself. After the step, the product `x * y` is a sum of partial
products, each of which the code computes. Placeholders: `x y xh xl: u32` (in a spec or a
`nonlinear_arith` step their products are already `int`s, so no `as int` is needed: casts are
banned here), `K = 0x1_0000`, one side split. The exercise splits both sides: its step (SKELETON
step 5) has two equations in its `requires`, and four partial products on the right.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y == xh * y * 0x1_0000 + xl * y);` | ✗ unknown |
| off R3 `assert(x * y == xh * y * 0x1_0000 + xl * y) by (nonlinear_arith) requires x == xh * 0x1_0000 + xl;` | ✗ postcondition `x * y == xh * y * 0x1_0000 + xl * y` |

### Columns and the carry

**R4 · a column carry** changes the **goal**: the result must come out as two words, and no exec
sum may overflow on the way. `p1 * K + p0` as one `u32` overflows. Instead add column by column,
as on paper: the middle column `mid = p0 / K + p1 % K` holds the high digit of `p0` and the low
digit of `p1`, and fits easily (`< 2 * K`). Its low digit goes into the low word, above `p0`'s low
digit: `(mid % K) * K + p0 % K`. Its carry `mid / K` goes into the high word, next to `p1 / K`.
Everything is `/`, `%` and `*` by the literal `K`, which Verus handles linearly, so the only step
is the carry itself. Placeholders: `p0 p1: u32`, `K = 0x1_0000`; the high word is `hi`, declared
`let mut hi: u32 = p1 / 0x1_0000;` so that the line without the carry still compiles.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = p1 * 0x1_0000 + p0;` | ✗ overflow `let bad: u32 = p1 * 0x1_0000 + p0;` · ✗ overflow `let bad: u32 = p1 * 0x1_0000 + p0;` · ✘ `p1 * 65536 < 4294967296` |
| off R4 `hi = hi + mid / 0x1_0000;` | ✗ postcondition `r.0 * 0x1_0000_0000 + r.1 == p1 * 0x1_0000 + p0` |

The probe gives two overflows on the same line, one for the `*` and one for the `+`; the tree shows
the first (`65536` is 2^16). In the exercise the middle column has three terms,
`p00 / K + p01 % K + p10 % K < 3 * K`, so its carry is at most 2. Never add `p01 + p10` whole: each
can be close to 2^64.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a `u32` `x` times one 16-bit digit `y`, as two `u32` words (the inner
step of schoolbook multiplication). Split `x` into digits, bound both partial products by calling the
R1 lemma (R2), multiply out `x * y` with the R3 lemma, and add the partial products column by column
with one carry (R4).

| Experiment | Verifier |
|---|---|
| off W1 `proof { r1_digit_product(xl, y); }` | ✗ overflow `let p0 = xl * y;` · ✘ `xl * y < 4294967296` |
| off W1 `proof { r1_digit_product(xh, y); }` | ✗ overflow `let p1 = xh * y;` · ✘ `xh * y < 4294967296` |
| off W1 `proof { r3_expand(x, y, xh, xl); }` | ✗ postcondition `r.0 * 0x1_0000_0000 + r.1 == x * y` |
| off W1 `hi = hi + mid / 0x1_0000;` | ✗ postcondition `r.0 * 0x1_0000_0000 + r.1 == x * y` |

The exercise splits both factors, so it has four partial products instead of two and three columns
instead of two. The high word collects the top partial product, the high halves of the two cross
products and the middle column's carry. That sum fits in `u64` only because the lemma's bound is
tight: `p01 / K <= K - 2` follows from `p01 <= (K - 1)^2`, and `(K - 1)^2 + 2 * (K - 2) + 2` is
exactly `K^2 - 1`.

## Traps

- **No `u128`, no shortcut.** `a * b` in `u64` overflows ("possible arithmetic underflow/overflow"
  on `a * b`). The banned `u128` would make this E083. Casts and conversions are banned too
  (`as`, `into`, `from`, `try_into`, `try_from`): `let mut p = 0u128; p = a as _;` widens without
  writing `u128` where the checker looks for it. The solution needs none: the halves come from `%`
  and `/` (R2), and in specs and asserts `u64` names are already `int`.
- **A missing lemma call shows up on its own product.** Each call bounds one product, so dropping
  it gives "possible arithmetic underflow/overflow" on that product (for `p11`, also on the high
  word's sum). With all four gone, Verus reports only the first three products.
- **`>>` and truncating casts have no known value.** `a >> 32` as the high half fails the lemma's
  `requires` ("precondition not satisfied", `x < 0x1_0000_0000`), and `(a as u32) as u64` as the low
  half leaves `a == a1 * 0x1_0000_0000 + a0` unknown ("requires not satisfied" in the R3 step). Use
  `%` and `/` by the literal `0x1_0000_0000` (R2).
- **Every exec product needs its bound first.** Verus does not multiply bounds: `a0 < 2^32` and
  `b0 < 2^32` do not give `a0 * b0 < 2^64` without the lemma (R1, R2).
- **`nonlinear_arith` sees only its own `requires`**, also inside a lemma whose `requires` say the
  same thing. List them again (R1).
- **The middle column overflows if you add whole products.** `p00 / K + p01 + p10` fails "possible
  arithmetic underflow/overflow". Add the low halves `p01 % K`, `p10 % K` there, and the high halves
  `p01 / K`, `p10 / K` to the high word (R4).
- **Forgetting the carry `mid / K`** gives "postcondition not satisfied", not an overflow: every
  step fits, the words are just wrong.
- **`^` is XOR, not a power.** Write 2^32 as `0x1_0000_0000` and 2^64 as
  `0x1_0000_0000_0000_0000`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product of two 32-bit halves fits in `u64` | `proof fn lemma_half_product(x: u64, y: u64) requires x < 0x1_0000_0000, y < 0x1_0000_0000 ensures x * y <= 0xFFFF_FFFE_0000_0001` | R1 |
| the lemma's body | `assert(x * y <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith) requires x < 0x1_0000_0000, y < 0x1_0000_0000;` | R1 |
| the halves of a `u64` | `a % 0x1_0000_0000`, `a / 0x1_0000_0000` (never `>>`; casts are banned) | R2 |
| an exec product of halves | `proof { lemma_half_product(a0, b1); }` then `a0 * b1` | R2 |
| `a * b` as a sum of partial products | `assert(a * b == …) by (nonlinear_arith) requires a == a1 * K + a0, b == b1 * K + b0;` | R3 |
| the middle column | `p00 / K + p01 % K + p10 % K` (`< 3 * K`) | R4 |
| low and high words | `(mid % K) * K + p00 % K`; `p11 + p01 / K + p10 / K + mid / K` | R4, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
