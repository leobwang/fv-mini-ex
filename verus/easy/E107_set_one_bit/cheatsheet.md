# E107 · Set one bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, `spec fn`, and
E029's `assert(F) by (bit_vector);` (the bit-vector solver proves facts about `&`, `|`, `^`, `!`,
`<<`, `>>`). **New here:** the shift-amount goal of an exec `<<`, hypotheses for the bit-vector
solver (`by (bit_vector) requires A`), a spec fn and a `forall` over bit positions inside a
bit-vector assert, and the topic's bit numbering `bit(x, i)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E107` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible bit shift underflow/overflow | an exec `a << k` or `a >> k` whose shift amount `k` is not known to be below the width (32 for `u32`, 64 for `u64`) | a `requires k < 64`, or an `if` test, before the shift (R1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | a `by (bit_vector)` assert that states it (R2, R3) |
| assertion failed | a plain `assert` about `&`, `\|`, `>>` went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` with the hypotheses it needs (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a hypothesis is missing, or the fact is false at that width | pass what `r` is and the bound on the shift amount in `requires` (R2, W1) |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and `clip(u32, e)` is
`e as u32`.

---

## Part 1 · `set_bit`

Statement: `bit(x, i)` says bit `i` of the `u64` word `x` is 1, where bit 0 is the least
significant: shift `x` right by `i` places and keep the lowest bit, `(x >> i) & 1 == 1`. For
`i < 64`, return `r`: `x` with bit `i` set (`bit(r, i)`), and every other bit `j < 64` the same
as in `x` (`bit(r, j) == bit(x, j)`). The two clauses together pin down all 64 bits of `r`, so
exactly one answer satisfies them. Later problems of this topic reuse `bit` with the same
numbering.

### The mask

**R1 · an exec shift `a << k`** changes the **goal list**: it adds the goal that the shift amount
is below the width, `k < 32` for a `u32` (`k < 64` for a `u64`). Rust panics in debug builds on a
larger shift, so Verus asks for a proof. A `requires k < 32`, or an `if k < 32` test around the
shift, supplies it. `1u32 << k` is the mask with a single 1, at bit `k`. Placeholders: `k: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `k < 32,` | ✗ overflow `1u32 << k` · ✘ `k < 32` |
| probe `let bad = 1u32 << (k + 1);` | ✗ overflow `let bad = 1u32 << (k + 1);` · ✘ `clip(u32, k + 1) < 32` |

The probe sits in the same function, under `requires k < 32`: at `k == 31` the amount `k + 1` is
32, so the bound must be exact.

### Facts about one bit

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal list**, then the **goal**:
each `A` is first a goal at that point (here `r == x & !(1u32 << k)` holds by the `let`), then the
bit-vector solver proves `F` from `A` **alone**. It sees neither the function's `requires` nor
what a `let` computed, so a fact about `r` needs `requires r == …`. It does see the body of a
non-recursive spec fn such as `on`, so `on(r, k)` needs no unfolding by hand. Afterwards `F` is
known to the ordinary solver. Placeholders: `x k: u32`, `r` is `x` with bit `k` cleared.

| Experiment | Verifier |
|---|---|
| probe `assert(!on(r, k));` | ✗ unknown |
| probe `assert(!on(r, k)) by (bit_vector);` | ✗ unknown |
| off R2 `assert(!on(r, k)) by (bit_vector) requires r == x & !(1u32 << k);` | ✗ postcondition `!on(r, k),` |

The first probe goes to the ordinary solver, which does not know what `&` and `>>` compute. The
second reaches the bit-vector solver but without the hypothesis: for it, `r` is any `u32`, so it
answers "bitvector assertion not satisfied".

### Facts about every other bit

**R3 · a `forall` inside a bit-vector assert** changes the **context**: the bit-vector solver
proves the fact for every bit position `j` at once, and afterwards the whole `forall` is known to
the ordinary solver, which uses it at each `on(r, j)` it meets. A per-bit postcondition costs one
assert, not one per bit. Placeholders: `x k: u32`, `r` is `x` with bit `k` cleared.

| Experiment | Verifier |
|---|---|
| off R3 `assert(forall\|j: u32\| j < 32 && j != k ==> on(r, j) == on(x, j)) by (bit_vector) requires r == x & !(1u32 << k);` | ✗ postcondition `forall\|j: u32\| j < 32 && j != k ==> on(r, j) == on(x, j),` · ✘ `on(r, j)` · ✘ `on(old(x), j)` |
| probe `assert(k != 5 ==> on(r, 5) == on(x, 5));` | ✓ known |

The probe sits after the step: it is the forall at `j == 5`, which the ordinary solver now has.

### Worked combinations

**W1 · R1 + R2 + R3:** toggle bit `k`, `r = x ^ (1u32 << k)`. One bit-vector assert proves both
postconditions, joined with `&&`, the forall included. It needs two hypotheses: what `r` is, and
`k < 32`. Without `k < 32` the solver also tries `k >= 32`, where the bit-vector shift gives 0, so
`r == x` and bit `k` is not flipped. The function's own `requires k < 32` does not help: the
solver does not see it.

| Experiment | Verifier |
|---|---|
| off W1 `r == x ^ (1u32 << k),` | ✗ assertion `assert(on(r, k) == !on(x, k) && forall\|j: u32\| j < 32 && j != k ==> on(r, j) == on(x, j)) by (bit_vector)` |
| off W1 `k < 32,` | ✗ assertion `assert(on(r, k) == !on(x, k) && forall\|j: u32\| j < 32 && j != k ==> on(r, j) == on(x, j)) by (bit_vector)` |

Both errors are "bitvector assertion not satisfied". The exercise is W1 with `|` instead of `^`,
on a `u64`, with 64 in place of 32.

## Traps

- **The shift amount is checked** (R1): `1u64 << i` needs `i < 64`. The exercise's `requires`
  gives it, so compute the mask in the function, not in a helper without that `requires`.
- **The bit-vector solver sees only the assert's own `requires`** (R2, W1). Restate
  `r == x | (1u64 << i)` and `i < 64` there, even though the `let` and the function's `requires`
  already say them.
- **A shift by the width or more is 0 for the bit-vector solver**, not an error. A missing
  `i < 64` hypothesis therefore gives "bitvector assertion not satisfied", not an overflow.
- **Use the exercise's widths.** The word and the bit index are `u64`, and the bound is 64; the
  guide's 32 is for `u32`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a mask with only bit `k` set | `1u64 << k` (needs `k < 64` known) | R1 |
| set / clear / toggle bit `k` | `x \| m`, `x & !m`, `x ^ m` with `m = 1u64 << k` | R1, R2, W1 |
| a bit fact about a `let` value | `assert(F) by (bit_vector) requires r == …, k < 64;` | R2 |
| a fact for every bit position | put the `forall\|j: u64\| …` inside `F` | R3 |
| several postconditions in one go | `assert(A && forall\|j\| …) by (bit_vector) requires …;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
