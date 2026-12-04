# M121 · Register bit fields: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** (or **Wn**) here is function **rn_…** (or
**wn_…**) there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `assert`, `spec fn`, `proof fn`,
`u32`/`u64`, spec arithmetic on `int`, and `assert(F) by (bit_vector);` without `requires` (E029).
**New here:** the shift-amount goal of exec `<<`/`>>`, the underflow goal of `(1 << w) - 1`,
`requires` on a `bit_vector` assert, `sub(a, b)` in spec code, and a `forall` over the bit index
inside a `bit_vector` assert.

**Symbols.** `bit(x, i)` is `(x >> i) & 1 == 1`: bit `i` of `x`, where bit 0 is the least significant
bit (the topic-wide numbering). A field of width `w` at offset `off` is the bits `off, off+1, …,
off+w-1`. The low mask `(1 << w) - 1` has ones exactly in bits `0 … w-1`; shifted up by `off` it has
ones exactly in the field. `!m` is the bitwise complement of `m`; `&`, `|` are bitwise and, or.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M121` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible bit shift underflow/overflow (tree: `k < 32 ✘`) | an exec `x << k` or `x >> k` whose amount `k` is not known to be below the bit width | a `requires` bound on `k` (R1) |
| possible arithmetic underflow/overflow on `(1u64 << w) - 1` (tree: `0 <= (1 << w) - 1 ✘`) | the ordinary solver does not know `1 << w >= 1` | one `bit_vector` assert of it before the line (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the formula from the assert's own `requires`: a `let` definition or a needed bound is missing, or the formula is false at that width | add the missing `requires` line (R3) |
| mismatched types … expected `u64`, found `int` (on `x & ((1u64 << w) - 1)` in spec code) | spec `(1u64 << w) - 1` is an `int`, and `&` takes two `u64` | write `sub(1u64 << w, 1)` (R4) |
| mismatched types … expected `u64`, found `int` (on `bit(v, j - off)`) | `j - off` is an `int`, and `bit`'s index is a `u64` | `bit(v, (j - off) as u64)` (R5) |
| no method named `spec_shl` found for struct `vstd::prelude::int` (on `((1u64 << w) - 1) << off` in spec code) | the same: the left side of `<<` is an `int` | `sub(1u64 << w, 1) << off` (R4) |
| not supported: bit-shift with possibly negative shift | a raw `>>` or `<<` inside a `bit_vector` assert whose amount is an `int`, such as `v >> (j - off)` | cast it, `(j - off) as u64`, or write `sub(j, off)` (R5) |
| postcondition not satisfied, with a ✘ on a `bit(…)` clause | no fact about the bits of the result is known: `&`, `\|`, `<<` mean nothing to the ordinary solver | one `bit_vector` assert of the postcondition (R5) |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `(j - off) as u64` and `sub(j, off)` as `clip(u64, j - off)`, and a
parameter `x` as `old(x)`.

---

## Part 1 · `insert_field`

Statement: for a field of width `1 <= w < 64` at offset `off` with `off + w <= 64`, and a value
`v < 2^w`, return `r` whose bit `j` is bit `j - off` of `v` inside the field and bit `j` of `x`
everywhere else. All 64 bits of `r` are fixed, so there is exactly one right answer.

### Shifts in exec code

**R1 · exec `x << k`** changes the **goal list**: it adds the goal "the shift amount is below the
width", `k < 32` for a `u32` and `k < 64` for a `u64`. The shifted value has no overflow goal: bits
pushed out at the top are dropped. Placeholders: `x k: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `k < 32,` | ✗ overflow `x << k` · ✘ `k < 32` |
| probe `let bad: u32 = x << (k + 1);` | ✗ overflow `let bad: u32 = x << (k + 1);` · ✘ `clip(u32, k + 1) < 32` |
| probe `let top: u32 = 0xFFFF_FFFFu32 << 4u32;` | ✓ known |

In the exercise the amounts are `w` and `off`: the `requires` give `w < 64`, and `off + w <= 64` with
`w >= 1` gives `off < 64`, a linear fact the verifier finds by itself.

**R2 · `(1u32 << k) - 1` and its underflow goal** change the **goal list**: the exec `- 1` adds the
goal `1u32 << k >= 1`. The ordinary solver knows nothing about `<<`, so it cannot prove it.
`assert(1u32 << k >= 1) by (bit_vector) requires k < 32;` proves it; for `k >= 32` the bit-vector
value of `1u32 << k` is 0, hence the `requires`. Afterwards the fact is known. Placeholders:
`k: u32` with `requires k < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(1u32 << k >= 1);` | ✗ unknown |
| off R2 `assert(1u32 << k >= 1) by (bit_vector) requires k < 32;` | ✗ overflow `(1u32 << k) - 1` · ✘ `0 <= (1 << k) - 1` |

`insert_field` does not need this assert: its `requires v < (1u64 << w)` already says `1 << w > v >= 0`.
`extract_field` (Part 2) does.

### The bit-vector solver sees only its `requires`

**R3 · `assert(F) by (bit_vector) requires A1, A2, …;`** changes the **goal list**, then the
**goal**. Each `A` is first proved where the assert stands, by the ordinary solver. Then the
bit-vector solver proves `F` from the `A`s alone: it does not see the function's `requires`, and it
does not see what a `let` computed (to it, `r` is just some `u32`). So restate both. A trailing
comma and a `;` on its own line keep each `requires` line easy to toggle. Placeholders: `x k: u32`,
`r == x | (1u32 << k)` (set bit `k`).

| Experiment | Verifier |
|---|---|
| probe `assert(bit32(r, k));` | ✗ unknown |
| off R3 `r == x \| (1u32 << k),` | ✗ assertion `assert(bit32(r, k)) by (bit_vector)` |
| off R3 `k < 32,` | ✗ assertion `assert(bit32(r, k)) by (bit_vector)` |

Without `k < 32` the formula is false at 32 bits (`1u32 << 40` is 0), so the assert fails even
though the function's own `requires` says `k < 32`.

**R4 · `sub(a, b)`** changes the **goal**: it is `a - b` computed in the machine type, so
`sub(1u32 << k, 1)` is a `u32`, the same value that exec `(1u32 << k) - 1` computes once R2 has
ruled out the underflow. In spec code (`requires`, `ensures`, `assert`) plain `(1u32 << k) - 1` is
an `int`, and `&` does not take an `int`: the file is rejected before verification. So the
definition of `r` that the bit-vector solver needs (R3) must be written in `u32`: with `sub` (a
cast, `((1u32 << k) - 1) as u32`, also type-checks and means the same here). `sub` wraps around
(`sub(0u32, 1)` is `0xFFFF_FFFF`), which is why exec code still needs R2. Only `-` (and `+`, `*`)
turn into `int` in spec code: `<<`, `>>`, `&`, `|`, `!` on a `u32` stay `u32`, so in a restated
`let` only the `- 1` is rewritten, e.g. `m == sub(1u64 << w, 1) << off`. Placeholders: `x k: u32`,
`r == x & ((1u32 << k) - 1)`, and the goal `r < (1u32 << k)`, which depends on the mask.

| Experiment | Verifier |
|---|---|
| probe `assert(sub(0u32, 1) == 0xFFFF_FFFFu32) by (bit_vector);` | ✓ known |
| probe `r == x & ((1u32 << k) - 1),` | ✗ does not compile: mismatched types, expected u32, found int |
| off R4 `r == x & sub(1u32 << k, 1),` | ✗ assertion `assert(r < (1u32 << k)) by (bit_vector)` |

The probe is the spelling you would write first; it never reaches the verifier. With the `sub` line
gone, `r` is just some `u32` to the bit-vector solver and the bound fails.

### Every bit at once

**R5 · a `forall` over the bit index inside a `bit_vector` assert** changes the **context**. One
assert proves a fact about every bit; afterwards the ordinary solver knows the whole `forall` and
matches it against a per-bit postcondition. Spec fns such as `bit32` may appear inside the formula.
`j - k` is an `int`; passed as the index of `bit32` (a `u32`) the file is rejected before
verification, so write `(j - k) as u32`. Placeholders: `x k: u32`, `r == x << k`.

| Experiment | Verifier |
|---|---|
| probe `assert(bit32(r, k) == bit32(x, 0));` | ✗ unknown |
| probe `assert(forall\|j: u32\| j < 32 ==> bit32(r, j) == (k <= j && bit32(x, j - k))) by (bit_vector) requires r == x << k, k < 32;` | ✗ does not compile: mismatched types, expected u32, found int |
| off R5 `assert(forall\|j: u32\| j < 32 ==> bit32(r, j) == (k <= j && bit32(x, (j - k) as u32))) by (bit_vector) requires r == x << k, k < 32;` | ✗ postcondition `bit32(r, j) == (k <= j && bit32(x, (j - k) as u32))` · ✘ `bit32(old(x), clip(u32, j - old(k)))` |
| probe `assert(bit32(r, 31) == bit32(x, (31 - k) as u32));` | ✓ known |

The first probe stands before the assert and the last one after it: the same kind of per-bit fact,
unknown before, an instance of the `forall` after. The second probe is the assert with `j - k`
uncast. A raw shift by an `int` amount, `x >> (j - k)`, gives a different message, "bit-shift with
possibly negative shift" (see the table above).

### Worked combination

**W1 · R1 + R3 + R5:** place a value `v` of at most `w` bits at offset `off` in a zero word,
`r = v << off`. Bit `j` of `r` is bit `j - off` of `v` inside the window `off … off+w-1`, and 0
elsewhere. The bound `v < 1 << w` is what keeps `v`'s bits inside the window, so the `bit_vector`
assert needs it in its `requires`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = v << w;` | ✗ overflow `let bad: u32 = v << w;` · ✘ `w < 32` |
| off W1 `r == v << off,` | ✗ assertion `assert(forall\|j: u32\| j < 32 ==> bit32(r, j) == (off <= j && j < off + w` |
| off W1 `v < (1u32 << w),` | ✗ assertion `assert(forall\|j: u32\| j < 32 ==> bit32(r, j) == (off <= j && j < off + w` |

The exercise's `insert_field` is W1 or-ed into `x` after the field of `x` is cleared with `& !m`,
where `m` is the low mask shifted up by `off`. Its `bit_vector` assert restates `r`, `m` (with
`sub`, R4) and the bound on `v`.

## Part 2 · `extract_field`

Statement: for the same field, return `r < 2^w` whose bit `j`, for `j < w`, is bit `j + off` of `x`.
The bound fixes every bit at or above `w` to 0, so again there is exactly one right answer.

**W2 · R2 + R4 + R5:** keep only the low `w` bits of `x`, `r = x & ((1u32 << w) - 1)`. R2 makes the
mask's `- 1` safe, R4 writes the mask in the `requires` of the `bit_vector` assert, and R5 states
the result bit by bit. The bound `r < (1u32 << w)` is proved by the same assert, joined with `&&`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(1u32 << w >= 1) by (bit_vector) requires w < 32;` | ✗ overflow `let r = x & ((1u32 << w) - 1);` · ✘ `0 <= (1 << w) - 1` |
| off W2 `r == x & sub(1u32 << w, 1),` | ✗ assertion `assert(r < (1u32 << w) && forall` |
| off W2 `w < 32,` | ✗ assertion `assert(r < (1u32 << w) && forall` |

The exercise shifts `x` down by `off` first. Then the `bit_vector` assert also needs
`off + w <= 64`: it keeps `j + off` below 64 for every `j < w`, where `(j + off) as u64` would
otherwise wrap around.

## Traps

- **`w == 64` is excluded on purpose.** `1u64 << 64` is not a valid shift (R1), so the low mask of a
  full-width field cannot be written this way.
- **`(1u64 << w) - 1` is an underflow** until a `bit_vector` assert gives `1u64 << w >= 1` (R2). In
  `insert_field` the `requires v < (1u64 << w)` already gives it; in `extract_field` nothing does.
- **The bit-vector solver sees only its own `requires`** (R3). Restate every `let` it mentions and
  every bound it needs (`v < (1u64 << w)`, `w < 64`, `off + w <= 64`), even when the function's
  `requires` already says so.
- **Spec `(1u64 << w) - 1` is an `int`**: inside `requires` write `sub(1u64 << w, 1)` (R4). The
  shifts and bitwise operators around it stay `u64`: `m == sub(1u64 << w, 1) << off`.
- **`j - off` is an `int`.** As the index of `bit` it is a type error ("mismatched types … expected
  `u64`, found `int`"); as the amount of a raw `>>` it is "bit-shift with possibly negative shift".
  Write `(j - off) as u64` (R5). `+` and comparisons on `int` (`j < off + w`) are fine there.
- **A wrapping offset breaks the bit facts.** `(j + off) as u64` wraps when `j + off >= 2^64`; the
  `off + w <= 64` line in the `requires` is what rules that out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec shift that verifies | a bound `k < 64` known at the shift | R1 |
| ones in bits `0 … w-1` | `(1u64 << w) - 1`, after `assert(1u64 << w >= 1) by (bit_vector) requires w < 64;` | R2 |
| ones in bits `a … a+w-1` | the low mask shifted up: `mask << a` | W1 |
| clear the bits of `x` where `m` has ones | `x & !m` | |
| `v` at offset `a` in a zero word | `v << a`, with `v < (1u64 << w)` in the bit_vector `requires` | W1 |
| keep only the low `w` bits | `y & ((1u64 << w) - 1)` | W2 |
| a bit fact about a `let` value | `assert(F) by (bit_vector) requires r == …, bounds…, ;` | R3 |
| the exec mask inside spec code | `sub(1u64 << w, 1)` | R4 |
| a fact about every bit | `assert(forall\|j: u64\| j < 64 ==> bit(r, j) == …) by (bit_vector) requires …;` | R5 |
| a shift amount `j - off` in spec code | `(j - off) as u64` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
