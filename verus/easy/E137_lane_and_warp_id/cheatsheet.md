# E137 · Lane and warp id by bit operations: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`, tuples, and E029's
`assert(F) by (bit_vector);` (the bit-vector solver proves a fact about `&`, `>>`, `/`, `%` on
fixed-width integers, sees only the assert's own `requires`, and afterwards the fact is known).
**New here:** the bridge pattern (one bit-vector fact turns `>>` into `/` and `&` into `%`, then
the ordinary solver reasons linearly), a tuple result `-> (r: (u32, u32))`, and the topic's
thread model: a 1D block of threads `tid` (CUDA `threadIdx.x`) run in warps of 32 lanes.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E137` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause; here, the ordinary solver does not know what `>>` or `&` computes | a `by (bit_vector)` bridge to `/` or `%` (R1, R2) |
| assertion failed | a plain `assert` about `>>` or `&` went to the ordinary solver | add `by (bit_vector)`, or bridge first (R1, R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: the fact is false at that width (`x >> 8 == x / 8`), or it needs a `requires` the assert does not pass on (W1) | fix the fact, or add `requires …` to the assert |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and `r.0`, `r.1` are the two
parts of a tuple result.

---

## Part 1 · `lane_warp`

Statement: a GPU runs the threads of a block in **warps** of 32 threads that execute in lockstep.
In a 1D block thread `tid` (CUDA's `threadIdx.x`, a `u32`) belongs to warp `tid / 32` and is
**lane** `tid % 32` of it (its place inside the warp, 0 to 31). Kernels compute both with bit
operations, since 32 = 2^5: the warp id is `tid >> 5` (shift right by 5, dropping the low 5 bits)
and the lane id is `tid & 31` (31 = `0b11111`, which keeps the low 5 bits). Return the pair
`(warp, lane)` computed that way, and prove what it means: `lane < 32` and
`tid == warp * 32 + lane`. Later problems in this topic use the same model: a warp is 32 lanes, a
lane index is below 32, and thread indices are `u32`.

### Shift right is division

**R1 · `assert(x >> 3 == x / 8) by (bit_vector);`** changes the **context**: it bridges the shift to
a division. The ordinary solver knows nothing about `>>`. It does know `/` and `%` by a literal:
`x == (x / 8) * 8 + x % 8` and `0 <= x % 8 < 8` come for free, as the second probe shows. So one
bit-vector fact, "shift right by `k` is division by `2^k`", turns every question about `x >> 3`
into linear arithmetic, and the ordinary solver does the rest. Placeholders: `x: u32`, the group
`g == x >> 3` of 8 threads that holds thread `x`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> 3 == x / 8);` | ✗ unknown |
| off R1 `assert(x >> 3 == x / 8) by (bit_vector);` | ✗ postcondition `g * 8 <= x` · ✗ postcondition `x < g * 8 + 8` · ✘ `g * 8 <= old(x)` · ✘ `old(x) < g * 8 + 8` |
| probe `assert(x == (x / 8) * 8 + x % 8);` | ✓ known |
| probe `assert(x >> 8 == x / 8) by (bit_vector);` | ✗ unknown |

The last probe is "bitvector assertion not satisfied": the shift amount is the exponent `k`, and the
divisor is `2^k`. `x >> 8` divides by 256.

### A mask is a remainder

**R2 · `assert(x & 7 == x % 8) by (bit_vector);`** changes the **context**: it bridges the mask to a
remainder. A mask of `k` one-bits, `2^k - 1`, keeps the low `k` bits, which is the remainder mod
`2^k`. Without the bridge the ordinary solver cannot even show `x & 7 < 8`. With it, the bound is a
fact about `% 8`. Placeholders: `x: u32`, the position `p == x & 7` inside its group of 8.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 7 < 8);` | ✗ unknown |
| off R2 `assert(x & 7 == x % 8) by (bit_vector);` | ✗ postcondition `p < 8` · ✗ postcondition `p == x % 8` · ✘ `p < 8` · ✘ `p == old(x) % 8` |
| probe `assert(x & 8 == x % 8) by (bit_vector);` | ✗ unknown |

The last probe is "bitvector assertion not satisfied": the mask for `% 8` is `7` (`0b111`), not
`8` (`0b1000`, which keeps bit 3 only).

### Worked combinations

**W1 · R1 + R2 on a pair:** thread `t` of a 2D block of 16 x 16 threads, numbered row by row, so
`t < 256`. It sits at row `t >> 4` and column `t & 15`, returned as a tuple `rc` (`rc.0` the row,
`rc.1` the column). Bridge both bit operations to `/ 16` and `% 16`. Then the bounds (with the
`requires`) and `t == row * 16 + col` are linear facts. The probes show the other road: the
bit-vector solver can prove such facts directly, but it does not see the function's `requires`, so
a bound needs its own `requires` line on the assert.

| Experiment | Verifier |
|---|---|
| off W1 `assert(t >> 4 == t / 16) by (bit_vector);` | ✗ postcondition `rc.0 < 16` · ✗ postcondition `t as int == rc.0 as int * 16 + rc.1 as int` · ✘ `rc.0 < 16` · ✘ `old(t) == rc.0 * 16 + rc.1` |
| off W1 `assert(t & 15 == t % 16) by (bit_vector);` | ✗ postcondition `rc.1 < 16` · ✗ postcondition `t as int == rc.0 as int * 16 + rc.1 as int` · ✘ `rc.1 < 16` · ✘ `old(t) == rc.0 * 16 + rc.1` |
| probe `assert(t >> 4 < 16) by (bit_vector);` | ✗ unknown |
| probe `assert(t >> 4 < 16) by (bit_vector) requires t < 256;` | ✓ known |
| probe `assert(t == (t >> 4) * 16 + (t & 15)) by (bit_vector);` | ✓ known |

The exercise is W1 for a warp: 32 = 2^5 lanes, so shift by 5 and mask with 31. It has no
`requires`, since every `u32` is a valid thread index.

## Traps

- **Shift by the exponent, divide by the power** (R1). `tid >> 5` is `tid / 32`, not `tid / 5`.
- **The mask is `2^k - 1`** (R2). The lane is `tid & 31`, not `tid & 32`.
- **A plain `assert` about `>>` or `&` fails**: only `by (bit_vector)` knows what they compute. One
  bridge per operation is enough; after that, `/` and `%` by a literal are ordinary arithmetic.
- **The bit-vector solver sees only its own `requires`** (W1). The exercise needs none, but a bound
  that depends on a function `requires` (`t < 256`) must be passed on, or bridged and left to the
  ordinary solver.
- **`r.0` is the warp and `r.1` the lane.** Swapping them in the returned pair fails the first two
  postconditions.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| shift right by `k` as division | `assert(x >> 3 == x / 8) by (bit_vector);` (`k = 3`) | R1 |
| mask of `k` low bits as remainder | `assert(x & 7 == x % 8) by (bit_vector);` | R2 |
| facts about `/`, `%` by a literal | nothing: `x == (x / 8) * 8 + x % 8`, `x % 8 < 8` are known | R1 |
| return two values | `-> (r: (u32, u32))`, return `(a, b)`; ensures use `r.0`, `r.1` | W1 |
| a bit-vector fact that needs a bound | `assert(t >> 4 < 16) by (bit_vector) requires t < 256;` | W1 |
| warp and lane of a 1D thread (warp = 32) | `tid >> 5` and `tid & 31` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
