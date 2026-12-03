# E049 · Lowest set bit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `assert`. E029
(*Bit tricks as arithmetic*): `assert(F) by (bit_vector);` decides facts about `&`, `>>`, `%` on
fixed-width integers. **New here:** the vstd spec of `trailing_zeros` (and of its sibling
`leading_zeros`): a std method whose contract already says "lowest 1 bit", minimality included.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E049` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows about the returned value does not imply that clause | return a value whose spec says it: `x.trailing_zeros()` (R1) |
| assertion failed | the asserted fact is not known there | the step that supplies it; for `%` or `/` facts about bits, a `by (bit_vector)` assert |
| possible arithmetic underflow/overflow | an exec `-` such as `31 - x.leading_zeros()` may go below 0 | a `requires x != 0`: the spec then gives `x.leading_zeros() < 32` (W1) |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and `bit(old(x), r) == 1 ✘`
marks the clause that is not proved.

---

## Part 1 · `lowest_bit`

Statement: for a nonzero `x: u64`, return `r` with `r < 64`, `bit(x, r) == 1` and `bit(x, k) == 0`
for every `k < r`, where `bit(x, k) = (x >> k) & 1` is bit `k` of `x` (bit 0 is the least
significant). So `r` is the position of the lowest 1 bit, the number of 0 bits below it.

### The spec of trailing_zeros

**R1 · `x.trailing_zeros()`** changes the **context**. vstd gives the std method a spec, and an
axiom about it that is always on (`axiom_u64_trailing_zeros`, one per width). After
`r = x.trailing_zeros();` on an unsigned integer of width `W` (8, 16, 32 or 64), the verifier knows:

- `r <= W`, and `r == W` exactly when `x == 0`;
- if `r < W`, bit `r` of `x` is 1: `(x >> r) & 1 == 1`;
- every bit below `r` is 0: `forall|j| j < r ==> (x >> j) & 1 == 0`. This is the minimality.

The facts speak about `>>` and `&` only. Nothing links them to `%` or `/`: "`x` is odd" is not
known to mean `r == 0` without a `by (bit_vector)` assert (E029). Placeholders: `x: u32` (so
`W = 32`), `bit_at(x, k) = (x >> k) & 1`.

| Experiment | Verifier |
|---|---|
| off R1 `r = x.trailing_zeros();` | ✗ postcondition `x != 0 ==> bit_at(x, r) == 1,` · ✗ postcondition `x == 0 ==> r == 32,` · ✘ `bit_at(old(x), r) == 1` · ✘ `r == 32` |
| probe `assert(forall\|k: u32\| k < r ==> #[trigger] bit_at(x, k) == 0);` | ✓ known |
| probe `assert(r < 32);` | ✗ unknown |
| probe `assert(r == 0 <==> x % 2 == 1);` | ✗ unknown |

With the step off, `r` stays at its start value 0. That is right whenever bit 0 is set, so only
the clauses that need the actual position fail. `r < 32` is unknown because the function has no
`requires x != 0`: for `x == 0` the spec says `r == 32`. The exercise has that `requires`.

### Worked combinations

**W1 · R1's sibling `leading_zeros` + `by (bit_vector)`:** the highest 1 bit of a nonzero `u32` is
at `31 - x.leading_zeros()`. The spec of `leading_zeros` has R1's shape from the other end (at most
32, 32 only for `x == 0`, every bit above the answer is 0), so `requires x != 0` makes the
subtraction safe. But it states the answer's bit as `(x >> r) & 1 != 0`, not `== 1`, and one
bit_vector assert converts it.

| Experiment | Verifier |
|---|---|
| off W1 `r = 31 - x.leading_zeros();` | ✗ postcondition `bit_at(x, r) == 1,` · ✗ postcondition `forall\|k: u32\| r < k < 32 ==> #[trigger] bit_at(x, k) == 0,` · ✘ `bit_at(old(x), r) == 1` · ✘ `bit_at(old(x), k) == 0` |
| probe `assert(bit_at(x, r) != 0);` | ✓ known |
| probe `assert(bit_at(x, r) == 1);` | ✗ unknown |
| off W1 `assert((x >> r) & 1 != 0 ==> (x >> r) & 1 == 1) by (bit_vector);` | ✗ postcondition `bit_at(x, r) == 1,` · ✘ `bit_at(old(x), r) == 1` |

The exercise needs only R1: its postcondition is the spec of `trailing_zeros`, read at width 64.

## Traps

- **No loop is needed.** The minimality clause (`forall|k: u32| k < r ==> …`) looks like it needs
  a scan with an invariant, but the spec of `trailing_zeros` already contains it (R1).
- **`x != 0` matters.** `trailing_zeros(0)` is the width (64 for `u64`), which breaks `r < 64` and
  `bit(x, r) == 1`. The `requires` rules it out (R1's `assert(r < 32)` probe fails without it).
- **The spec is about bits, not arithmetic.** `x % 2 == 1` is not known to mean `r == 0`, nor
  `x % 2 == 0` to mean `r >= 1`. Bridge with a bit_vector assert written in the spec's own
  shift form: for a `u32`, `assert((x >> 0u32) & 1 == x % 2) by (bit_vector);` and then
  `x % 2 == 1` gives `r == 0`. The shorter `x & 1 == x % 2` does not mention `x >> 0`, so the
  spec's facts never meet it.
- **`leading_zeros` states its bit as `!= 0`** (W1), for `u32` and `u64` alike: `63 - x.leading_zeros()`
  proves `r < 64` but not `(x >> r) & 1 == 1` on its own.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| position of the lowest 1 bit (number of trailing 0 bits) | `x.trailing_zeros()` (`u8`..`u64`, returns `u32`) | R1 |
| what its spec gives at width `W` | `r <= W`; `r == W <==> x == 0`; bit `r` is 1 if `r < W`; bits below `r` are 0 | R1 |
| position of the highest 1 bit of a nonzero `u32` | `31 - x.leading_zeros()` | W1 |
| its bit as `== 1` instead of `!= 0` | `assert((x >> r) & 1 != 0 ==> (x >> r) & 1 == 1) by (bit_vector);` | W1 |
| link a bit fact to `%` (here for a `u32`) | `assert((x >> 0u32) & 1 == x % 2) by (bit_vector);` | E029 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
