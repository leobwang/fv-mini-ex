# H129 · Masked int8 K-loop for a 4x4 output tile: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `proof { }` blocks in
exec code, `for` and `while` loops with invariants and `decreases`, `Vec` and its view `v@`,
`&mut` parameters with `old(x)` and `final(x)`, spec fns with `decreases`. M037 (loop isolation:
restate the `requires` a loop needs), M230 (nested loops: the inner loop restates the outer
guard; invariants in the gap of a frozen loop), M232 (a masked read with the mask tested first by
`&&`, and a row-major index bounded by `nonlinear_arith`), M233 (a product bounded with
`nonlinear_arith` before the multiply; a two-sided bound on a signed total). **New here:** an
asymmetric product range (R1), induction on an `int` counter (a `j > 0` guard and a `j <= 0` base
case, where M233 recursed on a `nat`) to bound a sum over every `j` (R2), induction that stops at a
mask (R3), a split invariant over a `Vec` updated by `set` (R5), a clamped invariant for a loop
that steps past its bound (R6), and their combinations on a tile (W1–W4).

Symbols. In the exercise, A is an `m x k` matrix and B a `k x n` matrix, row-major `Vec<i8>`:
A's element `(r, j)` is `a[r * k + j]`, B's element `(j, c)` is `b[j * n + c]`. `ma(a, m, k, r, j)`
is A's element under the mask `r < m && j < k`, and 0 otherwise; `mb(b, k, n, j, c)` is B's under
`j < k && c < n`. `dotp(a, b, m, n, k, r, c, j)` is `ma(.., r, 0) * mb(.., 0, c) + … +
ma(.., r, j-1) * mb(.., j-1, c)`, the dot over the first `j` K-positions (0 for `j <= 0`).
`kclamp(x, k)` is `min(x, k)`. Tile element `(i, jn)` is output `(r0 + i, c0 + jn)` and lives at
`acc[i * 4 + jn]`. In the guide, `px`/`wt` are masked reads of a `u8` pixel row and an `i8` weight
row (0 at positions `t >= len`), `tally` sums the first `j` weights, `conv` is the pixel-times-weight
dot over the first `j` positions, and `pix(img, h, wd, y, x)` is a masked pixel of an `h x wd`
row-major image. int4 values are integers from -8 to 7.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H129` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (on a lemma's `ensures`) | the induction step is missing its hypothesis, or a term of the step is not bounded | the recursive call (R2, R3), the product bound (R1, W1) |
| possible arithmetic underflow/overflow (on `x * y`) | the product of two variables is not bounded before the multiply | `assert(lo <= x * y <= hi) by (nonlinear_arith) requires …;` first (R1) |
| possible arithmetic underflow/overflow (on `s + p`) | nothing bounds the sum the add produces | the bound lemma at the position the sum reaches (W2) |
| possible arithmetic underflow/overflow (on a row-major index `y * wd + x`) | the index is not bounded by the matrix length | the masked-on branch's `nonlinear_arith` index bound (R4) |
| invariant not satisfied before loop | the invariant is false where the loop starts; for an outer invariant it can show at the inner loop's start, which restates it | check the start values, and what the inner list restates |
| invariant not satisfied at end of loop body | one pass does not give the invariant again | the split's second case (R5, W3), the pad call after the K-steps (W4), the clamp (R6) |
| precondition not satisfied (at a helper call) | the helper's `requires` is not known: a running value's invariant, or a restated bound, is missing | the invariant on the local copy (W3), the clamp (R6) |
| assertion failed (on a `nonlinear_arith` assert) | the assert's own `requires` do not give it, or it is false | add the missing factor range; check which way the range is asymmetric (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v[k]` as `v.view().index(k)`, `final(v)` as `mut_ref_future(old(v))`, a
call argument as `tmp%`, and every parameter as `old(x)`, also a by-value one. A chained bound
`lo <= e <= hi` that fails shows as `tmp%% <= tmp%%`: look at the clause, not the tree.

---

## Part 1 · `mac_tile` (with the MILESTONEs `lemma_dotp_bound`, `lemma_dotp_pad`, `mac_one`)

Statement: one trip of the K-loop at offset `k0 < k`. Each of the 16 tile elements starts at its
dot over the first `k0` positions and must end at its dot over the first `kclamp(k0 + 32, k)`.
Every read stays in bounds, and every product and partial sum fits `i32`. Why it holds: each
element takes 32 K-steps; step `j` adds the product at position `k0 + j`, which is masked to 0
once `k0 + j >= k`, so 32 steps reach the dot at `k0 + 32`, and past `k` that is the dot at `k`.
Why `i32` is enough: a product of two `i8` lies in `[-16256, 16384]` (`-128 * 127` and
`(-128) * (-128)`), so a dot over `j <= k` positions lies in `[-16256 j, 16384 j]`, and
`16384 * 131071 <= 2^31 - 1`.

### Bounding a product

**R1 · `assert(lo <= x * y <= hi) by (nonlinear_arith) requires A, B;`** changes the **context**:
the product range becomes known, and an exec `x * y` after it has no overflow goal left. For
signed factors the range is not symmetric: with int4 factors (-8 to 7) the largest product is
`(-8) * (-8) = 64` and the smallest `-8 * 7 = -56`; for `i8` factors it is `[-16256, 16384]`. The
assert sees only its own `requires` and the variables' types, not the function's `requires`.
Placeholders: `x y: i8` with `-8 <= x, y <= 7`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(-56 <= x * y <= 64) by (nonlinear_arith) requires -8 <= x <= 7, -8 <= y <= 7;` | ✗ postcondition `-56 <= z <= 64` · ✗ overflow `x * y` |
| probe `assert(-56 <= x * y <= 64) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(-64 <= x * y <= 56) by (nonlinear_arith) requires -8 <= x <= 7, -8 <= y <= 7;` | ✗ unknown |

The first probe has no `requires`, so `nonlinear_arith` knows only the `i8` range of `x` and `y`.
The second probe has the range the wrong way round.

### Induction on a counter

**R2 · a recursive `proof fn` on an integer `j`** (`decreases j`, the call at `j - 1` under
`j > 0`) changes the **goal list**: the fact at `j` is proved from the fact at `j - 1`. A spec fn
that recurses on `j` (`tally` here, `dotp` in the exercise) unfolds one level where it is
mentioned, and the inner call stays folded, so a fact for every `j` needs the induction. Verus
knows that each `i8` value lies in `[-128, 127]`. Placeholders: `w: Seq<i8>`, `len`, `j >= 0`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_tally_bound(w, len, j - 1);` | ✗ postcondition `-128 * j <= tally(w, len, j) <= 127 * j` |
| probe `assert(tally(w, len, 2) == wt(w, len, 0) + wt(w, len, 1));` | ✗ unknown |

The probe needs two levels of unfolding: `tally(w, len, 1)`, produced by the first, stays folded.

**W1 · R2 + R1:** a bound on `conv` for every `j >= 0`. The call at `j - 1` bounds the first
`j - 1` terms; `nonlinear_arith` bounds the `j`-th product, a `u8` times an `i8`, in
`[-32640, 32385]`. Name the two factors with `let` so the assert's `requires` can mention them.

| Experiment | Verifier |
|---|---|
| off W1 `w1_conv_bound(p, w, len, j - 1);` | ✗ postcondition `-32640 * j <= conv(p, w, len, j) <= 32385 * j` |
| off W1 `assert(-32640 <= x * y <= 32385) by (nonlinear_arith) requires 0 <= x <= 255, -128 <= y <= 127;` | ✗ postcondition `-32640 * j <= conv(p, w, len, j) <= 32385 * j` |

### Past the mask

**R3 · induction down to the mask** changes the **goal list**: for `j >= len`,
`tally(w, len, j) == tally(w, len, len)`, by the call at `j - 1` under `j > len`. The base case is
`j == len`, not 0. One step past `len` is automatic, because the term at position `len` is masked
to 0 (the probe); any number of steps needs the induction. In the exercise the same shape stops
`dotp` at `k`. Placeholders: `w: Seq<i8>`, `0 <= len <= j`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_tally_pad(w, len, j - 1);` | ✗ postcondition `tally(w, len, j) == tally(w, len, len)` |
| probe `assert(tally(w, len, len + 1) == tally(w, len, len));` | ✓ known |

### Masked reads

**R4 · a masked 2D read** changes the **goal list** of the read: test the mask first with `&&`
(M232), then, in the masked-on branch, bound the row-major index with `nonlinear_arith` before
reading. `y < h` alone does not give `y * wd < h * wd`. Its `requires` needs both coordinates.
Placeholders: `img: &Vec<u8>` with `img.len() == h * wd`, a position `(y, x)`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(y * wd + x < h * wd) by (nonlinear_arith) requires y < h, x < wd;` | ✗ overflow `img[y * wd + x]` · ✘ `y * wd < 18446744073709551616` |
| probe `assert(y * wd + x < h * wd) by (nonlinear_arith) requires y < h;` | ✗ unknown |

Verus reports the overflow twice, once per possible `usize` width (32 and 64 bits).

**W2 · R1 + W1 in exec code:** one position of `conv` with an `i32` running value `s`: masked
reads, the product bound before `let q = x * y;` (R1), and, for `s + q`, W1 at `j + 1` where
`j < len`: that bounds the value the add produces, and `32640 * 65000` fits an `i32`. At a
masked-off position (`j >= len`) no call is needed: `q` is 0 and `s` is already an `i32`, so
`s + 0` fits. In the exercise, `mac_one` is this with A and B read by R4.

| Experiment | Verifier |
|---|---|
| off W2 `assert(-32640 <= x * y <= 32385) by (nonlinear_arith) requires 0 <= x <= 255, -128 <= y <= 127;` | ✗ overflow `let q = x * y;` · ✘ `x * y < 2147483648` |
| off W2 `w1_conv_bound(p@, w@, len as int, j + 1);` | ✗ overflow `s + q` · ✘ `s + q < 2147483648` |

### Updating the tile in place

**R5 · a split invariant over a `Vec` updated by `set`** changes the **goal list**:
`forall|t: int| 0 <= t < n ==> v[t] == if t < i { new } else { old }`. The first case carries
the result to the end. The second says what the next entry still holds, so the body can read and
use it. Placeholders: `v: &mut Vec<u32>` of 8 entries, all 10, each raised to 15.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|t: int\| 0 <= t < 8 ==> v[t] == if t < i { 15u32 } else { 10u32 },` | ✗ overflow `v.set(i, x + 5);` · ✗ postcondition `forall\|t: int\| 0 <= t < 8 ==> final(v)[t] == 15` · ✘ `x + 5 < 4294967296` |
| probe `assert(v[i as int] == 10);` | ✓ known |

Write the literals in the `if` as `15u32`, `10u32`: with bare `15` and `10`, rustc stops with
"type annotations needed".

**W3 · R5 in two dimensions, with a local running value:** a 2 x 3 block of counters, entry
`(y, x)` at `v[y * 3 + x]`, each moved from 10 to 14 by four steps. The rows loop splits at row
`y`; the columns loop splits at `(y, x)` in row-major order, `yy < y || (yy == y && xx < x)`.
The steps run on a local copy `s`, kept by its own invariant, and `set` stores it back. The steps
loop does not modify `v`, so what was known about `v` before it is known after it (the probe).
The columns loop restates the rows guard `y < 2`, which keeps the index in range. Each split
marks its `v[…]` term `#[trigger]`. In the exercise the block is the 4 x 4 tile and the steps are
32 calls of `mac_one`.

| Experiment | Verifier |
|---|---|
| off W3 `forall\|yy: int, xx: int\| 0 <= yy < 2 && 0 <= xx < 3 ==> #[trigger] v[yy * 3 + xx] == if yy < y { 14u32 } else { 10u32 },` | ✗ invariant on entry `if yy < y \|\| (yy == y && xx < x) { 14u32 } else { 10u32 }` · ✗ postcondition `final(v)[y * 3 + x] == 14` |
| off W3 `y < 2,` | ✗ overflow `let mut s = v[y * 3 + x];` · ✘ `y * 3 < 18446744073709551616` |
| off W3 `forall\|yy: int, xx: int\| 0 <= yy < 2 && 0 <= xx < 3 ==> #[trigger] v[yy * 3 + xx] == if yy < y \|\| (yy == y && xx < x) { 14u32 } else { 10u32 },` | ✗ invariant on entry `s == 10 + q,` · ✗ invariant maintained `if yy < y { 14u32 } else { 10u32 }` |
| off W3 `s == 10 + q,` | ✗ overflow `s = s + 1;` · ✗ invariant maintained `if yy < y \|\| (yy == y && xx < x) { 14u32 } else { 10u32 }` · ✘ `s + 1 < 4294967296` |
| probe `assert(v[y * 3 + x] == 10);` | ✓ known |

Without the rows split, the columns loop's restated split is false at its start ("before loop").
Without the columns split, the local copy's start value is unknown.

**W4 · R3 + the clamp, inside a helper:** eight masked weights added to a running total `t` from
`tally(.., p)`, `p < len`, reporting the clamped end `if p + 8 < len { p + 8 } else { len }`.
Eight steps reach `tally(.., p + 8)`; when `p + 8` overshoots `len`, R3 at `p + 8` brings that to
`tally(.., len)`. In the exercise this is the pad call after the K-steps loop, at `k0 + 32`.

| Experiment | Verifier |
|---|---|
| off W4 `r3_tally_pad(w@, len as int, p + 8);` | ✗ postcondition `r == tally(w@, len as int, if p + 8 < len { p + 8 } else { len as int })` |

The exercise combines them: W1 and R3 on `dotp` are the two lemmas, W2 with R4's reads is
`mac_one`, and W3's walk with W4's pad call after the steps is `mac_tile`.

## Part 2 · `k_loop`

Statement: the frozen loop starts `acc` at 16 zeros and calls `mac_tile` at `k0 = 0, 32, 64, …`
while `k0 < k`. Prove that afterwards every tile element is its full dot `dotp(.., k)`. You write
only the invariant list, in the gap between the `// END SPEC` line under `while k0 < k` and the
next `// BEGIN SPEC` line. A line put directly under `while k0 < k` is inside the spec region:
it verifies, but `./check` fails with "spec region ... was modified". `mac_tile`'s contract is all the loop
knows about `acc` after a trip, and the frozen `decreases k + 32 - k0` needs nothing from you.

**R6 · a clamped invariant** changes the **goal list** of a loop whose counter steps past its
bound. The last trip can leave the counter beyond the bound, where "the value at the counter" is
no longer what the helper produced (it stopped at the bound). Write the invariant at the clamp:
`d == if p < n { p } else { n }`. On every trip (`p < n`) it says `d == p`, what the helper asks
for; after the last one it says `d == n`, what the ensures asks for. The probe adds `d == p`: the
overshooting trip breaks it. Placeholders: a helper `r6_step8` that moves `d` from `p` to
`if p + 8 < n { p + 8 } else { n }`, and `n <= 1000`.

| Experiment | Verifier |
|---|---|
| off R6 `d == if p < n { p } else { n },` | ✗ precondition `d = r6_step8(d, p, n);` · ✗ postcondition `d == n` · ✘ `d == p` |
| probe `d == p,` | ✗ invariant maintained `d == p,` |

In the exercise the clamp is the spec's own `kclamp`, and the invariant is about all 16 tile
elements at once, a `forall` over `(i, jn)` like the ensures.

## Traps

- **The product range is asymmetric.** `(-128) * (-128) = 16384` but `-128 * 127 = -16256`; a
  symmetric `±16256` is false and `nonlinear_arith` says so (R1). A symmetric `±16384` is true,
  and enough for the overflow checks.
- **`nonlinear_arith` sees only its own `requires`** and the variables' types. Inside a lemma the
  factors are `int`s (`ma(..)`, `mb(..)`), so their `i8` range must be in the `requires`.
- **The `i8` range needs no length facts.** An element `a[t]` of a `Seq<i8>` is known to lie in
  `[-128, 127]` whatever `a.len()` and `t` are, so `-128 <= ma(..) <= 127` holds in the lemma
  with no `requires` about `a.len()`.
- **The bound lemma covers `j <= k` only.** In `mac_one`, call it at `j + 1` only when `j < k`.
  Past `k` the product `p` is 0 and `s` is already an `i32`, so `s + 0` fits with no call.
- **Bound the index inside the masked-on branch** (R4). Outside it, `r * k + j < m * k` need not hold.
- **The tile's split needs its second case** (R5, W3). "Elements before `(i, jn)` are done" alone
  says nothing about the element `mac_one` starts from.
- **Inner loops restate everything they need** (M230): the `requires`, and the outer guards
  `i < 4`, `jn < 4`, which keep `i * 4 + jn` and `r0 + i` in range.
- **The K-steps overshoot `k` in the last tile.** After the 32 steps `s` is at `k0 + 32`; the
  contract wants `kclamp(k0 + 32, k)`: `lemma_dotp_pad` closes the gap when `k0 + 32 > k` (W4).
- **The K-loop counter overshoots too** (R6). An invariant "the tile is at `k0`" breaks on the
  last trip; "the tile is at `kclamp(k0, k)`" does not.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a product of two signed factors | `assert(lo <= x * y <= hi) by (nonlinear_arith) requires A, B;` before `x * y` | R1 |
| a fact for every `j` about a spec fn recursing on `j` | `proof fn … decreases j { if j > 0 { lemma(…, j - 1); } }` | R2 |
| bound a sum of products | R2's induction plus R1's product bound in the step | W1 |
| a masked sum stops growing past the mask | `if j > len { lemma(…, j - 1); }`, requires `0 <= len <= j` | R3 |
| read a masked element of a row-major matrix | `if y < h && x < wd { assert(y * wd + x < h * wd) by (nonlinear_arith) requires y < h, x < wd; img[y * wd + x] } else { 0 }` | R4 |
| one exec step of a dot in `i32` | masked reads, product bound, the bound lemma at `j + 1` where `j < len`, then add | W2 |
| update a `Vec` entry by entry with `set` | `forall\|t: int\| 0 <= t < n ==> v[t] == if t < i { new } else { old }` | R5 |
| walk a 2D block in row-major order | rows split `yy < y`, columns split `yy < y \|\| (yy == y && xx < x)`, a local copy for the inner steps | W3 |
| a helper whose steps overshoot the bound | after the steps, the pad lemma at the overshoot | W4 |
| a loop counter that steps past its bound | `invariant d == if p < n { p } else { n }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
