# M232 · Masked 2D tile load stays in bounds: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `usize`, `Vec` with `Vec::new`/`push` and its view `v@`, `spec fn`;
`assert(F) by (nonlinear_arith) requires A;` (E016, M057), recalled in R1; the one-lane masked
load of E136 (mask `offs < n`, fill value). **New here:** a 2D mask `r < m && c < k` tested before
the flat index is computed (R2); nested loops, where the inner loop forgets the outer loop's range
(R3) and the invariants come in two levels, full rows and the partial row (R4); `#[trigger]` on a
flat index `t[i * 4 + j]` (R4); and this topic's 2D Triton tile model: a row-major matrix with a
variable row stride `k`, and a 4 x 4 tile whose out-of-range positions get the fill value 0.
The nested loops are the SKELETON's route. The tile is a fixed 4 x 4, so 16 straight-line pushes
through a one-element helper fn (its `ensures` is `masked_at` at one position) also verify; that
route skips R3 and R4 but still needs R1 and R2.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M232` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow on `y * w` or `y * w + x` (✘ `… < 18446744073709551616`) | the exec product may leave `usize`: the verifier does not multiply bounds, so `y < h` does not bound `y * w` | a `nonlinear_arith` assert that bounds the whole index by the buffer length (R1); compute the index only where the mask holds (R2) |
| possible arithmetic underflow/overflow on `row0 + i`-style additions or on a counter inside an inner loop | the inner loop does not know the outer loop's range, nor the function's `requires` | restate them in the inner invariant (R3) |
| precondition not satisfied at `v[idx]` | the read may be out of bounds: `idx < v.len()` is not known | the same `nonlinear_arith` bound (R1) |
| assertion failed on an `assert(…) by (nonlinear_arith) requires …;` | its own `requires` do not imply the fact: it sees nothing else | add the missing bound to its `requires` (R1) |
| invariant not satisfied at end of loop body, on the outer loop's full-rows `forall` | the inner loop did not say what it wrote: the row it just finished is unknown | the inner loop's partial-row invariant (R4) |
| invariant not satisfied before loop, on an inner invariant | the outer invariant does not supply it at `j = 0` | give the outer loop the same fact (R4) |
| Could not automatically infer triggers for this quantifier | Verus stops before verifying: every term in the `forall` does arithmetic on the bound variables | mark the indexed term: `#[trigger] t[ii * 4 + jj]` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only. `clip(usize, e)` is `e` as a `usize`; two lines (`< 4294967296`, `< 18446744073709551616`) are the two possible widths of `usize` |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. In a
postcondition tree every parameter appears as `old(x)`, also a by-value one; in an overflow tree
parameters appear bare (`r * k`, `row0 + i`). A chained comparison such as `0 <= i < 4` appears in
a postcondition tree as `let tmp%% = 0 in let tmp%% = i in let tmp%% = 4 in tmp%% <= tmp%% && tmp%%
< tmp%%`: read it as `0 <= i < 4`, and look at the part after `==>`.

---

## Part 1 · `load_tile`

Statement: the model is Triton's matmul tutorial loading one tile of `A`,
`a = tl.load(a_ptrs, mask=..., other=0.0)`, with `i32` values and a 4 x 4 tile
(BLOCK_SIZE_M = BLOCK_SIZE_K = 4). `A` is an `m x k` matrix stored **row-major** in one `Vec` `a`:
element `(r, c)` (row `r`, column `c`) sits at `a[r * k + c]`, so `a.len() == m * k` and the row
stride is the variable `k`. The tile starts at `(row0, col0)`; tile element `(i, j)` is matrix
element `(row0 + i, col0 + j)` when the **mask** `row0 + i < m && col0 + j < k` holds, and `0`
otherwise. The last tiles of a matrix whose size is not a multiple of 4 hang over its bottom or
right edge. A masked-off lane's flat index may lie past the end of `a`: no read may go out of
bounds and no index computation may overflow `usize`. The verifier checks those two things and the
values in `t`; it does not check which in-bounds positions the code reads. (The tutorial's A load
wraps rows with `% M` and masks only K; the 2D `&` mask here is the one its C store uses.)
`masked_at(a, m, k, r, c)` is the value for matrix position `(r, c)`. `load_tile` returns the 16 values row by row: tile element `(i, j)`
at `t[i * 4 + j]`. The `requires` bound `row0 + 4` and `col0 + 4`, so the tile's row and column
numbers fit in `usize`.

### The flat index is in bounds

**R1 · `assert(y * w + x < h * w) by (nonlinear_arith) requires y < h, x < w;`** adds its
`requires` to the **goal list** (each is a goal at the assert), then changes the **context**:
the flat index of an in-range pixel is below the buffer length `h * w`. Without it, `y * w` and
`h * w` are two opaque products to the verifier, which does not multiply bounds: so the exec
`y * w` may overflow and the read `fb[y * w + x]` may be out of bounds. `nonlinear_arith` sees
only its own `requires` and the types of its variables (`usize`, so `>= 0`), not the function's
`requires`: with `requires y < h` alone it fails. Once the index is below `fb.len()`, which is a
`usize`, neither `y * w` nor `+ x` can overflow. Placeholders: a framebuffer `fb: &Vec<u8>` of
`h` rows of `w` pixels, pixel `(y, x)` at `fb[y * w + x]`.

| Experiment | Verifier |
|---|---|
| probe `assert(y * w < h * w);` | ✗ unknown |
| probe `assert(y * w + x < h * w) by (nonlinear_arith) requires y < h;` | ✗ unknown |
| off R1 `assert(y * w + x < h * w) by (nonlinear_arith) requires y < h, x < w;` | ✗ overflow `fb[y * w + x]` · ✗ precondition `fb[y * w + x]` · ✗ overflow `fb[y * w + x]` · ✘ `clip(usize, y * w) + x < 18446744073709551616` |

### The mask comes first

**R2 · `if c1 && c2 { … } else { … }`** changes the **context**: the then branch knows `c1` and
`c2`; the else branch knows only `!(c1 && c2)`, that is, at least one fails, but not which. Code
that needs both facts goes inside the then branch. That includes computing the flat index: before
the test the row number is any `usize`, and `y * 8 + x` may overflow. Placeholders: a framebuffer
8 pixels wide, `fb.len() == h * 8`, pixel `(y, x)` at `fb[y * 8 + x]` (a literal width, so the
bound is linear and needs no R1), background 0.

| Experiment | Verifier |
|---|---|
| probe `let bad: usize = y * 8 + x;` | ✗ overflow `let bad: usize = y * 8 + x;` · ✗ overflow `let bad: usize = y * 8 + x;` · ✘ `clip(usize, y * 8) + x < 18446744073709551616` |
| probe `assert(y < h && x < 8);` | ✓ known |
| probe `assert(x >= 8);` | ✗ unknown |

In the exercise the mask is the `&&` of a row test and a column test, exactly as `masked_at`
writes it; the `ensures` arm for a masked-off lane is `0`.

### Nested loops

**R3 · an inner loop is isolated too** (the **context**): inside it the verifier knows the inner
invariant and `lo <= j < hi`, but not the outer loop's `lo <= i < hi`, nor the function's
`requires`. A fact the inner body needs from outside is restated in the inner invariant. It holds
on entry, because the outer body knows it there. Placeholders: `h: usize` with `h <= 1000`, a
counter `c` of `y * 5 + x` pixels.

| Experiment | Verifier |
|---|---|
| off R3 `y < h,` | ✗ overflow `c = c + 1;` · ✘ `c + 1 < 18446744073709551616` |

Without `y < h` the counter `c == y * 5 + x` is unbounded, so `c + 1` may overflow.

**R4 · two-level invariants for a Vec built row by row**, each `forall` with
**`#[trigger]` on the flat index**, change the **goal list**. Pixel `(y, x)` of a 3 x 5 picture is
pushed at position `y * 5 + x`. The outer loop keeps the length `img.len() == y * 5` and "every
pixel of the full rows `yy < y` is right". The inner loop keeps the full rows too, the length
`img.len() == y * 5 + x`, and the **partial row**: every pixel `(y, xx)` with `xx < x`. When the
inner loop ends (`x = 5`) the partial row is complete, and together with the full rows it is the
outer invariant at `y + 1`. In each `forall` every term does arithmetic on the bound variables
(`img[yy * 5 + xx]`, `shade(yy + xx)`; in the exercise `t[ii * 4 + jj]` and
`masked_at(…, row0 + ii, col0 + jj)`), and Verus then stops with "Could not automatically infer
triggers for this quantifier": mark the indexed term, `#[trigger] img[yy * 5 + xx]`. (This is not
a toggle in the guide: without a trigger the file never gets as far as verifying.) Placeholders: a
checkerboard that colours pixel `(y, x)` `shade(y + x)`, 255 where `y + x` is even and 0 where it
is odd.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|yy: int, xx: int\| 0 <= yy < y && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),` | ✗ invariant on entry `forall\|yy: int, xx: int\| 0 <= yy < y && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),` · ✗ postcondition `forall\|yy: int, xx: int\| 0 <= yy < 3 && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),` · ✘ `img.view().index(yy * 5 + xx) == shade(yy + xx)` |
| off R4 `forall\|xx: int\| 0 <= xx < x ==> #[trigger] img[y * 5 + xx] == shade(y + xx),` | ✗ invariant maintained `forall\|yy: int, xx: int\| 0 <= yy < y && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),` |
| probe `assert(img[y * 5 + x] == shade(y + x));` | ✓ known |

The first row: without the outer full-rows invariant, the inner loop's copy of it has nothing to
start from ("invariant on entry"), and the postcondition loses every pixel. The second: without
the partial row, the outer loop cannot show its full-rows invariant for `y + 1`, and the error
points at the outer invariant, not at the line you removed. The probe: right after a `push`, the
pixel at `y * 5 + x` is known, since `img.len()` was `y * 5 + x` before it.

### Worked combination

**W1 · R2 + R1:** a clipped read from a **padded** framebuffer: each row is stored in `pitch`
slots, the first `w <= pitch` of them pixels, so pixel `(y, x)` sits at `fb[y * pitch + x]` and
`fb.len() == h * pitch`. Outside the picture the result is the background `bg`. The mask goes in the
`if` (R2), and inside it `nonlinear_arith` bounds the flat index (R1). The bound needs the column
below the **stride**, `x < pitch`; the mask gives `x < w`, and `w <= pitch` turns that into
`x < pitch` at the assert, where its `requires` are checked with everything known there.

| Experiment | Verifier |
|---|---|
| off W1 `assert(y * pitch + x < h * pitch) by (nonlinear_arith) requires y < h, x < pitch;` | ✗ overflow `fb[y * pitch + x]` · ✗ overflow `fb[y * pitch + x]` · ✘ `y * pitch < 18446744073709551616` |

The exercise puts a read of this shape inside R4's two loops. Its stride is `k`, the number of
columns, and its row and column numbers are offset by the tile corner.

## Traps

- **The verifier does not multiply bounds.** `r < m` does not give `r * k < m * k`, so the exec
  product `r * k` is an overflow goal and the read an unproved bounds goal until one
  `nonlinear_arith` assert bounds the whole index (R1). Its `requires` must name both the row
  bound and the column bound: it sees nothing else.
- **Compute the flat index only under the mask** (R2). For a masked-off lane the index can be far
  past the buffer, and even the exec multiplication may overflow `usize`.
- **The mask is `r < m && c < k`, not a test against `a.len()`.** A column `c >= k` with a small
  row still gives an index below `a.len()`, but it is the next row's element: the `ensures` wants
  the fill value there.
- **The inner loop forgets the outer one** (R3). `i < 4` is known in the outer body, not in the
  inner loop, and `row0 + i` needs it. The three `requires` must be restated in both loops.
- **Two levels of "right so far"** (R4). The inner loop must carry the full rows and the partial
  row; without the partial row, the error appears on the outer invariant.
- **Each `forall` over flat positions needs `#[trigger]`** (R4): copy the `ensures`' choice, the
  `t[…]` term.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| flat index of `(y, x)` in an `h x w` row-major buffer is in bounds | `assert(y * w + x < h * w) by (nonlinear_arith) requires y < h, x < w;` | R1 |
| test a 2D mask before indexing | `if y < h && x < w { /* index here */ } else { /* fill value */ }` | R2 |
| an outer range fact inside an inner loop | restate it in the inner invariant: `y < h,` | R3 |
| a Vec built row by row, row length `L` | outer `v.len() == y * L` + full rows; inner `v.len() == y * L + x` + full rows + partial row | R4 |
| a `forall` over flat positions | `forall\|yy: int, xx: int\| … ==> #[trigger] v[yy * L + xx] == …` | R4 |
| clipped read from a padded buffer (stride `pitch`) | `if y < h && x < w { assert(y * pitch + x < h * pitch) by (nonlinear_arith) requires y < h, x < pitch; … }` | W1 |
| matrix element `(r, c)` of a row-major `m x k` matrix | `a[r * k + c]`, with `a.len() == m * k` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
