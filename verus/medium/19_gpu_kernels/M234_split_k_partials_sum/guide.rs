/* Guide for M234 (Split-K partials add up to the full dot).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or a lemma call fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M234_split_k_partials_sum/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M234` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer rows and pixels, not
dot products or K-slices).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int), recursive spec fns with
`decreases`, spec `/` and `%` on int.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod};
use vstd::arithmetic::mul::{lemma_mul_is_distributive_add_other_way};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer row px of pixel values; a pixel is lit when it is nonzero. lit(px, lo, hi) counts
// the lit pixels in columns lo to hi - 1. Like the exercise's dot, it peels off its FIRST element.
pub open spec fn lit(px: Seq<int>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo >= hi { 0 } else { (if px[lo] != 0 { 1int } else { 0int }) + lit(px, lo + 1, hi) }
}

// clip(x, len) = min(x, len): a byte offset clipped to the end of a buffer of len bytes.
pub open spec fn clip(x: int, len: int) -> int {
    if x < len { x } else { len }
}

// A square n x n framebuffer stored row by row in px: pixel (i, i) is px[i * n + i].
// diag(px, j, n) counts the lit pixels among the first j pixels of the diagonal. It peels off the
// LAST one, so it unfolds from j to j - 1 with n unchanged.
pub open spec fn diag(px: Seq<int>, j: int, n: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { diag(px, j - 1, n) + (if px[(j - 1) * n + (j - 1)] != 0 { 1int } else { 0int }) }
}

// ==== Part R ==================================================================================

// R1 · a recursive proof fn is a proof by induction. `decreases e` (between the ensures and the
// body) changes the GOAL LIST: the lemma may now call itself, and each call adds the goal that e
// is smaller there and still >= 0. The call changes the CONTEXT: its ensures at the smaller
// arguments (the induction hypothesis) is known afterwards. The verifier unfolds lit only ONE
// level by itself; the call supplies the rest of the range.
proof fn r1_lit_bound(px: Seq<int>, lo: int, hi: int)
    requires
        lo <= hi,
    ensures
        lit(px, lo, hi) <= hi - lo,
    decreases hi - lo,  // ◀ R1
{
    if lo < hi {
        // ? assert(lit(px, lo, hi) == (if px[lo] != 0 { 1int } else { 0int }) + lit(px, lo + 1, hi));
        // ? assert(lit(px, lo + 1, hi) <= hi - lo - 1);
        // ? r1_lit_bound(px, lo, hi);
        r1_lit_bound(px, lo + 1, hi);  // ◀ R1
    }
}

// R2 · `lemma_mul_is_distributive_add_other_way(x, y, z);` changes the CONTEXT: afterwards
// (y + z) * x == y * x + z * x is known. The sum stands on the LEFT of the product and x, the
// factor on the right, is the first argument. To the verifier (r + h) * w and r * w are two
// unrelated opaque products until this lemma links them.
proof fn r2_distrib(r: int, h: int, w: int)
    ensures
        (r + h) * w == r * w + h * w,
{
    // ? assert((r + h) * w == r * w + h * w);
    lemma_mul_is_distributive_add_other_way(w, r, h);  // ◀ R2
}

// R3 · `lemma_fundamental_div_mod(a, d);` (d != 0) changes the CONTEXT: afterwards
// a == d * (a / d) + a % d is known. For a divisor that is a variable the verifier knows only
// 0 <= a % d < d by itself; with the identity, that bound says d * (a / d) is more than a - d.
proof fn r3_floor_above(a: int, d: int)
    requires
        d > 0,
    ensures
        a - d < d * (a / d),
{
    // ? assert(0 <= a % d < d);
    // ? assert(a - d < d * (a / d));
    lemma_fundamental_div_mod(a, d);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R2 + min clamping: two scanlines of pitch w, starting at row r, clipped to a buffer of len
// bytes. Their clipped extent never runs backwards and holds at most 2 * w bytes. The verifier
// splits the clip cases by itself; what it lacks is the link between r * w and (r + 2) * w (R2).
proof fn w1_two_rows(r: int, w: int, len: int)
    requires
        w >= 0,
    ensures
        clip(r * w, len) <= clip((r + 2) * w, len),
        clip((r + 2) * w, len) - clip(r * w, len) <= 2 * w,
{
    lemma_mul_is_distributive_add_other_way(w, r, 2);  // ◀ W1
}

// W2 · R1 when the count is also a shape parameter. The goal diag(px, n, n) <= n uses n twice:
// as the number of diagonal pixels and as the row length that places them. A recursive call at
// n - 1 would change both, and so every pixel address. Generalize: a helper proves the fact for
// every count j with the shape n fixed, by induction on j alone; the goal is the helper at j = n.
proof fn w2_diag_prefix(px: Seq<int>, j: int, n: int)
    requires
        j >= 0,
    ensures
        diag(px, j, n) <= j,
    decreases j,
{
    if j > 0 {
        w2_diag_prefix(px, j - 1, n);  // ◀ W2
    }
}

proof fn w2_diag(px: Seq<int>, n: int)
    requires
        n >= 0,
    ensures
        diag(px, n, n) <= n,
{
    w2_diag_prefix(px, n, n);  // ◀ W2
}

} // verus!
