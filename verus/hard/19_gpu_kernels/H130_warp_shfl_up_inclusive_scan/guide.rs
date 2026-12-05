/* Guide for H130 (Warp inclusive scan by shuffle-up).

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
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H130_warp_shfl_up_inclusive_scan/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H130` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-pixel framebuffer rows, not
warp lanes or sums).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int), recursive spec fns with
`decreases`, induction in a proof fn (E010, M234 R1), `forall` with `#[trigger]`. The problem bans
reveal_with_fuel, compute and compute_only, so this guide does not use them either.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer row px of pixel values; a pixel is lit when it is nonzero. lit(px, lo, hi) counts
// the lit pixels in columns lo to hi - 1. It peels off its LAST column.
pub open spec fn lit(px: Seq<int>, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if lo >= hi { 0 } else { lit(px, lo, hi - 1) + (if px[hi - 1] != 0 { 1nat } else { 0nat }) }
}

// A 16-pixel row scrolled right by k columns: column c shows column c - k, or black (0) when
// c - k is off the row.
pub open spec fn scroll(px: Seq<int>, k: int) -> Seq<int> {
    Seq::new(16, |c: int| if 0 <= c - k < 16 { px[c - k] } else { 0 })
}

// A tile width that doubles while it is in (0, 16).
pub open spec fn grow(s: int) -> int
    decreases 32 - s,
{
    if 0 < s < 16 { grow(2 * s) } else { s }
}

// One dilation pass with reach s on a 16-pixel row: column c keeps the brighter of itself and
// column c - s (when c >= s). dilate_from runs the passes s, 2s, 4s, ... while s is in (0, 16).
pub open spec fn dilate(w: Seq<int>, s: int) -> Seq<int> {
    Seq::new(16, |c: int| if c >= s && w[c - s] > w[c] { w[c - s] } else { w[c] })
}

pub open spec fn dilate_from(w: Seq<int>, s: int) -> Seq<int>
    decreases 32 - s,
{
    if 0 < s < 16 { dilate_from(dilate(w, s), 2 * s) } else { w }
}

// ==== Part R ==================================================================================

// R1 · a recursive proof fn is a proof by induction. `decreases e` changes the GOAL LIST: the
// lemma may call itself, and each call adds the goal that e is smaller there and still >= 0. The
// call changes the CONTEXT: its ensures at the smaller arguments is known afterwards. lit peels
// off its LAST column, so the call moves hi down by one and keeps lo.
proof fn r1_lit_bound(px: Seq<int>, lo: int, hi: int)
    requires
        lo <= hi,
    ensures
        lit(px, lo, hi) <= hi - lo,
    decreases hi - lo,
{
    if lo < hi {
        // ? assert(lit(px, lo, hi - 1) <= hi - 1 - lo);
        r1_lit_bound(px, lo, hi - 1);  // ◀ R1
    }
}

// R2 · the verifier unfolds a recursive spec fn ONE level per term it sees. lit(px, c, c + 1)
// unfolds to lit(px, c, c) + (one column), but the new term lit(px, c, c) stays folded. An
// assert that mentions it changes the CONTEXT: it is unfolded too, to 0.
proof fn r2_one_column(px: Seq<int>, c: int)
    ensures
        lit(px, c, c + 1) == (if px[c] != 0 { 1nat } else { 0nat }),
{
    // ? assert(lit(px, c, c + 1) == lit(px, c, c) + (if px[c] != 0 { 1nat } else { 0nat }));
    assert(lit(px, c, c) == 0);  // ◀ R2
}

// R3 · `assert forall|c: int| R(c) implies Q(c) by { … }` changes the CONTEXT: inside the block c
// is an arbitrary value with R(c) known, and the block may call lemmas at arguments built from
// c. Afterwards forall c. R(c) ==> Q(c) is known. A lemma call cannot name c outside the block.
proof fn r3_tail_bounds(px: Seq<int>)
    ensures
        forall|c: int| 0 <= c <= 16 ==> #[trigger] lit(px, c, 16) <= 16 - c,
{
    assert forall|c: int| 0 <= c <= 16 implies #[trigger] lit(px, c, 16) <= 16 - c by {
        r1_lit_bound(px, c, 16);  // ◀ R3
    }
    // ? assert(lit(px, 3, 16) <= 13);
}

// R4 · `Seq::new(n, |i: int| f(i))` changes the CONTEXT by itself: its length is n, and its entry
// at i is f(i) for 0 <= i < n (nothing is known outside that range). Unfolding an entry puts the
// terms of f(i) in front of the verifier, such as px[c - k] here, and a `forall` in the requires
// whose trigger is px[_] then fires at c - k without help.
proof fn r4_scroll(px: Seq<int>, k: int)
    requires
        px.len() == 16,
        forall|c: int| 0 <= c < 16 ==> #[trigger] px[c] >= 0,
    ensures
        forall|c: int| 0 <= c < 16 ==> #[trigger] scroll(px, k)[c] >= 0,
{
    // ? assert(scroll(px, k).len() == 16);
    // ? assert(scroll(px, k)[20] == 0);
}

// R5 · induction on a parameter that DOUBLES. The measure must be smaller at the call and still
// >= 0 there (GOAL LIST). With 0 < s < 16 the call at 2 * s has 32 - 2 * s > 0, so 32 - s works;
// 16 - s would not (16 - 2 * s < 0 once s > 8). The call changes the CONTEXT as in R1.
proof fn r5_grow(s: int)
    requires
        s >= 1,
    ensures
        grow(s) >= 16,
    decreases 32 - s,
{
    if s < 16 {
        // ? r5_grow(4 * s);
        // ? r5_grow(s);
        r5_grow(2 * s);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 with a case split: a lemma whose requires holds only in one branch. For every
// end column c, the lit pixels from column k to c are at most c - k when c >= k; when c < k the
// range is empty and lit unfolds to 0 by itself. r1_lit_bound needs lo <= hi, so call it in the
// c >= k branch only.
proof fn w1_from_column(px: Seq<int>, k: int)
    ensures
        forall|c: int| 1 <= c <= 16 ==> #[trigger] lit(px, k, c) <= (if c >= k { c - k } else { 0 }),
{
    assert forall|c: int| 1 <= c <= 16 implies #[trigger] lit(px, k, c) <= (if c >= k { c - k } else { 0 }) by {
        // ? r1_lit_bound(px, k, c);
        if c >= k {
            r1_lit_bound(px, k, c);  // ◀ W1
        }
    }
}

// W2 · R5 + generalizing the start value. dilate_from(px, 1) unfolds to
// dilate_from(dilate(px, 1), 2): after one pass the row is no longer px, so a lemma about px alone
// cannot call itself. State it for ANY row w at ANY reach s that satisfies an invariant relating
// w to px (here: w has 16 columns, each at least as bright as in px), recurse on s with the
// measure of dilate_from, and get the goal as the call at w = px, s = 1. The invariant's requires
// at the recursive call is the "one pass keeps it" fact; here the verifier proves it from R4.
proof fn w2_from(px: Seq<int>, w: Seq<int>, s: int)
    requires
        s >= 1,
        w.len() == 16,
        forall|c: int| 0 <= c < 16 ==> #[trigger] w[c] >= px[c],
    ensures
        dilate_from(w, s).len() == 16,
        forall|c: int| 0 <= c < 16 ==> #[trigger] dilate_from(w, s)[c] >= px[c],
    decreases 32 - s,
{
    if s < 16 {
        w2_from(px, dilate(w, s), 2 * s);  // ◀ W2
    }
}

proof fn w2_brighter(px: Seq<int>)
    requires
        px.len() == 16,
    ensures
        forall|c: int| 0 <= c < 16 ==> #[trigger] dilate_from(px, 1)[c] >= px[c],
{
    // ? assert(dilate_from(px, 1) == dilate_from(dilate(px, 1), 2));
    w2_from(px, px, 1);  // ◀ W2
}

} // verus!
