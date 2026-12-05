/* Guide for H127 (2D ragged tiling covers the matrix once).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition, a call's precondition or an overflow check fails, the ✔/✘ tree under the
    error (--expand-errors) shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H127_ragged_2d_tiling_exactly_once/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H127` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a framebuffer painted column by
column, not a matrix covered by tiles of threads).
Assumed: Verus basics, M229 (gid, the div_mod lemmas, an exists witness) and M230 (a struct with
closed accessors changed only by one method, a ghost write counter, nested loop invariants).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_multiply_divide_lt,
};
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_is_distributive_add_other_way, lemma_mul_is_commutative,
};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer of h rows of w pixels, stored row by row: pixel (y, x) (row y, column x) is
// entry p = y * w + x, so p's row is p / w and its column is p % w. Its pixels change only
// through one method, paint. px() (the pixel values) and hits() (a ghost counter: how many times
// each pixel was painted) are closed: outside `mod fb` all that is known about them comes from
// paint's `ensures`. ok() is open.
pub mod fb {
    use vstd::prelude::*;

    pub struct Frame {
        px: Vec<u32>,
        hits: Ghost<Seq<int>>,
    }

    impl Frame {
        pub closed spec fn px(&self) -> Seq<u32> {
            self.px@
        }

        pub closed spec fn hits(&self) -> Seq<int> {
            self.hits@
        }

        pub open spec fn ok(&self) -> bool {
            self.px().len() == self.hits().len()
        }

        pub fn paint(&mut self, i: usize, v: u32)
            requires
                old(self).ok(),
                i < old(self).px().len(),
            ensures
                final(self).ok(),
                final(self).px() == old(self).px().update(i as int, v),
                final(self).hits() == old(self).hits().update(i as int, old(self).hits()[i as int] + 1),
        {
            self.px.set(i, v);
            self.hits = Ghost(self.hits@.update(i as int, self.hits@[i as int] + 1));
        }
    }
}

use fb::Frame;

// painted(p, w, col, row): when the frame is painted column by column (all of column 0 top to
// bottom, then column 1, ...) and the painter is at (row, col), pixel p is already painted: its
// column comes first, or it is in this column above the painter. Not a prefix of 0, 1, 2, ...
pub open spec fn painted(p: int, w: int, col: int, row: int) -> bool {
    p % w < col || (p % w == col && p / w < row)
}

// ==== Part R ==================================================================================

// R1 · `lemma_fundamental_div_mod(p, w)` changes the CONTEXT: p == w * (p / w) + p % w. With a
// variable w nothing else connects p to its row p / w and its column p % w: Verus knows only
// 0 <= p % w < w by itself. (The arithmetic solver reads w * (p / w) and (p / w) * w as the same
// product, so the goal's order does not matter here.)
proof fn r1_split(p: int, w: int)
    requires
        0 < w,
    ensures
        p == (p / w) * w + p % w,
{
    // ? assert(0 <= p % w < w);
    // ? assert(p == w * (p / w) + p % w);
    lemma_fundamental_div_mod(p, w);  // ◀ R1
}

// R2 · `lemma_multiply_divide_lt(p, w, h)` changes the CONTEXT: from p < w * h (its requires) it
// gives p / w < h: the row of p is a row of the frame. The frame's size is written h * w and the
// requires wants w * h. Here the solver matches the two; when it does not (it depends on the
// file), the call fails with "precondition not satisfied", and `lemma_mul_is_commutative(h, w)`
// before it fixes that.
proof fn r2_row_bound(h: int, w: int, p: int)
    requires
        0 < w,
        0 <= p < h * w,
    ensures
        p / w < h,
{
    // ? assert(p / w < h);
    lemma_multiply_divide_lt(p, w, h);  // ◀ R2
}

// R3 · `lemma_fundamental_div_mod_converse(p, w, y, x)` changes the CONTEXT: when p == y * w + x
// and 0 <= x < w (its requires), the row of p is y and its column x. It decodes an index that
// you built yourself; the requires is already in the order y * w + x.
proof fn r3_decode(y: int, x: int, w: int)
    requires
        0 <= x < w,
    ensures
        (y * w + x) / w == y,
        (y * w + x) % w == x,
{
    lemma_fundamental_div_mod_converse(y * w + x, w, y, x);  // ◀ R3
}

// R4 · `lemma_mul_inequality` and `lemma_mul_is_distributive_add_other_way` change the CONTEXT:
// pixel (y, x) is inside the frame, y * w + x < h * w. Since x < w, it is enough that one row
// more still fits: (y + 1) * w <= h * w (multiply y + 1 <= h by w), and (y + 1) * w is
// y * w + 1 * w (distribute).
proof fn r4_offset_bound(y: int, x: int, w: int, h: int)
    requires
        0 <= y < h,
        0 <= x < w,
    ensures
        y * w + x < h * w,
{
    lemma_mul_inequality(y + 1, h, w);  // ◀ R4
    lemma_mul_is_distributive_add_other_way(w, y, 1);  // ◀ R4
}

// R5 · `assert forall|p| R(p) implies Q(p) by { lemma(p); }` changes the CONTEXT: it calls a
// per-element lemma at an arbitrary p, so afterwards Q holds for every p. A lemma whose ensures
// is about one element (here R2) is never applied by itself to the elements of a forall. Here:
// once the painter has passed the last row (row >= h), the whole column col counts as painted,
// because every pixel's row is below h.
proof fn r5_column_done(w: int, h: int, col: int, row: int)
    requires
        0 < w,
        h <= row,
    ensures
        forall|p: int| 0 <= p < h * w ==> (#[trigger] painted(p, w, col, row) <==> painted(p, w, col + 1, 0)),
{
    assert forall|p: int| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row) <==> painted(p, w, col + 1, 0)) by {
        r2_row_bound(h, w, p);  // ◀ R5
    }
}

// R6 · a counter invariant of the form `hits[p] == if D(p) { 1 } else { 0 }` changes the GOAL
// LIST: it describes a painted set D that need not be a prefix. Here the pixels are painted back
// to front, so after i passes the painted set is the last i pixels. The untouched part (count 0)
// is what makes the next paint's count 0 + 1.
fn r6_back_to_front(f: &mut Frame, n: usize)
    requires
        old(f).ok(),
        old(f).px().len() == n,
        forall|p: int| 0 <= p < n ==> old(f).hits()[p] == 0,
    ensures
        forall|p: int| 0 <= p < n ==> final(f).hits()[p] == 1,
{
    for i in 0..n
        invariant
            f.ok(),
            f.px().len() == n,
            forall|p: int| 0 <= p < n ==> f.hits()[p] == if p >= n - i { 1int } else { 0int },  // ◀ R6
            // ? forall|p: int| 0 <= p < i ==> f.hits()[p] == 1,
    {
        f.paint(n - 1 - i, 7);
    }
}

// R7 · `#[verifier::loop_isolation(false)]` on a fn changes the CONTEXT inside its loops: they see
// the fn's `requires` and what is known before the loop about variables the loop does not change
// (here rows <= 1000 and the outer guard r < rows inside the inner loop). The invariants need to
// describe only what the loop changes.
#[verifier::loop_isolation(false)]  // ◀ R7
fn r7_no_isolation(rows: usize) -> (s: usize)
    requires
        rows <= 1000,
    ensures
        s == rows * 4,
{
    let mut s: usize = 0;
    let mut r: usize = 0;
    while r < rows
        invariant
            r <= rows,
            s == r * 4,
        decreases rows - r,
    {
        let mut col: usize = 0;
        while col < 4
            invariant
                col <= 4,
                s == r * 4 + col,
            decreases 4 - col,
        {
            s = s + 1;
            col = col + 1;
        }
        r = r + 1;
    }
    s
}

// R8 · the trigger of a quantified fact changes the CONTEXT: a forall in a requires (or in an
// invariant) is used only where its trigger term appears. Here the values of the painted pixels
// are 1, and the painted set at (col, row) is the painted set at (col + 1, 0). The goal mentions
// px[p] and painted(p, w, col + 1, 0), never painted(p, w, col, row): a trigger on that term does
// not fire. The indexed term px[p] is in every goal about a pixel's value.
proof fn r8_values_carry(px: Seq<u32>, w: int, h: int, col: int, row: int)
    requires
        px.len() == h * w,
        forall|p: int| 0 <= p < h * w ==> (#[trigger] painted(p, w, col, row) <==> painted(p, w, col + 1, 0)),
        forall|p: int|
            #![trigger painted(p, w, col, row)]
            #![trigger px[p]]  // ◀ R8
            0 <= p < h * w && painted(p, w, col, row) ==> px[p] == 1,
    ensures
        forall|p: int| 0 <= p < h * w && painted(p, w, col + 1, 0) ==> px[p] == 1,
{
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R5: one step of the column-by-column painter, which runs row over
// 0 .. hp-1 with hp >= h and paints only when row < h (the mask). Moving the painter one row
// down adds exactly pixel row * w + col to the painted set, or nothing when the mask is off.
//   unmasked: the pixel is inside the frame (R4) and decodes to (row, col) (R3), so it was not
//   painted yet; for every p: p decodes to (p / w, p % w) (R1) inside the frame (R2), so p is the
//   new pixel exactly when its row is row and its column col. An assert forall does it for
//   every p (R5).
proof fn w1_step(h: int, w: int, col: int, row: int)
    requires
        0 <= col < w,
        0 <= row,
    ensures
        forall|p: int| 0 <= p < h * w ==> (#[trigger] painted(p, w, col, row + 1) <==> (painted(p, w, col, row)
            || (row < h && p == row * w + col))),
        row < h ==> row * w + col < h * w && !painted(row * w + col, w, col, row),
{
    if row < h {
        r4_offset_bound(row, col, w, h);  // ◀ W1
        r3_decode(row, col, w);  // ◀ W1
    }
    assert forall|p: int| 0 <= p < h * w implies (#[trigger] painted(p, w, col, row + 1) <==> (painted(p, w, col, row)
        || (row < h && p == row * w + col))) by {
        r1_split(p, w);  // ◀ W1
        r2_row_bound(h, w, p);  // ◀ W1
    }
}

// W2 · R6 + R7 + W1: the painter, with its loop invariant written once as a spec fn, pinv, used
// by both loops (the outer one at row 0). A lemma called before the mask test, w2_step, states
// pinv at row + 1 for the state AFTER the paint: hits.update(i, hits[i] + 1), the same term
// paint's ensures produce, so the loop body matches it with no further proof. Its body is W1
// (the count of pixel i is 0, and the painted set grows by exactly i); the step from there to
// pinv of the updated sequence is automatic. When the inner loop ends, row >= hp >= h, and the
// whole column counts as painted only because every row is below h: R5 says so.
pub open spec fn pinv(hits: Seq<int>, w: int, h: int, col: int, row: int) -> bool {
    forall|p: int| 0 <= p < h * w ==> hits[p] == if painted(p, w, col, row) { 1int } else { 0int }
}

proof fn w2_step(hits: Seq<int>, w: int, h: int, col: int, row: int)
    requires
        0 <= col < w,
        0 <= row,
        hits.len() == h * w,
        pinv(hits, w, h, col, row),
    ensures
        row < h ==> row * w + col < h * w && pinv(hits.update(row * w + col, hits[row * w + col] + 1), w, h, col, row + 1),
        !(row < h) ==> pinv(hits, w, h, col, row + 1),
{
    w1_step(h, w, col, row);  // ◀ W2
}

#[verifier::loop_isolation(false)]
fn w2_paint_columns(f: &mut Frame, w: usize, h: usize, hp: usize)
    requires
        0 < w,
        h <= hp,
        h * w <= usize::MAX,
        old(f).ok(),
        old(f).px().len() == h * w,
        forall|p: int| 0 <= p < h * w ==> old(f).hits()[p] == 0,
    ensures
        forall|p: int| 0 <= p < h * w ==> final(f).hits()[p] == 1,
{
    let mut col: usize = 0;
    while col < w
        invariant
            f.ok(),
            f.px().len() == h * w,
            pinv(f.hits(), w as int, h as int, col as int, 0),
        decreases w - col,
    {
        let mut row: usize = 0;
        while row < hp
            invariant
                f.ok(),
                f.px().len() == h * w,
                pinv(f.hits(), w as int, h as int, col as int, row as int),
            decreases hp - row,
        {
            proof {
                w2_step(f.hits(), w as int, h as int, col as int, row as int);  // ◀ W2
            }
            if row < h {
                f.paint(row * w + col, 1);
            }
            row = row + 1;
        }
        proof {
            r5_column_done(w as int, h as int, col as int, row as int);  // ◀ W2
        }
        col = col + 1;
    }
}

} // verus!
