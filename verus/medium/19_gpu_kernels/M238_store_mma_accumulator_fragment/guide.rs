/* Guide for M238 (Store the mma accumulator fragment).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M238_store_mma_accumulator_fragment/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M238` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 4 x 4 framebuffer tile
painted column by column, not an mma fragment stored lane by lane).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, Vec and v@,
`&mut` parameters with old/final, spec fn, a `mod` with private fields), loop isolation (M037 R3),
and M230: calls on a write-counting buffer, the done/untouched split, nested-loop restating.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer whose pixels change only through one method, paint. px() holds the pixel values
// and hits() counts how many times each pixel was painted. Both are closed: outside `mod fb` all
// that is known about them comes from paint's `ensures`. ok() is open.
pub mod fb {
    use vstd::prelude::*;

    pub struct Frame {
        px: Vec<u32>,
        hits: Ghost<Seq<nat>>,
    }

    impl Frame {
        pub closed spec fn px(&self) -> Seq<u32> {
            self.px@
        }

        pub closed spec fn hits(&self) -> Seq<nat> {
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

// Column-major order on a frame of 2 rows x 4 columns (pixel (row, col) is row * 4 + col):
// step i (0 <= i < 8) paints row i % 2, column i / 2, that is pixel at(i). step_of(k) is the
// inverse: the step that paints pixel k. done(k, i): pixel k is painted once steps 0 .. i-1 ran.
pub open spec fn at(i: int) -> int {
    (i % 2) * 4 + i / 2
}

pub open spec fn step_of(k: int) -> int {
    (k % 4) * 2 + k / 4
}

pub open spec fn done(k: int, i: int) -> bool {
    step_of(k) < i
}

// ==== Part R ==================================================================================

// R1 · an inverse index map as spec fns. With literal divisors the CONTEXT already holds both
// directions (`/` and `%` by a literal are automatic), so the inverse needs no proof, only the
// right formula; a probe checks it. To find it, read the map's digits backwards: at(i) puts i % 2
// in the row and i / 2 in the column, so the row k / 4 and the column k % 4 give them back. The
// last probe is a wrong guess: the forward map's formula applied to k.
proof fn r1_inverse(k: int, i: int)
    requires
        0 <= k < 8,
        0 <= i < 8,
{
    // ? assert(at(step_of(k)) == k);
    // ? assert(step_of(at(i)) == i);
    // ? assert(0 <= step_of(k) < 8);
    // ? assert(at(k / 2 + (k % 2) * 4) == k);
}

// R2 · when a loop does not paint in index order, the counter invariant is ONE formula over all
// pixels, written through the inverse: hits()[k] is 1 if k's step already ran, else 0. It adds
// to the GOAL LIST (kept by each pass) and gives the postcondition at the end. M230's split at
// i (below i done, from i on untouched) is false here: step 1 paints pixel 4, not pixel 1.
fn r2_counter(f: &mut Frame)
    requires
        old(f).ok(),
        old(f).px().len() == 8,
        forall|k: int| 0 <= k < 8 ==> old(f).hits()[k] == 0,
    ensures
        forall|k: int| 0 <= k < 8 ==> final(f).hits()[k] == 1,
{
    for i in 0..8
        invariant
            f.ok(),
            f.px().len() == 8,
            forall|k: int| 0 <= k < 8 ==> f.hits()[k] == if done(k, i as int) { 1nat } else { 0nat },  // ◀ R2
            // ? forall|k: int| 0 <= k < i ==> f.hits()[k] == 1,
    {
        f.paint((i % 2) * 4 + i / 2, 1);
    }
}

// R3 · `#![trigger f.px()[k]]` changes which terms instantiate a forall in the CONTEXT. Without
// it Verus picks done(k, i), a term that contains the loop position: the goal at the end of a
// pass mentions done(k, i + 1), which never matches done(k, i), so the old invariant is never
// used. The buffer read f.px()[k] appears in the goal and, through paint's update, in the old
// state too.
fn r3_trigger(f: &mut Frame, src: &Vec<u32>)
    requires
        src.len() == 8,
        old(f).ok(),
        old(f).px().len() == 8,
    ensures
        forall|k: int| 0 <= k < 8 ==> final(f).px()[k] == src[step_of(k)],
{
    let mut i: usize = 0;
    while i < 8
        invariant
            src.len() == 8,
            f.ok(),
            f.px().len() == 8,
            forall|k: int|
                #![trigger f.px()[k]]  // ◀ R3
                0 <= k < 8 && done(k, i as int) ==> f.px()[k] == src[step_of(k)],
        decreases 8 - i,
    {
        f.paint((i % 2) * 4 + i / 2, src[i]);
        i = i + 1;
    }
}

// R4 · `m[r][c]` on a Vec<Vec<u32>> adds two index goals to the GOAL LIST: r < m.len() and
// c < m[r].len(). The second is about each row, so the `requires` state it as a forall with the
// trigger m[j]; inside a loop that forall is restated like any other `requires` (loop isolation).
fn r4_rows(m: &Vec<Vec<u32>>) -> (w: Vec<u32>)
    requires
        m.len() == 3,
        forall|j: int| 0 <= j < 3 ==> (#[trigger] m[j]).len() == 2,
    ensures
        w.len() == 3,
{
    let mut w: Vec<u32> = Vec::new();
    for j in 0..3
        invariant
            w.len() == j,
            m.len() == 3,
            forall|j2: int| 0 <= j2 < 3 ==> (#[trigger] m[j2]).len() == 2,  // ◀ R4
    {
        // ? assert(m[j as int].len() == 2);
        w.push(m[j][1]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4 with nested loops, and the values tied to the counter: a 4 x 4 tile (pixel
// (row, col) is row * 4 + col) painted column by column, column c outer and row r inner; pixel
// (r, c) gets src[c][r]. The pair that paints pixel k is (col_of(k), row_of(k)) (R1), and pixel
// k is painted once the loops reach (c, r) if its pair comes earlier in column-major order:
// earlier(k, c, r). The counter is R2's formula through earlier. The values need no earlier at
// all: wherever the counter says 1, the pixel holds src at its pair. The same line serves both
// loops, and the verifier has fewer cases to split than with earlier (R3's form also works). The
// inner loop restates the outer guard c < 4 and src's shape (R4, M230 R4). At the inner exit
// the verifier knows only r >= 4 (no r <= 4 is needed), and earlier(k, c, r) is then
// earlier(k, c + 1, 0) because every row is below 4.
pub open spec fn col_of(k: int) -> int {
    k % 4
}

pub open spec fn row_of(k: int) -> int {
    k / 4
}

pub open spec fn earlier(k: int, c: int, r: int) -> bool {
    col_of(k) < c || (col_of(k) == c && row_of(k) < r)
}

fn w1_columns(f: &mut Frame, src: &Vec<Vec<u32>>)
    requires
        src.len() == 4,
        forall|j: int| 0 <= j < 4 ==> (#[trigger] src[j]).len() == 4,
        old(f).ok(),
        old(f).px().len() == 16,
        forall|k: int| 0 <= k < 16 ==> old(f).hits()[k] == 0,
    ensures
        forall|c: int, r: int| 0 <= c < 4 && 0 <= r < 4 ==> final(f).px()[r * 4 + c] == src[c][r],
        forall|k: int| 0 <= k < 16 ==> final(f).hits()[k] == 1,
{
    let mut c: usize = 0;
    while c < 4
        invariant
            src.len() == 4,
            forall|j: int| 0 <= j < 4 ==> (#[trigger] src[j]).len() == 4,
            f.ok(),
            f.px().len() == 16,
            forall|k: int| 0 <= k < 16 ==> f.hits()[k] == if earlier(k, c as int, 0) { 1nat } else { 0nat },
            forall|k: int| 0 <= k < 16 && f.hits()[k] == 1 ==> f.px()[k] == src[col_of(k)][row_of(k)],
        decreases 4 - c,
    {
        let mut r: usize = 0;
        while r < 4
            invariant
                c < 4,  // ◀ W1
                src.len() == 4,
                forall|j: int| 0 <= j < 4 ==> (#[trigger] src[j]).len() == 4,  // ◀ W1
                f.ok(),
                f.px().len() == 16,
                forall|k: int| 0 <= k < 16 ==> f.hits()[k] == if earlier(k, c as int, r as int) { 1nat } else { 0nat },  // ◀ W1
                forall|k: int| 0 <= k < 16 && f.hits()[k] == 1 ==> f.px()[k] == src[col_of(k)][row_of(k)],  // ◀ W1
            decreases 4 - r,
        {
            f.paint(r * 4 + c, src[c][r]);
            r = r + 1;
        }
        c = c + 1;
    }
}

} // verus!
