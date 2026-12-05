/* Guide for M230 (vectorAdd launch writes each output once).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M230_vector_add_launch_exactly_once/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M230` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer pixels painted row
by row, not array elements written by threads).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, Vec and v@,
`&mut` parameters with old/final, spec fn, a `mod` with private fields), and loop isolation:
a loop does not see the function's `requires` (M037 R3).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer whose pixels change only through one method, paint. The fields are private to
// `mod fb`, so code outside the module sees a Frame only through spec accessors: px() (the pixel
// values) and hits() (a ghost counter: how many times each pixel was painted). Both are closed:
// outside the module their bodies are unknown, and all that is known about them comes from
// paint's `ensures`. ok() is open: outside the module its body px().len() == hits().len() is known.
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

// ==== Part R ==================================================================================

// R1 · a call `f.paint(i, v)` on a `&mut` struct changes the CONTEXT: afterwards paint's `ensures`
// is all that is known about f. Entry i of px() and hits() changed (a Seq update), every other
// entry kept its old value, and ok() still holds. Nothing else: px() and hits() are closed.
fn r1_call(f: &mut Frame)
    requires
        old(f).ok(),
        old(f).px().len() == 4,
        old(f).hits()[2] == 0,
    ensures
        final(f).px()[2] == 7,
        final(f).hits()[2] == 2,
{
    f.paint(2, 5);
    f.paint(2, 7);  // ◀ R1
    // ? assert(f.hits()[1] == old(f).hits()[1]);
    // ? assert(f.hits()[1] == 0);
}

// R2 · a `&mut` struct that a loop changes is described, inside and after the loop, only by the
// invariant. Carry `f.ok()` and the length of px() in it: they are paint's `requires`, so without
// them the next call fails. (px() is closed, so its length is not tied to any Vec's length.)
fn r2_loop_buffer(f: &mut Frame, n: usize)
    requires
        old(f).ok(),
        old(f).px().len() == n,
    ensures
        forall|k: int| 0 <= k < n ==> final(f).px()[k] == 9,
{
    for i in 0..n
        invariant
            f.ok(),  // ◀ R2
            f.px().len() == n,  // ◀ R2
            forall|k: int| 0 <= k < i ==> f.px()[k] == 9,
    {
        f.paint(i, 9);
    }
}

// R3 · "every pixel painted exactly once" is a fact about the counter hits(). Split the invariant
// at the loop position i: below i every count is 1 (done), from i on every count is still 0
// (untouched). The untouched half is what makes the next paint's count 0 + 1 == 1; without it,
// the count at i is "its old value + 1" for an unknown old value.
fn r3_once(f: &mut Frame, n: usize)
    requires
        old(f).ok(),
        old(f).px().len() == n,
        forall|k: int| 0 <= k < n ==> old(f).hits()[k] == 0,
    ensures
        forall|k: int| 0 <= k < n ==> final(f).hits()[k] == 1,
{
    for i in 0..n
        invariant
            f.ok(),
            f.px().len() == n,
            forall|k: int| 0 <= k < i ==> f.hits()[k] == 1,  // ◀ R3
            forall|k: int| i <= k < n ==> f.hits()[k] == 0,  // ◀ R3
    {
        f.paint(i, 3);
    }
}

// R4 · loop isolation also holds between two nested loops: the inner loop sees neither the
// function's `requires` nor the outer loop's invariant, nor the outer loop's range fact r < rows
// (the guard, for a `while`). Restate in the inner invariant what its body needs, including
// r < rows. Here both bound s + 1.
fn r4_nested(rows: usize) -> (s: usize)
    requires
        rows <= 1000,
    ensures
        s == rows * 4,
{
    let mut s: usize = 0;
    for r in 0..rows
        invariant
            rows <= 1000,
            s == r * 4,
    {
        for col in 0..4
            invariant
                rows <= 1000,  // ◀ R4
                r < rows,  // ◀ R4
                s == r * 4 + col,
        {
            s = s + 1;
        }
    }
    s
}

// R5 · a quantified `requires` that the loop body needs is restated in the invariant too, here the
// range of each sum p[k] + q[k] (two i16 audio streams mixed sample by sample). Write the range as
// two comparisons joined by &&. The chained form `lo <= p[k] + q[k] <= hi` hides p[k] and q[k]
// from Verus's trigger choice, and it stops before verifying: "Could not automatically infer
// triggers for this quantifier".
fn r5_mix(p: &Vec<i16>, q: &Vec<i16>) -> (w: Vec<i16>)
    requires
        p.len() == q.len(),
        forall|k: int| 0 <= k < p.len() ==> -32768 <= p[k] + q[k] && p[k] + q[k] <= 32767,
    ensures
        w.len() == p.len(),
{
    let mut w: Vec<i16> = Vec::new();
    for i in 0..p.len()
        invariant
            w.len() == i,
            p.len() == q.len(),
            forall|k: int| 0 <= k < p.len() ==> -32768 <= p[k] + q[k] && p[k] + q[k] <= 32767,  // ◀ R5
            // ? forall|k: int| 0 <= k < p.len() ==> -32768 <= p[k] + q[k] <= 32767,
    {
        w.push(p[i] + q[i]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 with a mask: a loop over 0..cap (cap >= n) paints only the pixels below n; the last
// passes are masked off by `if i < n`. Both halves of the split stop at n: past n there are no
// pixels, and hits() says nothing there.
fn w1_masked(f: &mut Frame, n: usize, cap: usize)
    requires
        old(f).ok(),
        old(f).px().len() == n,
        n <= cap,
        forall|k: int| 0 <= k < n ==> old(f).hits()[k] == 0,
    ensures
        forall|k: int| 0 <= k < n ==> final(f).hits()[k] == 1,
{
    for i in 0..cap
        invariant
            f.ok(),
            f.px().len() == n,
            forall|k: int| 0 <= k < n && k < i ==> f.hits()[k] == 1,  // ◀ W1
            forall|k: int| i <= k < n ==> f.hits()[k] == 0,  // ◀ W1
            // ? forall|k: int| 0 <= k < i ==> f.hits()[k] == 1,
    {
        if i < n {
            f.paint(i, 1);
        }
    }
}

// W2 · R2 + R3 + R4: a frame of rows x 8 pixels painted row by row; pixel (r, col) is r * 8 + col.
// The outer split point is the first pixel of row r, r * 8; the inner one is the current pixel,
// r * 8 + col. The inner loop restates r < rows and the bound on rows (R4). At its exit col == 8,
// and r * 8 + 8 is the next row's first pixel. (A `for` loop knows its own range, 0 <= col <= 8;
// a `while` loop knows only its invariant, so there col <= 8 is a clause you write.)
fn w2_rows(f: &mut Frame, rows: usize)
    requires
        rows <= 1000,
        old(f).ok(),
        old(f).px().len() == rows * 8,
        forall|k: int| 0 <= k < rows * 8 ==> old(f).hits()[k] == 0,
    ensures
        forall|k: int| 0 <= k < rows * 8 ==> final(f).hits()[k] == 1,
{
    for r in 0..rows
        invariant
            rows <= 1000,
            f.ok(),
            f.px().len() == rows * 8,
            forall|k: int| 0 <= k < r * 8 ==> f.hits()[k] == 1,
            forall|k: int| r * 8 <= k < rows * 8 ==> f.hits()[k] == 0,
    {
        for col in 0..8
            invariant
                rows <= 1000,
                r < rows,  // ◀ W2
                f.ok(),
                f.px().len() == rows * 8,
                forall|k: int| 0 <= k < r * 8 + col ==> f.hits()[k] == 1,  // ◀ W2
                forall|k: int| r * 8 + col <= k < rows * 8 ==> f.hits()[k] == 0,  // ◀ W2
        {
            f.paint(r * 8 + col, 1);
        }
    }
}

} // verus!
