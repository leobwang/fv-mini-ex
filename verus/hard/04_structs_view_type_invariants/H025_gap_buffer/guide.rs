/* Guide for H025 (Gap buffer text editor).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H025_gap_buffer/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H025` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus H025`,
    which prints all of Verus's output; the plain `./check verus H025` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a shelf, plain Vecs).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, Seq
subrange and concatenation, &mut with old/final), Rust modules with private fields, impl View
(E088), use_type_invariant on &self and &mut self (E089, M051), field assignments that re-check
the invariant (M051).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Shelf is a plank of slots `books` (one u8 colour code per slot) with two bookends standing at
// slots a and b, a <= b <= books.len(). Its view is the row of books between the bookends,
// books[a..b). The type invariant is about the two positions only: it says nothing about the
// colours. A Rack is the opposite: every peg holds a number below 10, so its invariant
// constrains every cell.
mod shelf {
    use vstd::prelude::*;

    pub struct Shelf {
        books: Vec<u8>,
        a: usize,
        b: usize,
    }

    impl View for Shelf {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Seq<u8> {
            self.books@.subrange(self.a as int, self.b as int)
        }
    }

    pub struct Rack {
        pegs: Vec<u8>,
    }

    impl Rack {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            forall|i: int| 0 <= i < self.pegs.len() ==> self.pegs[i] < 10
        }

        // R2 (contrast) · an IndexMut write into a cell that the invariant constrains.
        fn r2_rack(&mut self) {
            proof { use_type_invariant(&*self); }
            if self.pegs.len() > 0 {
                // ? self.pegs[0] = 5;
            }
        }
    }

    impl Shelf {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            &&& self.a <= self.b
            &&& self.b <= self.books.len()
        }

        // ==== Part R ==============================================================================

        // R1 · `vec![x; n]` changes the CONTEXT: a Vec of length n with every entry x. A write
        // `v[i] = y` into a local Vec adds the goal i < v.len(), then v@ is the old v@ with entry i
        // replaced. A struct literal (here `Shelf { .. }`) adds the goal inv of the new value,
        // proved from its fields alone. Inside the module the closed view's body is known, so
        // `r@` is computed from the literal's fields, and `==` between two Seqs in an ensures is
        // proved element by element.
        pub fn r1_one_book(n: usize) -> (r: Shelf)
            requires
                n > 0,
            ensures
                r@ == seq![9u8],
        {
            let mut v = vec![0u8; n];
            // ? assert(v.len() == n && v[n - 1] == 0);
            v[0] = 9;  // ◀ R1
            // ? let bad = Shelf { books: Vec::new(), a: 0, b: 1 };
            Shelf { books: v, a: 0, b: 1 }
        }

        // R2 · an IndexMut write `self.books[i] = x` into a field changes the CONTEXT: afterwards
        // self.books@ is the old one with entry i replaced, so the view changes with it. The write
        // adds two goals: i < self.books.len(), and inv of self, checked when the write's &mut
        // borrow ends, before x is stored. Both need inv's bounds, so ask first (E089). This
        // invariant says nothing about the colours, so the second goal holds whatever x is;
        // r2_rack above shows an invariant that constrains the cells, where the same write fails.
        pub fn r2_repaint_first(&mut self, c: u8)
            requires
                old(self)@.len() > 0,
            ensures
                final(self)@ == old(self)@.update(0, c),
        {
            let i = self.a;
            // ? self.books[i] = c;
            proof { use_type_invariant(&*self); }
            self.books[i] = c;  // ◀ R2
        }

        // R3 · each field assignment re-checks inv with the other fields at their old values
        // (M051), so when inv ties two fields together, their ORDER matters. To move both
        // bookends one slot left, move a first: with a == b, moving b first gives b < a for one
        // line. (A private fn may name the fields in its contract.)
        fn r3_slide_left(&mut self)
            requires
                old(self).a > 0,
            ensures
                final(self).a == old(self).a - 1,
                final(self).b == old(self).b - 1,
                final(self).books@ == old(self).books@,
        {
            proof { use_type_invariant(&*self); }
            let na = self.a - 1;
            let nb = self.b - 1;
            // ? self.b = nb;
            self.a = na;
            self.b = nb;  // ◀ R3
        }

        // R7 · assigning a whole Vec field `self.books = w;` is one more field assignment: inv is
        // re-checked right after it, with the old a and b. Put up the longer plank first, then
        // move a bookend onto the new slots. Here: a fresh, empty plank of 2n + 1 slots, with both
        // bookends at its right end.
        fn r7_new_plank(&mut self)
            requires
                old(self).books.len() < 1000,
            ensures
                final(self).books.len() == 2 * old(self).books.len() + 1,
                final(self)@ == Seq::<u8>::empty(),
        {
            proof { use_type_invariant(&*self); }
            let n = 2 * self.books.len() + 1;
            // ? self.b = n;
            self.books = vec![0u8; n];
            self.b = n;
            self.a = n;  // ◀ R7
        }

        // R8 · after a call that takes `&mut self`, the CONTEXT holds only that call's ensures about
        // the new value: what use_type_invariant gave before the call was about the old value.
        // r8_clear promises only that the plank keeps its length, nothing about the bookends, so
        // ask for inv again before computing with them.
        fn r8_clear(&mut self)
            ensures
                final(self).books.len() == old(self).books.len(),
        {
            proof { use_type_invariant(&*self); }
            self.a = self.b;
        }

        fn r8_clear_then_count(&mut self) -> (r: usize)
            ensures
                r <= old(self).books.len(),
        {
            proof { use_type_invariant(&*self); }
            self.r8_clear();
            // ? assert(self.a <= self.b);
            proof { use_type_invariant(&*self); }  // ◀ R8
            self.b - self.a
        }

        // ==== Part W ==============================================================================

        // W1 · R2 + R3 + R1's Seq equality: take the last book of the row (at b - 1), stand it just
        // left of bookend a, then slide both bookends one slot left. The row turns by one:
        // its last book comes first.
        fn w1_rotate(&mut self)
            requires
                old(self).a > 0,
                old(self)@.len() > 0,
            ensures
                final(self)@ == seq![old(self)@.last()] + old(self)@.drop_last(),
        {
            proof { use_type_invariant(&*self); }
            let c = self.books[self.b - 1];
            let i = self.a - 1;
            self.books[i] = c;  // ◀ W1
            self.a = self.a - 1;
            self.b = self.b - 1;  // ◀ W1
        }
    }
}

// R4 · a loop that fills a fresh Vec keeps three kinds of invariant: the `requires` it needs,
// restated (loop isolation: inside the loop the function's requires are not known); the length
// of the Vec it writes (a Vec the loop changes is described only by the invariant, even its
// length); and "every cell written so far is right". Here: halve the first k cells of src into a
// fresh Vec of n zeros.
fn r4_halves(src: &Vec<u8>, k: usize, n: usize) -> (dst: Vec<u8>)
    requires
        k <= src.len(),
        k <= n,
    ensures
        dst.len() == n,
        forall|i: int| 0 <= i < k ==> dst[i] == src[i] / 2,
{
    let mut dst = vec![0u8; n];
    for i in 0..k
        invariant
            k <= src.len(),  // ◀ R4
            k <= n,
            dst.len() == n,  // ◀ R4
            forall|j: int| 0 <= j < i ==> dst[j] == src[j] / 2,  // ◀ R4
    {
        dst[i] = src[i] / 2;
    }
    dst
}

// R5 · a FRAME invariant: a loop that writes into a `&mut` Vec parameter must say which cells it
// leaves alone, `forall|k| 0 <= k < lo ==> v[k] == old(v)[k]`, where old(v) is v at the start of
// the function. A `subrange` equality in the ensures then follows from the pointwise facts by
// itself (Seq `==` in an ensures is proved element by element). Here: zero every cell from lo on.
fn r5_zero_from(v: &mut Vec<u8>, lo: usize)
    requires
        lo <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)@.subrange(0, lo as int) == old(v)@.subrange(0, lo as int),
        forall|k: int| lo <= k < final(v).len() ==> final(v)[k] == 0,
{
    for j in lo..v.len()
        invariant
            v.len() == old(v).len(),
            forall|k: int| 0 <= k < lo ==> v[k] == old(v)[k],  // ◀ R5
            forall|k: int| lo <= k < j ==> v[k] == 0,
    {
        v[j] = 0;
        // ? assert(v@.subrange(0, lo as int) == old(v)@.subrange(0, lo as int));
    }
}

// R6 · a write at an OFFSET, `w[j + d] = x`, adds an overflow goal for the usize sum j + d as
// well as the index goal j + d < w.len(). Both follow from `w.len() == src.len() + d` in the
// invariant, since w.len() is itself a usize. Here: halve src into w, d places further right.
fn r6_halves_shifted(w: &mut Vec<u8>, src: &Vec<u8>, d: usize)
    requires
        old(w).len() == src.len() + d,
    ensures
        final(w).len() == old(w).len(),
        forall|k: int| 0 <= k < src.len() ==> final(w)[k + d] == src[k] / 2,
{
    for j in 0..src.len()
        invariant
            w.len() == src.len() + d,  // ◀ R6
            forall|k: int| 0 <= k < j ==> w[k + d] == src[k] / 2,
    {
        // ? assert(j + d < w.len());
        w[j + d] = src[j] / 2;
    }
}

// W2 · R4 + R5 + R6: a fresh Vec of n zeros, the first k cells of src halved into it (R4), then
// the same k cells halved again d places further right (R6), the first part kept by a frame
// (R5).
fn w2_two_copies(src: &Vec<u8>, k: usize, d: usize) -> (out: Vec<u8>)
    requires
        k <= d,
        k <= src.len(),
        d + k <= 1000,
    ensures
        out.len() == d + k,
        forall|i: int| 0 <= i < k ==> out[i] == src[i] / 2,
        forall|i: int| 0 <= i < k ==> out[i + d] == src[i] / 2,
{
    let mut out = r4_halves(src, k, d + k);
    for j in 0..k
        invariant
            k <= d,
            k <= src.len(),
            out.len() == d + k,
            forall|i: int| 0 <= i < k ==> out[i] == src[i] / 2,  // ◀ W2
            forall|i: int| 0 <= i < j ==> out[i + d] == src[i] / 2,
    {
        out[j + d] = src[j] / 2;
    }
    out
}

} // verus!
