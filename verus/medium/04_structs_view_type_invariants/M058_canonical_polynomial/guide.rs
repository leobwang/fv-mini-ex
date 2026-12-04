/* Guide for M058 (Canonical polynomial).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M058_canonical_polynomial/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M058` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no polynomial, no coefficients).
Assumed: Verus basics (fn, requires/ensures, while loops with invariant and decreases, Vec and its
view v@, spec fn, proof { } blocks), Rust modules, and the type-invariant lessons of E089/E090
(#[verifier::type_invariant], use_type_invariant(self), struct literals checked against inv).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Part 1, free functions: a line of text is a Vec<u8> of character codes, and 32 is a space.
// Part 2, `mod shelf`: a Shelf is a row of slots, books[k] the width of the book in slot k and 0
// an empty slot. Its type invariant says only that a non-empty shelf starts with a book (slot 0
// is not empty); later slots may be empty. width(k) reads slot k, and every slot past the end
// is empty (width 0).

// ==== Part R ====================================================================================

// R1 · `w.pop()` on a Vec the function owns changes the CONTEXT: afterwards w@ is the old w@
// without its last entry (drop_last), and the call returns Some(old last). Here w is a local that
// took over `line`; spec code may still name `line`, the value that was moved.
fn r1_drop_last(line: Vec<u8>) -> (out: Vec<u8>)
    requires
        line.len() > 0,
    ensures
        out@ == line@.drop_last(),
{
    let mut w = line;
    // ? assert(w@ == line@);
    w.pop();  // ◀ R1
    // ? assert(w.len() == line.len() - 1);
    w
}

// R2 · a trimming loop changes the GOAL LIST: `while w.len() > 0 && w[w.len() - 1] == 32` pops
// spaces off the end. Its invariants say what is left: w is no longer than line, and w agrees
// with line on w's slots (w is a prefix of line). When the loop ends, its negated condition says w
// is empty or ends in a non-space. This ensures says nothing about the slots that were popped, so
// no invariant has to either.
fn r2_strip_spaces(line: Vec<u8>) -> (out: Vec<u8>)
    ensures
        out.len() <= line.len(),
        forall|k: int| 0 <= k < out.len() ==> out[k] == line[k],
        out.len() > 0 ==> out@.last() != 32,
{
    let mut w = line;
    while w.len() > 0 && w[w.len() - 1] == 32
        invariant
            w.len() <= line.len(),  // ◀ R2
            forall|k: int| 0 <= k < w.len() ==> w[k] == line[k],  // ◀ R2
        decreases w.len(),
    {
        w.pop();
    }
    // ? assert(w.len() == 0 || w[w.len() - 1] != 32);
    // ? assert(forall|k: int| w.len() <= k < line.len() ==> line[k] == 32);
    w
}

mod shelf {
    use vstd::prelude::*;

    pub struct Shelf {
        books: Vec<u8>,
    }

    impl View for Shelf {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Seq<u8> {
            self.books@
        }
    }

    impl Shelf {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.books.len() > 0 ==> self.books@[0] != 0
        }

        pub closed spec fn width(self, k: nat) -> int {
            if k < self@.len() { self@[k as int] as int } else { 0 }
        }

        // R3 · a struct literal `Shelf { books: b }` adds a GOAL: inv of the new value, here on the
        // Vec b as it is at that line. Build the Vec first, then the struct once, where inv is
        // known: the guard keeps a w of 0 away from the literal. Inside the module the closed width
        // has a known body, so the ensures below are facts about b. R3 has probes only: its error
        // has no step to toggle, so the first probe builds the struct before the guard.
        pub fn r3_single(w: u8) -> (s: Shelf)
            ensures
                s.width(0) == w,
                s.width(1) == 0,
        {
            let mut b: Vec<u8> = Vec::new();
            b.push(w);
            // ? return Shelf { books: b };
            if w == 0 {
                return Shelf { books: Vec::new() };
            }
            // ? let z = Shelf { books: vec![0u8, w] };
            // ? assert(b.len() > 0 ==> b@[0] != 0);
            Shelf { books: b }
        }

        // R4 · `use_type_invariant(o)` on a second value changes the CONTEXT like
        // use_type_invariant(self) does: o is a shared reference `&Shelf`, so pass it as it is.
        // Each value's invariant is added only for the value you name.
        pub fn r4_first_two(&self, o: &Shelf) -> (r: u16)
            requires
                self@.len() > 0,
                o@.len() > 0,
            ensures
                r >= 2,
        {
            proof { use_type_invariant(self); }  // ◀ R4
            // ? assert(o.books[0] != 0);
            proof { use_type_invariant(o); }  // ◀ R4
            self.books[0] as u16 + o.books[0] as u16
        }

        // R5 · a witness: `assert(P(w));` at one chosen w changes the CONTEXT so that a GOAL
        // `!forall|k| ...` (the same as `exists|k| !...`) is proved. The verifier never searches for
        // a k by itself; it needs the term width(w) to appear. Here the invariant hands over the
        // witness: a non-empty shelf has a book in slot 0.
        pub fn r5_is_bare(&self) -> (r: bool)
            ensures
                r == (forall|k: nat| self.width(k) == 0),
        {
            proof { use_type_invariant(self); }
            if self.books.len() == 0 {
                return true;
            }
            // ? assert(exists|k: nat| self.width(k) != 0);
            proof { assert(self.width(0) != 0); }  // ◀ R5
            false
        }

        // ==== Part W ==============================================================================

        // W1 · a loop + R5: is every book at most cap wide? The invariant covers the slots scanned so
        // far; an early `return false` names its witness slot i; after the loop the slots past the
        // end have width 0 <= cap without help.
        pub fn w1_all_thin(&self, cap: u8) -> (r: bool)
            ensures
                r == (forall|k: nat| self.width(k) <= cap),
        {
            let mut i = 0;
            while i < self.books.len()
                invariant
                    i <= self.books.len(),
                    forall|k: int| 0 <= k < i ==> self.books[k] <= cap,  // ◀ W1
                decreases self.books.len() - i,
            {
                if self.books[i] > cap {
                    proof { assert(self.width(i as nat) > cap); }  // ◀ W1
                    return false;
                }
                i += 1;
            }
            true
        }
    }
}

} // verus!
