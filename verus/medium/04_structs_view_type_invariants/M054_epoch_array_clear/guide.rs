/* Guide for M054 (Epoch-stamped array with O(1) clear).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M054_epoch_array_clear/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M054` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no epochs, no stamps).
Assumed: Verus basics (fn, requires/ensures, structs and impl blocks, u32/u64/usize and overflow
checks, Vec and v@, Vec::set and push, spec fn, Seq, &mut self with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Shelf of books: pages[i] is the page count of book i, and lent[i] says whether book i is out
// on loan. Its view is what a reader finds on the shelf: the page count of each book that is in,
// and 0 for each book that is lent. No book has more than 5000 pages.
struct Shelf {
    pages: Vec<u32>,
    lent: Vec<bool>,
}

impl View for Shelf {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        Seq::new(self.pages.len() as nat, |i: int| if self.lent[i] { 0 } else { self.pages[i] })
    }
}

// A Deli counter hands out numbered tickets: tickets holds the numbers handed out so far, and
// next is the number printed on the next ticket. Every ticket handed out is below next.
struct Deli {
    tickets: Vec<u32>,
    next: u32,
}

impl Deli {
    spec fn wf(&self) -> bool {
        &&& forall|k: int| 0 <= k < self.tickets.len() ==> self.tickets[k] < self.next
    }
}

// ==== Part R ==================================================================================

// R1 · the body of a struct invariant `spec fn wf(&self) -> bool` is yours to choose, one `&&&`
// line per conjunct. It changes the CONTEXT of every method that requires it (R2). Too weak: a
// method that needs a fact fails. Too strong (`false`): building a value fails. Here: r4_shown
// reads lent[i] with i below pages.len(), which needs the lengths equal; r1_both adds two page
// counts in u32, which needs the bound on every book.
impl Shelf {
    spec fn wf(&self) -> bool {
        &&& self.lent.len() == self.pages.len()  // ◀ R1
        &&& forall|k: int| 0 <= k < self.pages.len() ==> self.pages[k] <= 5000  // ◀ R1
        // ? &&& false
    }

    fn r1_both(&self, i: usize, j: usize) -> (r: u32)
        requires
            self.wf(),
            i < self@.len(),
            j < self@.len(),
        ensures
            r == self@[i as int] + self@[j as int],
    {
        self.r4_shown(i) + self.r4_shown(j)
    }
}

// R2 · `requires old(self).wf()` and `ensures final(self).wf()` thread the invariant through a
// `&mut self` method. The requires changes the CONTEXT (wf is known at the start); the ensures adds
// a GOAL (wf of the new value at the return). A caller knows wf of the new value only through
// that ensures, so without it the next call's requires fails.
impl Shelf {
    fn r2_lend(&mut self, i: usize)
        requires
            old(self).wf(),  // ◀ R2
            i < old(self)@.len(),
        ensures
            final(self).wf(),  // ◀ R2
            final(self)@ == old(self)@.update(i as int, 0),
    {
        self.lent.set(i, true);
    }
}

fn r2_lend_two(s: &mut Shelf)
    requires
        old(s).wf(),
        old(s)@.len() == 2,
    ensures
        final(s)@ == Seq::new(2, |k: int| 0u32),
{
    s.r2_lend(0);
    s.r2_lend(1);
}

// R3 · `vec![x; n]` changes the CONTEXT: a Vec of length n whose every entry is x. A struct literal
// built from such Vecs has a view the verifier works out entry by entry, and an ensures `==`
// between two Seqs is proved entry by entry (here: every entry of Seq::new(n, ..) is 0).
impl Shelf {
    fn r3_new(n: usize) -> (r: Shelf)
        ensures
            r.wf(),
            r@ == Seq::new(n as nat, |k: int| 0u32),
    {
        let pages = vec![0u32; n];
        // ? let pages = vec![7u32; n];
        let lent = vec![false; n];
        // ? let lent: Vec<bool> = Vec::new();
        // ? assert(lent@ == Seq::new(n as nat, |k: int| false));
        Shelf { pages, lent }
    }
}

// R4 · a view `Seq::new(n, |i: int| if c(i) { a[i] } else { 0 })` changes the CONTEXT wherever
// self@ appears: self@.len() == n, and self@[i] is the if-expression, which the code must follow.
// (This file has no `mod`, so the closed body is known everywhere in it.) A requires
// `i < self@.len()` is a bound on the field that gives the view its length.
impl Shelf {
    fn r4_shown(&self, i: usize) -> (r: u32)
        requires
            self.wf(),
            i < self@.len(),  // ◀ R4
        ensures
            r == self@[i as int],
    {
        // ? assert(self@[i as int] == self.pages[i as int]);
        // ? return self.pages[i];
        if self.lent[i] { 0 } else { self.pages[i] }
    }
}

// R5 · `self.f.set(i, x)` on a field the view reads changes the CONTEXT: self.f@ is the old one
// with entry i replaced, so the view changes at the entries that read f[i] and nowhere else. The
// ensures `final(self)@ == old(self)@.update(..)` is then proved entry by entry, with no assert.
impl Shelf {
    fn r5_return(&mut self, i: usize)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, old(self).pages[i as int]),
    {
        self.lent.set(i, false);  // ◀ R5
    }
}

// R6 · a forall bound between every entry and one scalar, `forall k: tickets[k] < next`, changes
// the CONTEXT where wf is required: next, and every number above it, differs from every entry.
// So a number past the bound is fresh, without looking at the entries.
impl Deli {
    fn r6_fresh(&self) -> (r: u32)
        requires
            self.wf(),  // ◀ R6
        ensures
            forall|k: int| 0 <= k < self.tickets.len() ==> self.tickets[k] != r,
    {
        // ? assert(forall|k: int| 0 <= k < self.tickets.len() ==> self.tickets[k] != self.next + 1);
        // ? assert(forall|k: int| 0 <= k < self.tickets.len() ==> self.tickets[k] != self.next - 1);
        self.next
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R5: put a book back with a new page count p. Two fields change at entry i, each with
// its own set; the view changes at entry i only, and wf comes back because p <= 5000.
impl Shelf {
    fn w1_put_back(&mut self, i: usize, p: u32)
        requires
            old(self).wf(),
            i < old(self)@.len(),
            p <= 5000,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, p),
    {
        self.pages.set(i, p);  // ◀ W1
        self.lent.set(i, false);  // ◀ W1
    }
}

// W2 · R2 + R6: hand out the next ticket. The new entry is next, which is not below next, so wf
// comes back only once next has moved up by one. The requires rules out the overflow.
impl Deli {
    fn w2_hand_out(&mut self) -> (r: u32)
        requires
            old(self).wf(),
            old(self).next < u32::MAX,
        ensures
            final(self).wf(),
            final(self).tickets@ == old(self).tickets@.push(r),
    {
        let r = self.next;
        self.tickets.push(r);
        self.next = self.next + 1;  // ◀ W2
        r
    }
}

} // verus!
