/* Guide for M074 (A page-range iterator for for-loops).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M074_page_range_iterator/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M074` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Pages, no page addresses).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/u64, Vec and v@, spec fn,
Seq), E093 (for x in it: v.iter() with it.index@), M061 (a trait's method contracts inherited by
its impls) and M073 (vstd's contract for next, remaining(), decrease(), from the caller's side).
*/
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Two iterators of our own, each a std Iterator (impl Iterator, in Part R and Part W) with its
// Verus spec given by `impl IteratorSpecImpl`. The five spec fns are what vstd's contract for
// next() and the for loop talk about:
//   obeys_prophetic_iter_laws()  true: this iterator promises to meet next()'s contract
//   remaining()                  the sequence of items next() will still return
//   will_return_none()           true: after them, next() returns None
//   decrease()                   Some(measure): a for loop over it needs no `decreases`
//   peek(i)                      the item i steps ahead, used by the for loop (R3)
// They are `closed` here: inside one file (one module) closed bodies are visible, which is all
// this guide needs. The exercise's frozen impl has the same items, written `open`.

// Ticks { left } counts down: it yields left - 1, left - 2, ..., 0, then None.
pub struct Ticks {
    pub left: u32,
}

impl IteratorSpecImpl for Ticks {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    closed spec fn remaining(&self) -> Seq<u32> {
        Seq::new(self.left as nat, |i: int| (self.left - 1 - i) as u32)
    }

    closed spec fn will_return_none(&self) -> bool {
        true
    }

    closed spec fn decrease(&self) -> Option<nat> {
        Some(self.left as nat)
    }

    closed spec fn peek(&self, index: int) -> Option<u32> {
        if 0 <= index < self.left { Some((self.left - 1 - index) as u32) } else { None }
    }
}

// Span { lo, hi } yields lo, lo + 1, ..., hi - 1: hi - lo items if lo <= hi, none otherwise.
pub struct Span {
    pub lo: u32,
    pub hi: u32,
}

impl IteratorSpecImpl for Span {
    closed spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    closed spec fn remaining(&self) -> Seq<u32> {
        Seq::new(if self.lo <= self.hi { (self.hi - self.lo) as nat } else { 0 }, |i: int| (self.lo + i) as u32)
    }

    closed spec fn will_return_none(&self) -> bool {
        true
    }

    closed spec fn decrease(&self) -> Option<nat> {
        Some(if self.lo <= self.hi { (self.hi - self.lo) as nat } else { 0 })
    }

    closed spec fn peek(&self, index: int) -> Option<u32> {
        if 0 <= index < self.hi - self.lo { Some((self.lo + index) as u32) } else { None }
    }
}

// ==== Part R ==================================================================================

// R1 · `impl IteratorSpecImpl` changes the CONTEXT after every call of next(): vstd's contract for
// Iterator::next, stated over the spec fns, holds for this type. If remaining() is not empty,
// the call returns Some(remaining()[0]) and the new remaining() is the old one without its head
// (drop_first); otherwise it returns None and remaining() stays as it was. The same contract is
// the GOAL LIST of the type's own next (R2): it is proved there, "at the end of the function
// body", although nothing is written above that fn.
fn r1_skip_one() -> (r: Option<u32>)
    ensures
        r == Some(0u32),
{
    let mut t = Ticks { left: 2 };
    t.next();  // ◀ R1
    let r = t.next();
    // ? let z = t.next(); assert(z is None);
    r
}

impl Iterator for Ticks {
    type Item = u32;

    // R2 · next has NO requires (vstd's contract has none), so the CONTEXT at its start holds
    // nothing about the fields: next must be total. A guard on the fields must make every exec
    // operation safe and match remaining()'s length: here left == 0 is exactly "remaining() is
    // empty", and it also keeps `left - 1` from underflowing. On the other side, that the
    // Seq::new for left - 1 is the old one's drop_first (R1's goal) is seen by itself, no `=~=`.
    fn next(&mut self) -> (t: Option<u32>) {
        // ? assert(self.left > 0);
        if self.left == 0 { return None; }  // ◀ R2
        self.left = self.left - 1;
        Some(self.left)
    }
}

// R3 · `for x in it: (e)` over our own iterator changes the GOAL LIST like a for over a range:
// the invariant at the start, kept by one pass, and the code after the loop. `it.index@` is the
// number of passes so far (ghost). The CONTEXT gains, by themselves: in the body,
// it.index@ < remaining().len() of e and x == the item peek(it.index@) gives; after the loop,
// it.index@ == remaining().len() of e. No `decreases`: decrease() is Some. The struct literal
// needs parentheses (`for t in it: Ticks { left: n }` does not parse).
fn r3_count(n: u32) -> (c: u32)
    ensures
        c == n,
{
    let mut c: u32 = 0;
    for t in it: (Ticks { left: n })
        invariant
            c == it.index@,  // ◀ R3
    {
        // ? assert(t == n - 1 - it.index@);
        // ? assert(it.index@ < n);
        c = c + 1;
    }
    c
}

// ==== Part W ==================================================================================

impl Iterator for Span {
    type Item = u32;

    // W1 · R1 + R2 with a remaining() length that has two branches (lo <= hi or not). The first
    // guard rules out lo > hi, so `hi - lo` cannot underflow; the second is "no item left"; past
    // both, lo < hi, so `lo + 1` cannot overflow. Then step: keep lo, advance it, return it.
    fn next(&mut self) -> (x: Option<u32>) {
        if self.lo > self.hi { return None; }  // ◀ W1
        if self.hi - self.lo == 0 { return None; }
        let x = self.lo;
        self.lo = self.lo + 1;
        Some(x)
    }
}

// W2 · R3 + "every entry pushed so far is right" (as in a Vec-building for loop): collect a
// Span into a Vec. Both invariants use the ghost position it.index@: the length says where the
// next push lands (and after the loop gives w.len() == b - a), the forall gives the entries.
fn w2_collect(a: u32, b: u32) -> (w: Vec<u32>)
    requires
        a <= b,
    ensures
        w.len() == b - a,
        forall|k: int| 0 <= k < w.len() ==> w[k] == a + k,
{
    let mut w: Vec<u32> = Vec::new();
    for x in it: (Span { lo: a, hi: b })
        invariant
            w.len() == it.index@,  // ◀ W2
            forall|k: int| 0 <= k < it.index@ ==> w[k] == a + k,  // ◀ W2
    {
        w.push(x);
    }
    w
}

} // verus!
