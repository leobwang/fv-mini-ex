/* Guide for M050 (Running statistics).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M050_running_statistics/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M050` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no maximum).
Assumed: Verus basics (fn, requires/ensures, structs and impl blocks, &mut parameters with
old(..) and final(..), u64, Seq, spec fn, proof fn), E040 (Ghost<T>).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(s) = how many elements of s are even. Like most recursive spec fns on sequences it peels
// off the LAST element: evens(s) is defined from evens(s.drop_last()).
spec fn evens(s: Seq<u64>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { evens(s.drop_last()) + if s.last() % 2 == 0 { 1nat } else { 0nat } }
}

// Inbox: a count of unread messages and, as a ghost field, every message id received so far.
struct Inbox {
    unread: u64,
    history: Ghost<Seq<u64>>,
}

// Budget: money spent and money left, which always add up to the fixed cap.
struct Budget {
    spent: u64,
    left: u64,
    cap: u64,
}

impl Budget {
    spec fn wf(&self) -> bool {
        &&& self.spent + self.left == self.cap
    }
}

// Floor: a low-water mark lo below every reading logged so far (in the ghost field log).
struct Floor {
    lo: u64,
    log: Ghost<Seq<u64>>,
}

impl Floor {
    spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.log@.len() ==> self.lo <= self.log@[i]
    }
}

// EvenTally: how many even ids were seen, next to the ghost log of all ids.
struct EvenTally {
    n_even: u64,
    ids: Ghost<Seq<u64>>,
}

impl EvenTally {
    spec fn wf(&self) -> bool {
        &&& self.n_even == evens(self.ids@)
    }
}

// Lowest: the lowest bid so far; bids is never empty, and low is one of the bids.
struct Lowest {
    low: u64,
    bids: Ghost<Seq<u64>>,
}

impl Lowest {
    spec fn wf(&self) -> bool {
        &&& self.bids@.len() > 0
        &&& forall|i: int| 0 <= i < self.bids@.len() ==> self.low <= self.bids@[i]
        &&& exists|i: int| 0 <= i < self.bids@.len() && self.bids@[i] == self.low
    }
}

// ==== Part R ==================================================================================

// R1 · a `Ghost<T>` field changes the CONTEXT: it is spec-only state carried in the struct and
// erased when the code runs. `self.history@` is the value inside, usable in spec code (ensures,
// assert). Exec code cannot compute with it, but it can replace it: `self.history =
// Ghost(<spec expression>);` sets the new ghost value, here the old history with m appended.
impl Inbox {
    fn r1_receive(&mut self, m: u64)
        ensures
            final(self).history@ == old(self).history@.push(m),
            final(self).unread == old(self).unread,
    {
        self.history = Ghost(self.history@.push(m));  // ◀ R1
        // ? assert(self.history@.last() == m);
    }
}

// R2 · a struct invariant `wf` with `&mut self` changes the GOAL LIST: `requires old(self).wf()`
// puts every conjunct in the context at entry, and `ensures final(self).wf()` makes every conjunct
// a goal at the return, for the new field values. In between wf may be broken: only the value at
// the return counts. The entry facts also bound exec arithmetic on the fields (no overflow here,
// since spent + k <= spent + left == cap).
impl Budget {
    fn r2_spend(&mut self, k: u64)
        requires
            old(self).wf(),
            k <= old(self).left,
        ensures
            final(self).wf(),
            final(self).spent == old(self).spent + k,
    {
        // ? assert(self.spent + k <= u64::MAX);
        self.spent = self.spent + k;
        // ? assert(self.wf());
        self.left = self.left - k;  // ◀ R2
    }
}

// R3 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. To unfold evens(s.push(x)) one
// element, the verifier needs "the pushed sequence without its last element is s". It does not
// see that by itself: `=~=` makes it compare the two sequences element by element
// (extensionality), and afterwards the unfolding works.
proof fn r3_unfold_push(s: Seq<u64>, x: u64)
    ensures
        evens(s.push(x)) == evens(s) + if x % 2 == 0 { 1nat } else { 0nat },
{
    // ? assert(s.push(x).last() == x);
    assert(s.push(x).drop_last() =~= s);  // ◀ R3
}

// R4 · a `forall` conjunct over a ghost Seq changes the GOAL LIST of every method that pushes: the
// bound must hold for the old elements (from the entry wf) AND for the new one. The verifier
// handles `log@.push(x)[i]` for old i by itself; the new element is the code's job: lower lo when
// x is below it.
impl Floor {
    fn r4_note(&mut self, x: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log@ == old(self).log@.push(x),
    {
        if x < self.lo { self.lo = x; }  // ◀ R4
        // ? assert(self.lo <= x);
        self.log = Ghost(self.log@.push(x));
    }
}

// R5 · an `exists` in a goal changes the GOAL: the verifier must find a witness i, and it tries only
// the terms it has seen that match the body. Asserting a fact about the witness term,
// `s.push(x)[s.len() as int]`, puts that term in the context, so the exists is found.
proof fn r5_witness(s: Seq<u64>, x: u64)
    ensures
        exists|i: int| 0 <= i < s.push(x).len() && s.push(x)[i] == x,
{
    // ? assert(s.push(x).len() == s.len() + 1);
    assert(s.push(x)[s.len() as int] == x);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: count the even ids next to a ghost log. Unfold evens on the pushed log (R3),
// update the exec field, then the ghost field (R1), so that wf holds at the return (R2).
impl EvenTally {
    fn w1_record(&mut self, x: u64)
        requires
            old(self).wf(),
            old(self).n_even < u64::MAX,
        ensures
            final(self).wf(),
            final(self).ids@ == old(self).ids@.push(x),
    {
        assert(self.ids@.push(x).drop_last() =~= self.ids@);  // ◀ W1
        if x % 2 == 0 { self.n_even = self.n_even + 1; }  // ◀ W1
        self.ids = Ghost(self.ids@.push(x));  // ◀ W1
    }
}

// W2 · R3 + R4 + R5: keep the lowest bid. The attained conjunct needs a witness at the return.
// When low is kept, the old witness index still works, but only once the verifier compares the
// old and new bids index by index: R3's `=~=` does that. Lower low when the new bid is below it
// (R4). When low is the new bid, the witness is the new last index (R5).
impl Lowest {
    fn w2_bid(&mut self, x: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bids@ == old(self).bids@.push(x),
    {
        assert(self.bids@.push(x).drop_last() =~= self.bids@);  // ◀ W2
        if x < self.low { self.low = x; }  // ◀ W2
        self.bids = Ghost(self.bids@.push(x));
        assert(self.bids@[self.bids@.len() - 1] == x);  // ◀ W2
    }
}

} // verus!
