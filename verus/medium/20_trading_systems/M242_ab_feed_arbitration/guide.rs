/* Guide for M242 (A/B feed arbitration with immediate gap declaration).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M242_ab_feed_arbitration/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M242` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no feeds, no sequence numbers,
no partition into emitted and lost).
Assumed: Verus basics (fn, requires/ensures, if/else, u64, Vec and v@, struct, enum, spec fn,
proof fn, proof blocks), and `&mut` parameters with old/final.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A closed interval [lo, hi] of integers; wf says it is not empty.
struct Span {
    lo: u64,
    hi: u64,
}

impl Span {
    spec fn wf(&self) -> bool {
        self.lo <= self.hi
    }
}

// A page-visit counter with a ghost set of the pages seen (spec-only state in an exec struct).
struct Visits {
    count: u64,
    seen: Ghost<Set<int>>,
}

// A ghost set of marked slots.
struct Marks {
    done: Ghost<Set<int>>,
}

// ==== Part R ==================================================================================

// R1 · a `&mut self` method with a wf predicate changes the CONTEXT and the GOAL LIST.
// `requires old(self).wf()` puts wf's body (a non-recursive spec fn unfolds by itself) into the
// context at the start; `ensures final(self).wf()` is a goal at every return. In the body,
// `self` is the current value, and a field the body does not assign keeps its old value.
impl Span {
    fn widen(&mut self, d: u64)
        requires
            old(self).wf(),  // ◀ R1
            old(self).hi <= 1000,
            d <= 1000,
        ensures
            final(self).wf(),
            final(self).hi == old(self).hi + d,
    {
        // ? assert(self.lo <= self.hi);
        self.hi = self.hi + d;
        // ? assert(self.lo == old(self).lo);
    }
}

// R2 · a `Ghost<Set<int>>` field is changed by assigning it a new Ghost value:
// `self.f = Ghost(self.f@.insert(x as int));` changes the CONTEXT: afterwards self.f@ is the old
// set with x added. `self.f@` reads the set (spec code only). A ghost field that is not
// assigned keeps its old value, like any field.
impl Visits {
    fn visit(&mut self, page: u64)
        requires
            old(self).count < 1000,
        ensures
            final(self).count == old(self).count + 1,
            final(self).seen@ == old(self).seen@.insert(page as int),
    {
        self.count = self.count + 1;
        self.seen = Ghost(self.seen@.insert(page as int));  // ◀ R2
        // ? assert(self.seen@.contains(page as int));
    }
}

// R3 · `vstd::set_lib::set_int_range(lo, hi)` is the set of ints k with lo <= k < hi, and
// `a.union(b)` is the set of elements of a or b. Membership in both is known by default
// (CONTEXT): a.union(set_int_range(lo, hi)).contains(k) <==> a.contains(k) || lo <= k < hi.
impl Marks {
    fn mark_range(&mut self, a: u64, b: u64)
        ensures
            forall|k: int| a <= k < b ==> final(self).done@.contains(k),
            forall|k: int| old(self).done@.contains(k) ==> final(self).done@.contains(k),
            !old(self).done@.contains(b as int) ==> !final(self).done@.contains(b as int),
    {
        self.done = Ghost(self.done@.union(vstd::set_lib::set_int_range(a as int, b as int)));  // ◀ R3
        // ? assert(vstd::set_lib::set_int_range(a as int, b as int).contains(b as int));
    }
}

// R4 · `s.contains(x)` means `exists|i: int| 0 <= i < s.len() && s[i] == x`. Proving it (a
// GOAL) needs a witness: the verifier tries only indices that appear in terms it already has,
// so name one, `assert(s[i] == x);`. The other direction is free: `!s.contains(x)` follows from
// a known `forall` over the entries, with nothing to write.
proof fn r4_witness(s: Seq<u64>, x: u64)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] < x,
    ensures
        s.push(x).contains(x),
        !s.contains(x),
{
    // ? assert(!s.contains(x));
    assert(s.push(x)[s.len() as int] == x);  // ◀ R4
}

// R5 · `let i = choose|i: int| P(i);` changes the CONTEXT: when `exists|i| P(i)` is known (here
// from s.contains(x)), P(i) is known for the chosen i. That i is the witness for a related
// `contains` goal (R4).
proof fn r5_choose(s: Seq<u64>, t: Seq<u64>, x: u64)
    requires
        s.contains(x),
    ensures
        (s + t).contains(x),
{
    let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
    // ? assert(0 <= i < s.len() && s[i] == x);
    // ? assert((s + t).contains(x));
    assert((s + t)[i] == x);  // ◀ R5
}

// R6 · `assert forall|x: T| P(x) implies Q(x) by { … }` changes the CONTEXT: it proves Q(x) for an
// arbitrary x, knowing P(x) inside the block, and afterwards `forall|x| P(x) ==> Q(x)` is known.
// The block holds what one x needs (here a lemma call).
proof fn r6_forall(s: Seq<u64>, t: Seq<u64>)
    ensures
        forall|x: u64| s.contains(x) ==> (s + t).contains(x),
{
    assert forall|x: u64| s.contains(x) implies (s + t).contains(x) by {
        // ? assert(s.contains(x));
        r5_choose(s, t, x);  // ◀ R6
    }
}

// ==== Part W ==================================================================================

// W1 · R5 + R6: after `v.insert(0, y)` (a prepend), every value the old vector contains, the new
// one contains. For each x, choose its old index i (R5); the prepend shifts every old entry up by
// one, so the new vector holds x at i + 1. That one fact is the body of an assert forall (R6).
fn w1_prepend_keeps(v: &mut Vec<u64>, y: u64)
    ensures
        final(v)@ == old(v)@.insert(0, y),
        forall|x: u64| old(v)@.contains(x) ==> final(v)@.contains(x),
{
    v.insert(0, y);
    proof {
        // ? assert(v@.contains(y));
        assert forall|x: u64| old(v)@.contains(x) implies v@.contains(x) by {
            let i = choose|i: int| 0 <= i < old(v).len() && old(v)@[i] == x;
            // ? assert(v@[i] == x);
            assert(v@[i + 1] == x);  // ◀ W1
        }
    }
}

} // verus!
