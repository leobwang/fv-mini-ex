/* Guide for E059 (Pigeonhole bound).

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
  - From a terminal: `tools/check-file verus/easy/E059_pigeonhole_bound/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E059` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lower bound, not an upper one).
Assumed: Verus basics (proof fn, requires/ensures, assert, calling a lemma), and vstd's Set<A>
with s.contains(x), s.len() and s.subset_of(t).
*/
use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Only sets given as parameters: a, b: Set<int>, and the range sets set_int_range(lo, hi).

// ==== Part R ==================================================================================

// R1 · `lemma_len_subset(a, b);` changes the CONTEXT: it asks for a.subset_of(b) (every element of
// a is in b) and in return makes a.len() <= b.len() known. The verifier never compares the sizes
// of two sets by itself, even when one is inside the other. The smaller set is the FIRST argument.
proof fn r1_len_subset(a: Set<int>, b: Set<int>)
    requires
        a.subset_of(b),
        b.len() == 5,
    ensures
        a.len() <= 5,
{
    // ? assert(a.len() <= b.len());
    // ? lemma_len_subset(b, a);
    lemma_len_subset(a, b);  // ◀ R1
}

// R2 · `set_int_range(lo, hi)` is the set {lo, lo + 1, …, hi - 1} of the integers from lo up to
// hi - 1 (it is Set::<int>::range(lo, hi)). Its facts are in the CONTEXT already: j is in it
// exactly when lo <= j < hi, and its size is hi - lo, but the size only when lo <= hi (for
// hi < lo the set is empty, not of negative size). vstd's lemma_int_range(lo, hi) states the same
// two facts; at this pin they are known without calling it.
proof fn r2_range(lo: int, hi: int)
    requires
        lo <= hi,  // ◀ R2
    ensures
        set_int_range(lo, hi).len() == hi - lo,
{
    // ? assert(!set_int_range(lo, hi).contains(hi));
    // ? assert(set_int_range(lo, hi + 1).contains(hi));
    // ? assert(set_int_range(3, 8).len() == 5);
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 with the range set as the SMALLER set: if a contains 0, 1 and 2, then it has at
// least 3 elements. The call's requirement, set_int_range(0, 3).subset_of(a), is proved by the
// verifier from the requires below without help.
proof fn w1_lower_bound(a: Set<int>)
    requires
        forall|x: int| 0 <= x < 3 ==> a.contains(x),
    ensures
        a.len() >= 3,
{
    // ? assert(set_int_range(0, 3).subset_of(a));
    lemma_len_subset(set_int_range(0, 3), a);  // ◀ W1
}

} // verus!
