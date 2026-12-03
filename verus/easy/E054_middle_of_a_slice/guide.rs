/* Guide for E054 (Middle of a slice).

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
  - From a terminal: `tools/check-file verus/easy/E054_middle_of_a_slice/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E054` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used on a Vec, on an object that is not the exercise's (no interior).
Assumed: Verus basics (fn, requires/ensures, u64/usize, Vec and v@, Seq::subrange).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the experiments below work on slices s: &[u64] and Vecs v: &Vec<u64> directly.

// ==== Part R ==================================================================================

// R1 · the sub-slice `&s[a..b]` changes the CONTEXT and the GOAL LIST. It borrows the elements of
// s at indices a <= i < b, without copying them, and afterwards its view is known:
// (&s[a..b])@ == s@.subrange(a, b). In exchange it adds the goal a <= b <= s.len() (a
// precondition of the indexing): a range past the end, or backwards, is rejected.
// Here p starts as all of s, and the step narrows it to the first two elements.
fn r1_subslice(s: &[u64]) -> (p: &[u64])
    requires
        s.len() >= 3,
    ensures
        p@ == s@.subrange(0, 2),
{
    // ? let bad = &s[2..5];
    // ? let bad = &s[2..1];
    let mut p: &[u64] = s;
    p = &s[0..2];  // ◀ R1
    // ? assert(p.len() == 2);
    // ? assert(p[1] == s[1]);
    p
}

// ==== Part W ==================================================================================

// W1 · R1 on a Vec: `v.as_slice()` borrows the whole Vec as a slice with the same view (v@), and
// a slice can be sliced again (R1). Here: the first half of v. In spec code `v.len() / 2` is a
// usize, while subrange takes int: write `(v.len() / 2) as int`. In exec code `v.len() - 1`
// would need v to be non-empty (an underflow goal), which is what a `requires` such as
// `s.len() >= 2` supplies.
fn w1_first_half(v: &Vec<u64>) -> (p: &[u64])
    ensures
        p@ == v@.subrange(0, (v.len() / 2) as int),
{
    let mut p: &[u64] = v.as_slice();
    // ? assert(p@ == v@);
    // ? let bad = v.len() - 1;
    p = &p[0..p.len() / 2];  // ◀ W1
    p
}

} // verus!
