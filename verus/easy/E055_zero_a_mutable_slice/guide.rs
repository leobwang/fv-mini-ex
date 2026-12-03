/* Guide for E055 (Zero a mutable slice).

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
  - From a terminal: `tools/check-file verus/easy/E055_zero_a_mutable_slice/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E055` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no zeroed prefix).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@), and
E025 (old(v) in a loop invariant over a &mut Vec).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries write constants into plain slices `&mut [u64]` and `&mut Vec<u64>`.

// ==== Part R ==================================================================================

// R1 · `s[i] = x` on a `&mut [u64]` parameter changes the CONTEXT: afterwards s@ is the s@ from
// before the line, with entry i replaced by x (`.update(i, x)`). The length and every other entry
// are unchanged. It also adds a GOAL: `i < s.len()` (index in bounds). In the body `s` is the
// current value and `old(s)` the value at entry; in `ensures`, `final(s)` is the value at exit.
fn r1_write(s: &mut [u64])
    requires
        s.len() >= 2,
    ensures
        final(s)@ == old(s)@.update(1, 7),
{
    // ? assert(s@ == old(s)@);
    // ? s[2] = 7;
    s[1] = 7;  // ◀ R1
    // ? assert(s.len() == old(s).len());
    // ? assert(s@[1] == 7);
}

// R2 · a loop that writes a `&mut` slice keeps `s.len() == old(s).len()` in its invariant. That
// changes the CONTEXT in the loop and after it: the loop forgets every fact about s that the
// invariant does not restate, its length included, even though a slice can never change length.
// Without it the index goal of `s[i] = x` and any `ensures` about the length fail.
fn r2_length(s: &mut [u64])
    ensures
        final(s).len() == old(s).len(),
        forall|j: int| 0 <= j < old(s).len() ==> final(s)@[j] == 1,
{
    for i in 0..s.len()
        invariant
            s.len() == old(s).len(),  // ◀ R2
            forall|j: int| 0 <= j < i ==> s@[j] == 1,
    {
        // ? assert(i < s.len());
        s[i] = 1;
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on a Vec: `v[i] = x` works on `&mut Vec<u64>` the same way, and the loop again
// restates the length. Here the loop writes the entries from k on and keeps the ones below k:
// the invariant says what is written so far AND what the loop never touches.
fn w1_fill_from(v: &mut Vec<u64>, k: usize)
    requires
        k <= v.len(),
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|j: int| 0 <= j < k ==> final(v)@[j] == old(v)@[j],
        forall|j: int| k <= j < old(v)@.len() ==> final(v)@[j] == 5,
{
    for i in k..v.len()
        invariant
            v.len() == old(v).len(),  // ◀ W1
            forall|j: int| 0 <= j < k ==> v@[j] == old(v)@[j],  // ◀ W1
            forall|j: int| k <= j < i ==> v@[j] == 5,  // ◀ W1
    {
        v[i] = 5;  // ◀ W1
    }
}

// W2 · R1 through a sub-slice: `&mut v.as_mut_slice()[a..b]` lends the entries a..b-1 of a Vec as
// a `&mut [u64]` slice. A function that writes the slice writes the Vec: entry 1 of the slice
// [1..3] is entry 2 of v.
fn w2_sub_slice(v: &mut Vec<u64>)
    requires
        v.len() == 4,
    ensures
        final(v)@ == old(v)@.update(2, 7),
{
    r1_write(&mut v.as_mut_slice()[1..3]);  // ◀ W2
}

} // verus!
