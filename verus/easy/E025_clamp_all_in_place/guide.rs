/* Guide for E025 (Clamp all in place).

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
  - From a terminal: `tools/check-file verus/easy/E025_clamp_all_in_place/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E025` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no clamping).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries write into a plain `&mut Vec<u64>` (a constant, a half, a zero).

// ==== Part R ==================================================================================

// R1 · `v.set(i, x)` on a `&mut Vec<u64>` parameter changes the CONTEXT: afterwards v@ is the v@
// from before the line, with entry i replaced by x (`.update(i, x)`). The length and every other
// entry are unchanged. It also adds a GOAL: `i < v.len()` (its precondition). In the body `v` is
// the current value and `old(v)` the value at entry; in `ensures`, `final(v)` is the value at exit.
fn r1_set(v: &mut Vec<u64>)
    requires
        v.len() >= 3,
    ensures
        final(v)@ == old(v)@.update(2, 0),
{
    // ? assert(v@ == old(v)@);
    // ? v.set(3, 0);
    v.set(2, 0);  // ◀ R1
    // ? assert(v.len() == old(v).len());
    // ? assert(v[2] == 0);
}

// R2 · a loop that writes a `&mut Vec` keeps its length in the invariant: `v.len() == n` with
// `n = v.len()` taken before the loop. That changes the CONTEXT in the loop and after it: the loop
// forgets every fact about v that the invariant does not restate, its length included, even though
// `set` never changes it. Inside the loop it even forgets `n == old(v).len()` (loop isolation);
// after the loop, facts from before it are known again.
fn r2_length(v: &mut Vec<u64>)
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|j: int| 0 <= j < old(v).len() ==> final(v)[j] == 7,
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,  // ◀ R2
            forall|j: int| 0 <= j < i ==> v[j] == 7,
    {
        // ? assert(n == old(v).len());
        // ? assert(i < v.len());
        v.set(i, 7);
    }
    // ? assert(old(v).len() == n);
}

// R3 · a loop that READS entry i before writing it keeps "the part not yet touched is unchanged",
// `forall|j: int| i <= j < n ==> v[j] == old(v)[j]`, in its invariant. That changes the CONTEXT
// in the body: v[i] is still old(v)[i], so what the body computes from v[i] is a fact about
// old(v)[i]. Without it the loop knows nothing about the entries it has not reached.
fn r3_untouched(v: &mut Vec<u64>)
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|j: int| 0 <= j < old(v).len() ==> final(v)[j] == old(v)[j] / 2,
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            forall|j: int| 0 <= j < i ==> v[j] == old(v)[j] / 2,
            forall|j: int| i <= j < n ==> v[j] == old(v)[j],  // ◀ R3
    {
        // ? assert(v[i as int] == old(v)[i as int]);
        let x = v[i];
        v.set(i, x / 2);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 with a write on some passes only: zero the entries at even indices. The
// written part of the invariant says, with an `if`, what each finished entry is: 0 or the old
// value. On a pass that writes nothing, the untouched part (R3) is what shows entry i is right.
fn w1_zero_even_indices(v: &mut Vec<u64>)
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|j: int| 0 <= j < old(v).len() ==> final(v)[j] == if j % 2 == 0 { 0 } else { old(v)[j] },
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            forall|j: int| 0 <= j < i ==> v[j] == if j % 2 == 0 { 0 } else { old(v)[j] },  // ◀ W1
            forall|j: int| i <= j < n ==> v[j] == old(v)[j],  // ◀ W1
    {
        if i % 2 == 0 {
            v.set(i, 0);  // ◀ W1
        }
    }
}

} // verus!
