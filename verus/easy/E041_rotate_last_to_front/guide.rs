/* Guide for E041 (Rotate last to front).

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
  - From a terminal: `tools/check-file verus/easy/E041_rotate_last_to_front/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E041` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rotation to the front).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, u8/u64, Vec and v@,
Seq operations such as drop_last, last, seq![..] and +).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the entries work on plain `Vec<u8>` values and `u8` numbers.

// ==== Part R ==================================================================================

// R1 · `w.pop()` changes the CONTEXT: it returns an `Option<u8>`. If w was non-empty, the result
// is `Some(old last element)` and afterwards w@ is the old w@ with its last element dropped
// (`.drop_last()`); if w was empty, the result is `None` and w is unchanged. In specs,
// `r is Some` means r is the `Some` variant (and `r is None` that it is the `None` variant).
fn r1_pop(w: &mut Vec<u8>) -> (r: Option<u8>)
    requires
        w.len() >= 1,
    ensures
        r == Some(old(w)@.last()),
        final(w)@ == old(w)@.drop_last(),
{
    let mut r: Option<u8> = None;
    r = w.pop();  // ◀ R1
    // ? assert(r is Some);
    // ? assert(w.len() == old(w).len() - 1);
    // ? assert(w@ == old(w)@);
    r
}

// R2 · `o.unwrap()` changes the GOAL: it adds the goal `o is Some` (its precondition, proved at
// the call; `o is Some` means o is the `Some` variant), and its result is the value inside. Here
// `x.checked_add(y)` is `Some(x + y)` when the sum fits in a u8 and `None` when it does not; the
// `requires` is what makes the unwrap safe.
fn r2_unwrap(x: u8, y: u8) -> (z: u8)
    requires
        x + y <= 255,  // ◀ R2
    ensures
        z == x + y,
{
    // ? let bad = x.checked_add(255).unwrap();
    x.checked_add(y).unwrap()
}

// R3 · `w.insert(i, x)` changes the CONTEXT: afterwards w@ is the old w@ with x placed at index i
// (`.insert(i, x)`): entries before i stay, entries from i on move one place right, and the
// length grows by one. It also changes the GOAL: it adds the goal `i <= w.len()` (its
// precondition, proved at the call; inserting at the very end is allowed).
fn r3_insert(w: &mut Vec<u8>)
    requires
        w.len() == 2,
    ensures
        final(w)@ == seq![old(w)[0], 5u8, old(w)[1]],
{
    // ? w.insert(3, 5);
    w.insert(1, 5);  // ◀ R3
    // ? assert(w@ == old(w)@.insert(1, 5u8));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: swap the top two elements of a stack. Pop the top with unwrap (the
// `requires` makes it Some), then insert it just below the new top, at index len - 1. The same
// `requires` also keeps `n - 1` from underflowing.
fn w1_swap_top(w: &mut Vec<u8>)
    requires
        w.len() >= 2,  // ◀ W1
    ensures
        final(w)@ == old(w)@.drop_last().drop_last() + seq![old(w)@.last(), old(w)@.drop_last().last()],
{
    let x = w.pop().unwrap();
    let n = w.len();
    w.insert(n - 1, x);  // ◀ W1
}

} // verus!
