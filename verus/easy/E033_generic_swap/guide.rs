/* Guide for E033 (Generic swap).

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
  - From a terminal: `tools/check-file verus/easy/E033_generic_swap/guide.rs` verifies the file as
    it stands; `tools/guide_sync.py -v verus E033` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no two positions i and j).
Assumed: Verus basics (fn, requires/ensures, Vec and its view v@), and E024/E025 (&mut parameters,
old(v) and final(v)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns. The entries work on a queue `q: Vec<T>` whose front is q[0], for any element
// type T that can be copied (`T: Copy`): ticket numbers, (x, y) points, anything.

// ==== Part R ==================================================================================

// R1 · a generic `fn f<T: Copy>(q: &Vec<T>)` is verified once, for every T at the same time: the
// verifier knows nothing about a T value except what the spec says. `T: Copy` is what lets
// `let x = q[k];` copy the element out (without it Rust rejects the move out of the Vec). The read
// adds a GOAL, k < q.len() (its precondition), and changes the CONTEXT: x == q[k] afterwards.
fn r1_front<T: Copy>(q: &Vec<T>) -> (x: T)
    requires
        q.len() > 0,  // ◀ R1
    ensures
        x == q[0],
{
    // ? let bad = q[q.len()];
    let x = q[0];
    // ? assert(x == q@[0]);
    x
}

// R2 · `q.set(k, x)` changes the CONTEXT: afterwards q@ is the q@ from before the line with entry
// k replaced by x, which spec code writes `q@.update(k as int, x)`. The length and every other
// entry are unchanged. It also adds a GOAL: k < q.len(). It works the same for any T.
fn r2_replace_front<T: Copy>(q: &mut Vec<T>, x: T)
    requires
        old(q).len() > 0,
    ensures
        final(q)@ == old(q)@.update(0, x),
{
    // ? assert(q@ == old(q)@.update(0, x));
    q.set(0, x);  // ◀ R2
    // ? assert(q[0] == x);
    // ? q.set(q.len(), x);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: move the front of a three-entry queue to the back, [a, b, c] becomes [b, c, a].
// Copy the front into `first` BEFORE any write overwrites q[0]. A copy keeps its value when the
// Vec changes later: `first` is still old(q)[0] after q[0] is overwritten (the two probes).
fn w1_front_to_back<T: Copy>(q: &mut Vec<T>)
    requires
        old(q).len() == 3,
    ensures
        final(q)@ == seq![old(q)[1], old(q)[2], old(q)[0]],
{
    let first = q[0];
    let second = q[1];
    q.set(0, second);
    let third = q[2];
    q.set(1, third);
    // ? assert(first == q[0]);
    // ? assert(first == old(q)[0]);
    q.set(2, first);  // ◀ W1
}

} // verus!
