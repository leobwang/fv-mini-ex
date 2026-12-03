/* Guide for E085 (Swap two slice entries).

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
  - From a terminal: `tools/check-file verus/easy/E085_swap_slice_entries/guide.rs` verifies the
    file as it stands; `tools/guide_sync.py -v verus E085` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no swap).
Assumed: Verus basics (fn, requires/ensures, u64, usize, assert) and `&mut` parameters with
old/final (E024).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A slice of sensor readings `s: &mut [u64]`: one reading is cleared; a reading is moved from
// slot a to slot b; two marks are written at slots a and b; the first three readings rotate.

// ==== Part R ==================================================================================

// R1 · `s[k] = x;` (a write into a `&mut [u64]` slice) adds a GOAL and changes the CONTEXT. The
// goal is `k < s.len()` ("precondition not met: index in bounds for this access"): it must follow
// from `requires`, where a `&mut` parameter is written bare (`s.len()` is the length on entry).
// Afterwards s@ is the previous s@ with entry k replaced by x, `s@.update(k, x)`: the same
// length, and every other entry unchanged.
fn r1_clear(s: &mut [u64], k: usize)
    requires
        k < s.len(),  // ◀ R1
    ensures
        final(s)@ == old(s)@.update(k as int, 0),
{
    s[k] = 0;  // ◀ R1
    // ? assert(s.len() == old(s).len());
    // ? assert(forall|m: int| 0 <= m < s.len() && m != k ==> s[m] == old(s)[m]);
    // ? s[k + 1] = 0;
}

// R2 · a read `let t = s[k];` adds the same GOAL as a write, `k < s.len()`, and changes the
// CONTEXT: t == s@[k]. t is a copy, so it keeps that value after s[k] is overwritten.
// `old(s)@[k]` is spec code: an `assert` may use it, exec code may not, so a value that a later
// line needs is saved in a temporary before a write destroys it. Move slot a's reading to slot b
// and clear slot a.
fn r2_move(s: &mut [u64], a: usize, b: usize)
    requires
        a < s.len(),  // ◀ R2
        b < s.len(),
    ensures
        final(s)@ == old(s)@.update(a as int, 0).update(b as int, old(s)@[a as int]),
{
    let t = s[a];
    s[a] = 0;
    // ? assert(s[a as int] == old(s)[a as int]);
    // ? assert(t == old(s)[a as int]);
    s[b] = t;
    // ? s[b] = s[a];
}

// R3 · an update chain `q.update(a, x).update(b, y)` in `ensures` changes the GOAL: the final
// slice must equal that sequence entry by entry. The updates apply left to right, so entry b is
// y, and entry a is x only when a != b: when a == b the later update wins. Writes in the chain's
// order (`s[a] = x; s[b] = y;`) match it in both cases. Here they come in the other order, which
// is right only when a != b: that is the step.
fn r3_two_marks(s: &mut [u64], a: usize, b: usize)
    requires
        a < s.len(),
        b < s.len(),
        a != b,  // ◀ R3
    ensures
        final(s)@ == old(s)@.update(a as int, 1).update(b as int, 2),
{
    s[b] = 2;
    s[a] = 1;
    // ? assert(s[b as int] == 2);
    // ? assert(old(s)@.update(a as int, 1).update(a as int, 2) =~= old(s)@.update(a as int, 2));
}

// ==== Part W ==================================================================================

// W1 · R2 then R1, in the skeleton's order: rotate the first three readings left (slot 0 gets
// slot 1's reading, slot 1 gets slot 2's, slot 2 gets slot 0's). Save slot 0's entry value (R2),
// write slots 0 and 1 from their right neighbours (R1), then write the saved value into slot 2.
fn w1_rotate_three(s: &mut [u64])
    requires
        3 <= s.len(),
    ensures
        final(s)@ == old(s)@.update(0, old(s)@[1]).update(1, old(s)@[2]).update(2, old(s)@[0]),
{
    let t = s[0];
    s[0] = s[1];
    s[1] = s[2];
    // ? assert(s[0] == old(s)[1] && s[1] == old(s)[2]);
    s[2] = t;  // ◀ W1
    // ? s[2] = s[0];
}

} // verus!
