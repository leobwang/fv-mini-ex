/* Guide for E012 (Last element).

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
  - From a terminal: `tools/check-file verus/easy/E012_last_element/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a Vec<u8>, the k-th element
from the end).
Assumed: Verus basics (fn, requires/ensures, i64/usize, assert, spec int/nat).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the experiments below work directly on a borrowed Vec (v: &Vec<i64> in Part R,
// s: &Vec<u8> in Part W).

// ==== Part R ==================================================================================

// R1 · the exec index `v[i]` changes the GOAL LIST and the CONTEXT. It adds the goal i < v.len()
// (a precondition of the indexing: reading past the end is rejected), and afterwards the value
// read is known to be v@[i], the element of the view v@ (a mathematical Seq<i64>). In spec code
// (ensures, assert) v.len() and v[i] are shorthands for v@.len() and v@[i], with an int index.
// Here x starts as 0, and the step reads the element at index 2.
fn r1_index(v: &Vec<i64>) -> (x: i64)
    requires
        v.len() >= 3,
    ensures
        x == v@[2],
{
    // ? let bad = v[3];
    // ? assert(v.len() == v@.len());
    let mut x: i64 = 0;
    // ? assert(x == v[2]);
    x = v[2];  // ◀ R1
    // ? assert(x == v@[2]);
    x
}

// R2 · exec `usize` subtraction adds an UNDERFLOW goal to the GOAL LIST: `v.len() - k` must not go
// below 0, so the verifier must know v.len() >= k there. A `requires` puts that fact in the
// CONTEXT for the whole body. In spec code `v@.len() - k` is an int: it never underflows, and it
// can be negative.
fn r2_minus(v: &Vec<i64>) -> (k: usize)
    requires
        v.len() >= 2,  // ◀ R2
    ensures
        k + 2 == v.len(),
{
    // ? let bad = v.len() - 3;
    // ? assert(v@.len() - 3 < v@.len());
    // ? assert(v@.len() - 3 >= 0);
    v.len() - 2
}

// ==== Part W ==================================================================================

// W1 · R2 then R1: read the k-th element from the end of a Vec<u8> s, at index s.len() - k. Each
// half needs its own fact in the requires: k <= s.len() makes the usize subtraction safe (R2), and
// k >= 1 puts the index below s.len(), so the read is allowed (R1).
fn w1_from_end(s: &Vec<u8>, k: usize) -> (c: u8)
    requires
        k <= s.len(),  // ◀ W1
        k >= 1,  // ◀ W1
    ensures
        c == s@[s@.len() - k],
{
    // ? let bad = s[s.len() - k + 1];
    let i = s.len() - k;
    // ? assert(i < s.len());
    s[i]
}

} // verus!
