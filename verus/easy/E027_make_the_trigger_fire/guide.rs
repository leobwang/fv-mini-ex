/* Guide for E027 (Make the trigger fire).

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
  - From a terminal: `tools/check-file verus/easy/E027_make_the_trigger_fire/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E027` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no is_pos, no Seq<int>, no sum).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert, Seq and indexing s[i], forall
in a requires; an exec fn with a named return (r: u32), indexing a &Vec<u32> as v[k], and the
overflow check on u32 arithmetic), and E013 (forall over an int index).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// even(x): x is divisible by 2. small(x): the u32 x is below 1000.
pub open spec fn even(x: int) -> bool {
    x % 2 == 0
}

pub open spec fn small(x: u32) -> bool {
    x < 1000
}

// ==== Part R ==================================================================================

// R1 · a term that matches the trigger changes the CONTEXT. A `forall` in the context is used
// only at the terms it is written for: `#[trigger] even(t[i])` means "use me for a term
// even(t[k])", and then the verifier knows the INSTANCE at k: the body with i replaced by k,
// 0 <= k < t.len() ==> even(t[k]). Its left side is the GUARD. The goal t[3] % 2 == 0 has the
// term t[3] but no even(t[3]), so nothing fires. `assert(even(t[3]));` writes that term: the
// instance at k = 3 fires, proves the assert, and even(t[3]) unfolds to t[3] % 2 == 0.
proof fn r1_fire(t: Seq<int>)
    requires
        t.len() == 5,
        forall|i: int| 0 <= i < t.len() ==> #[trigger] even(t[i]),
    ensures
        t[3] % 2 == 0,
{
    // ? assert(t[3] % 2 == 0);
    assert(even(t[3]));  // ◀ R1
    // ? assert(t[4] % 2 == 0);
    // ? assert(even(t[7]));
    // ? assert(even(t.last()));
}

// ==== Part W ==================================================================================

// W1 · R1 in exec code, at an index the caller picks: the overflow check of `v[k] * 3` needs
// v[k] < 1000, which only the quantified `requires` can give, through the term small(v[k]).
fn w1_triple(v: &Vec<u32>, k: usize) -> (r: u32)
    requires
        k < v.len(),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] small(v[i]),
    ensures
        r == 3 * v[k as int],
{
    // ? assert(v[k as int] < 1000);
    assert(small(v[k as int]));  // ◀ W1
    v[k] * 3
}

} // verus!
