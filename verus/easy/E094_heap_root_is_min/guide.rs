/* Guide for E094 (Heap root is the minimum).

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
  - From a terminal: `tools/check-file verus/easy/E094_heap_root_is_min/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E094` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no heap, no parent index).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if, assert, Seq and s[i]), and a
proof fn that calls itself on n - 1 (E010).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// back2(i) = i - 2: the index two places before i.
pub open spec fn back2(i: int) -> int {
    i - 2
}

// rises_by_twos(s): every entry is at least the entry two places before it. The even positions
// rise, and so do the odd ones. Its forall marks BOTH ends of a step as the trigger (R3).
pub open spec fn rises_by_twos(s: Seq<u64>) -> bool {
    forall|i: int| 2 <= i < s.len() ==> #[trigger] s[back2(i)] <= #[trigger] s[i]
}

// ==== Part R ==================================================================================

// R1 · `decreases i` on an INT measure changes the GOAL LIST: every recursive call adds the goal
// that its argument is smaller than i AND still >= 0. A nat is >= 0 by itself; an int is not, so
// the call must sit in a branch that keeps its argument >= 0. Spec `/` rounds DOWN, so
// (0 - 1) / 2 is -1, not 0 as Rust's exec `/` would give.
proof fn r1_count_down(i: int)
    decreases i,  // ◀ R1
{
    if i >= 2 {
        r1_count_down(back2(i));
    }
    // ? if i > 0 { r1_count_down(back2(i)); }
    // ? assert((0 - 1) / 2 == -1);
}

// R2 · a recursive call `r2_first_of_class(s, back2(i));` changes the CONTEXT: the lemma's own
// ensures at back2(i) becomes known, the induction hypothesis s[back2(i) % 2] <= s[back2(i)].
// Together with the step fact s[back2(i)] <= s[i] from rises_by_twos (known before the call too)
// it gives the ensures at i. The chain i, i - 2, i - 4, ... ends at i % 2 (0 or 1), where
// nothing is left to prove.
proof fn r2_first_of_class(s: Seq<u64>, i: int)
    requires
        rises_by_twos(s),
        0 <= i < s.len(),
    ensures
        s[i % 2] <= s[i],
    decreases i,
{
    if i >= 2 {
        // ? assert(s[back2(i)] <= s[i]);
        // ? assert(s[back2(i) % 2] <= s[back2(i)]);
        r2_first_of_class(s, back2(i));  // ◀ R2
        // ? assert(s[i % 2] <= s[back2(i)]);
    }
}

// R3 · a forall fact in the CONTEXT is used only at its trigger terms. rises_by_twos's trigger is
// the pair s[back2(i)], s[i], so it says something about the step into i only once a term
// s[back2(i)] appears. s[i - 2] is the same entry, but it is not that term: the ensures below
// does not fire the forall. An assert that mentions s[back2(i)] does, and back2(i) == i - 2 then
// finishes. (A recursive call on back2(i), as in R2, puts the term in by its ensures.)
proof fn r3_one_step(s: Seq<u64>, i: int)
    requires
        rises_by_twos(s),
        2 <= i < s.len(),
    ensures
        s[i - 2] <= s[i],
{
    // ? assert(s[i - 2] <= s[i]);
    assert(s[back2(i)] <= s[i]);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 with a lower end j: s[j] <= s[i] when i - j is even. Induction down the
// chain from i to j: the call on back2(i) needs its requires, j <= back2(i), so the guard is
// i > j (with i - j even that means i >= j + 2); the call is the hypothesis at back2(i) and
// puts the trigger term s[back2(i)] in.
proof fn w1_same_class(s: Seq<u64>, j: int, i: int)
    requires
        rises_by_twos(s),
        0 <= j <= i < s.len(),
        (i - j) % 2 == 0,
    ensures
        s[j] <= s[i],
    decreases i,
{
    // ? if i >= 2 { w1_same_class(s, j, back2(i)); }
    if i > j {
        w1_same_class(s, j, back2(i));  // ◀ W1
    }
}

} // verus!
