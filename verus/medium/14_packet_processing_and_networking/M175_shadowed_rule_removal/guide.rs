/* Guide for M175 (Removing a shadowed rule).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M175_shadowed_rule_removal/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M175` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a count over a sequence of
integers: no rules, no packets, no first match).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, recursive spec fns with decreases,
Seq and its operations s[k], s.len(), s.drop_first()).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// cnt(s, t) = how many elements of s are below the threshold t. It peels off the FIRST element:
// cnt(s, t) is defined from cnt(s.drop_first(), t).
pub open spec fn cnt(s: Seq<int>, t: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] < t { 1nat } else { 0nat }) + cnt(s.drop_first(), t) }
}

// ==== Part R ==================================================================================

// R1 · a recursive call on s.drop_first() at j - 1, under `decreases j`, changes the CONTEXT: it
// is the induction hypothesis for the tail. Entry j - 1 of the tail is entry j of s, so the
// call's requires hold, and its ensures are known afterwards. Without the call, cnt unfolds one
// level and stops: nothing is known about cnt of the tail.
proof fn r1_count_pos(s: Seq<int>, t: int, j: int)
    requires
        0 <= j < s.len(),
        s[j] < t,
    ensures
        cnt(s, t) >= 1,
    decreases j,
{
    if j > 0 {
        // ? assert(s.drop_first()[j - 1] == s[j]);
        r1_count_pos(s.drop_first(), t, j - 1);  // ◀ R1
    }
}

// R2 · `assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));` changes the CONTEXT.
// s.remove(j) is s without entry j: entries after j move down by one. For 0 < j, its first entry
// is s[0] and its tail is the tail of s without entry j - 1. The verifier knows the entries, but
// it does not equate the two sequences inside a cnt(…) call by itself: `=~=` compares them entry
// by entry, and afterwards they are equal.
proof fn r2_remove_shift(s: Seq<int>, t: int, j: int)
    requires
        0 < j < s.len(),
    ensures
        cnt(s.remove(j), t) == (if s[0] < t { 1nat } else { 0nat }) + cnt(s.drop_first().remove(j - 1), t),
{
    // ? assert(s.remove(j)[0] == s[0]);
    // ? assert(s.remove(j).drop_first() == s.drop_first().remove(j - 1));
    assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));  // ◀ R2
}

// R3 · `assert forall|x| A(x) implies B(x) by { … }` changes the CONTEXT: it proves B(x) for an
// arbitrary x, knowing A(x), and then `forall|x| A(x) ==> B(x)` is known. A lemma about ONE x
// (R1's) becomes a fact about every x by calling it inside the block. With `==>` instead of
// `implies`, A(x) is not known in the block, and the call's requires fail.
proof fn r3_lift(s: Seq<int>, t: int)
    ensures
        forall|j: int| 0 <= j < s.len() && s[j] < t ==> cnt(s, t) >= 1,
{
    // ? assert forall|j: int| 0 <= j < s.len() && s[j] < t ==> cnt(s, t) >= 1 by { r1_count_pos(s, t, j); }
    assert forall|j: int| 0 <= j < s.len() && s[j] < t implies cnt(s, t) >= 1 by {
        r1_count_pos(s, t, j);  // ◀ R3
    }
}

// R4 · a recursive call whose ensures is a `forall` adds that forall to the CONTEXT, but a forall
// is used only at terms that match its trigger, here cnt(s.drop_first(), t). Unfolding cnt(s, t)
// produces that call without "mentioning" it, so the forall does not fire. Write the instance you
// need as an assert: it mentions the term, the forall fires, and the fact is known.
proof fn r4_instance(s: Seq<int>)
    ensures
        forall|t: int| cnt(s, t) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r4_instance(s.drop_first());
        // ? assert(cnt(s, 0) <= s.len());
        assert forall|t: int| cnt(s, t) <= s.len() by {
            assert(cnt(s.drop_first(), t) <= s.drop_first().len());  // ◀ R4
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: removing an element that is not below t keeps cnt. Induction on j: the call at
// the tail and j - 1 (R1), then R2's assert to see that the call is about the tail of
// s.remove(j). For j == 0, s.remove(0) is s.drop_first(), and the verifier sees that by itself.
proof fn w1_remove_uncounted(s: Seq<int>, t: int, j: int)
    requires
        0 <= j < s.len(),
        s[j] >= t,
    ensures
        cnt(s.remove(j), t) == cnt(s, t),
    decreases j,
{
    if j > 0 {
        w1_remove_uncounted(s.drop_first(), t, j - 1);  // ◀ W1
        assert(s.remove(j).drop_first() =~= s.drop_first().remove(j - 1));  // ◀ W1
    } else {
        // ? assert(s.remove(0) == s.drop_first());
    }
}

} // verus!
