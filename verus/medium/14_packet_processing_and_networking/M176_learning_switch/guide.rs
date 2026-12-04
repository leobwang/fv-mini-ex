/* Guide for M176 (Learning switch never reflects).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M176_learning_switch/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M176` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (Seq<u32> and
Vec<u32> values: no pairs, no keys, no ports).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, Option, enums and match, spec fn, proof fn, &mut parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = s[0] + ... + s[len - 1], peeling the last element.
pub open spec fn total(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// distinct(s): no value appears twice in s.
pub open spec fn distinct(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] != s[j]
}

// ==== Part R ==================================================================================

// R1 · an induction lemma about s.update(i, x) changes the GOAL LIST: `decreases s.len()` and a
// recursive call on s.drop_last() give the fact for the shorter sequence. The verifier does not
// see by itself how update and drop_last interact, so each case states it with =~=: when i is not
// the last index they commute, and when it is, the update's drop_last is s.drop_last().
proof fn r1_total_update(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i < s.len(),
    ensures
        total(s.update(i, x)) == total(s) - s[i] + x,
    decreases s.len(),
{
    if i < s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R1
        r1_total_update(s.drop_last(), i, x);  // ◀ R1
    } else {
        // ? assert(total(s.update(i, x)) == total(s.drop_last()) + x);
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R1
    }
}

// R2 · `assert forall|i| P(i) implies Q(i) by { lemma(i); }` changes the CONTEXT: it lifts a lemma
// that takes one value i to the fact for every i. Inside an exec fn the same lines go in a
// `proof { }` block.
proof fn r2_all_updates(s: Seq<u32>, x: u32)
    ensures
        forall|i: int| 0 <= i < s.len() ==> total(#[trigger] s.update(i, x)) == total(s) - s[i] + x,
{
    assert forall|i: int| 0 <= i < s.len() implies total(#[trigger] s.update(i, x)) == total(s) - s[i] + x by {
        r1_total_update(s, i, x);  // ◀ R2
    }
}

// R3 · `v.push(x)` makes v@ the old v@.push(x), but a spec fn that peels the last element unfolds
// on it only when the verifier knows that the pushed sequence without its last element is the old
// one. One =~= before the push supplies it.
fn r3_push(v: &mut Vec<u32>, x: u32)
    ensures
        total(final(v)@) == total(old(v)@) + x,
{
    // ? assert(total(v@.push(x)) == total(v@) + x);
    assert(v@.push(x).drop_last() =~= v@);  // ◀ R3
    v.push(x);
}

// R4 · "no value twice" survives a push only when the pushed value is fresh. The freshness fact
// in the CONTEXT (here a `requires`; in a search, what its None result promises) is what proves
// the new pairs (j, last) distinct.
fn r4_push_fresh(v: &mut Vec<u32>, x: u32)
    requires
        distinct(old(v)@),
        forall|j: int| 0 <= j < old(v).len() ==> old(v)[j] != x,  // ◀ R4
    ensures
        distinct(final(v)@),
{
    v.push(x);
}

} // verus!
