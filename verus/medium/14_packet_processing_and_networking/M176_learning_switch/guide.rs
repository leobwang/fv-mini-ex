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
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a Vec of distinct u32 values:
no pairs, no keys, no ports).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, Option, enums and match, spec fn, proof fn, &mut parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// last_even(s) = the LAST even element of s, or None when s has no even element. Like the
// exercise's spec fn it searches from the end: it looks at s.last(), then recurses on s.drop_last().
pub open spec fn last_even(s: Seq<u32>) -> Option<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s.last() % 2 == 0 {
        Some(s.last())
    } else {
        last_even(s.drop_last())
    }
}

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

// R1 · a search that scans from the END, i from v.len() down to 0, changes the GOAL LIST to match
// the spec fn's own recursion. The invariant "the answer for all of v is the answer for v[0..i]"
// starts true once the verifier knows v[0..len] is v (an =~= before the loop), and one pass keeps
// it once it knows that v[0..i] without its last element is v[0..i-1] (an =~= in the body): then
// last_even unfolds one level, either to the hit v[i-1] or to v[0..i-1]. A second invariant, "no
// even element at i or later", is what the None result promises.
fn r1_find_last_even(v: &Vec<u32>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < v.len() && v[i as int] % 2 == 0 && last_even(v@) == Some(v[i as int]),
            None => last_even(v@) is None && forall|j: int| 0 <= j < v.len() ==> v[j] % 2 != 0,
        },
{
    let mut i = v.len();
    // ? assert(last_even(v@.subrange(0, i as int)) == last_even(v@));
    assert(v@.subrange(0, i as int) =~= v@);  // ◀ R1
    while i > 0
        invariant
            i <= v.len(),
            last_even(v@) == last_even(v@.subrange(0, i as int)),  // ◀ R1
            forall|j: int| i <= j < v.len() ==> v[j] % 2 != 0,  // ◀ R1
        decreases i,
    {
        assert(v@.subrange(0, i as int).drop_last() =~= v@.subrange(0, i - 1));  // ◀ R1
        if v[i - 1] % 2 == 0 {
            return Some(i - 1);
        }
        i = i - 1;
    }
    // ? assert(i == 0);
    None
}

// R2 · an induction lemma about s.update(i, x) changes the GOAL LIST: `decreases s.len()` and a
// recursive call on s.drop_last() give the fact for the shorter sequence. The verifier does not
// see by itself how update and drop_last interact, so each case states it with =~=: when i is not
// the last index they commute, and when it is, the update's drop_last is s.drop_last().
proof fn r2_total_update(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i < s.len(),
    ensures
        total(s.update(i, x)) == total(s) - s[i] + x,
    decreases s.len(),
{
    if i < s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R2
        r2_total_update(s.drop_last(), i, x);  // ◀ R2
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R2
    }
}

// R3 · `assert forall|i| P(i) implies Q(i) by { lemma(i); }` changes the CONTEXT: it lifts a lemma
// that takes one value i to the fact for every i. Inside an exec fn the same lines go in a
// `proof { }` block.
proof fn r3_all_updates(s: Seq<u32>, x: u32)
    ensures
        forall|i: int| 0 <= i < s.len() ==> total(#[trigger] s.update(i, x)) == total(s) - s[i] + x,
{
    assert forall|i: int| 0 <= i < s.len() implies total(#[trigger] s.update(i, x)) == total(s) - s[i] + x by {
        r2_total_update(s, i, x);  // ◀ R3
    }
}

// R4 · `v.push(x)` makes v@ the old v@.push(x), but a spec fn that peels the last element unfolds
// on it only when the verifier knows that the pushed sequence without its last element is the old
// one. One =~= before the push supplies it.
fn r4_push(v: &mut Vec<u32>, x: u32)
    ensures
        total(final(v)@) == total(old(v)@) + x,
{
    assert(v@.push(x).drop_last() =~= v@);  // ◀ R4
    v.push(x);
}

// R5 · "no value twice" survives a push only when the pushed value is fresh. The freshness fact
// in the CONTEXT (here a `requires`; in a search, what its None result promises) is what proves
// the new pairs (j, last) distinct.
fn r5_push_fresh(v: &mut Vec<u32>, x: u32)
    requires
        distinct(old(v)@),
        forall|j: int| 0 <= j < old(v).len() ==> old(v)[j] != x,  // ◀ R5
    ensures
        distinct(final(v)@),
{
    v.push(x);
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R5: add x to a Vec of distinct values unless it is already there.
//   search from the end with "x is not at i or later" as the invariant (R1), and distinct(v@)
//   restated, because the early return inside the loop does not see the `requires`; when x is
//   absent, push it: distinct survives because x is fresh (R5), and total unfolds once (R4).
fn w1_add(v: &mut Vec<u32>, x: u32)
    requires
        distinct(old(v)@),
    ensures
        distinct(final(v)@),
        (forall|j: int| 0 <= j < old(v).len() ==> old(v)[j] != x) ==> total(final(v)@) == total(old(v)@) + x,
{
    let mut i = v.len();
    while i > 0
        invariant
            i <= v.len(),
            distinct(v@),  // ◀ W1
            forall|j: int| i <= j < v.len() ==> v[j] != x,  // ◀ W1
        decreases i,
    {
        if v[i - 1] == x {
            return;
        }
        i = i - 1;
    }
    assert(v@.push(x).drop_last() =~= v@);  // ◀ W1
    v.push(x);
}

} // verus!
