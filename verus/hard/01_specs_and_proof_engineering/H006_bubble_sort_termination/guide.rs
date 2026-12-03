/* Guide for H006 (Bubble sort as a terminating spec).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H006_bubble_sort_termination/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H006` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inversions, no swaps).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
a recursive proof fn as an induction (M006, M007), a broadcast lemma with its trigger (E078), and
`decreases .. via` with a #[via_fn] (M008).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = s[0] + ... + s[len - 1]. It peels off the LAST element.
pub open spec fn total(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// One level of total at a push, as a broadcast lemma (E078's shape): it fires on every term
// total(t.push(v)) in a function that says `broadcast use lemma_total_push;`.
pub broadcast proof fn lemma_total_push(s: Seq<nat>, v: nat)
    ensures
        #[trigger] total(s.push(v)) == total(s) + v,
{
    assert(s.push(v).drop_last() =~= s);
}

// first_pos(s, from) = the first k >= from with s[k] > 0, or -1 if there is none. Its measure
// counts up to the end: s.len() - from.
pub open spec fn first_pos(s: Seq<nat>, from: int) -> int
    decreases s.len() - from,
{
    if from >= s.len() {
        -1
    } else if s[from] > 0 {
        from
    } else {
        first_pos(s, from + 1)
    }
}

// ==== Part R ==================================================================================

// R1 · a lemma about a scan from `from` to the end inducts the way the scan recurses:
// `decreases s.len() - from` and one recursive call at from + 1. The call changes the CONTEXT
// with both facts at from + 1; the verifier unfolds first_pos at `from` by itself.
proof fn r1_first_pos(s: Seq<nat>, from: int)
    requires
        0 <= from,
    ensures
        first_pos(s, from) >= 0 ==> from <= first_pos(s, from) < s.len() && s[first_pos(s, from)] > 0,
        first_pos(s, from) < 0 ==> forall|i: int| from <= i < s.len() ==> s[i] == 0,
    decreases s.len() - from,
{
    if from < s.len() {
        r1_first_pos(s, from + 1);  // ◀ R1
    }
}

// R2 · `assert(s =~= r.push(a).push(b));` changes the CONTEXT: s is now known to be two pushes on
// r, so a broadcast push lemma fires twice, down the chain. Without it the verifier unfolds total
// only one level (at s itself); the second level, at s.drop_last(), is not unfolded.
proof fn r2_last_two(s: Seq<nat>)
    requires
        s.len() >= 2,
    ensures
        total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s[s.len() - 1],
{
    broadcast use lemma_total_push;  // ◀ R2
    let r = s.subrange(0, s.len() - 2);
    // ? assert(total(s) == total(s.drop_last()) + s.last());
    // ? assert(total(s.drop_last()) == total(r) + s[s.len() - 2]);
    assert(s =~= r.push(s[s.len() - 2]).push(s[s.len() - 1]));  // ◀ R2
}

// R3 · an operation that leaves the last element alone commutes with push:
// `assert(f(s) =~= f(s.drop_last()).push(s.last()));` changes the CONTEXT so the push lemma fires
// on f(s), and then the call on s.drop_last() (the induction hypothesis) finishes. When the
// operation touches the last element, say so with another `=~=`.
proof fn r3_total_update(s: Seq<nat>, k: int, v: nat)
    requires
        0 <= k < s.len(),
    ensures
        total(s.update(k, v)) + s[k] == total(s) + v,
    decreases s.len(),
{
    broadcast use lemma_total_push;
    if k + 1 < s.len() {
        assert(s.update(k, v) =~= s.drop_last().update(k, v).push(s.last()));  // ◀ R3
        r3_total_update(s.drop_last(), k, v);  // ◀ R3
    } else {
        assert(s.update(k, v) =~= s.drop_last().push(v));  // ◀ R3
    }
}

// R4 · `decreases m(s) via f` where the measure m is itself a spec fn changes the GOAL LIST: the
// termination goal of the recursive call, m(argument) < m(s), moves to the END of f's body, under
// the call's branch condition. f knows neither that condition nor anything about m: open the
// branch with `if`, and call the lemma that relates m(argument) to m(s).
// drain(s) lowers s[0] by one until it is 0. Measure: total(s).
pub open spec fn drain(s: Seq<nat>) -> Seq<nat>
    decreases total(s)
    via drain_dec
{
    if s.len() == 0 || s[0] == 0 { s } else { drain(s.update(0, (s[0] - 1) as nat)) }
}

#[via_fn]
proof fn drain_dec(s: Seq<nat>) {
    // ? assert(s.len() > 0);
    if s.len() > 0 && s[0] > 0 {
        // ? assert(total(s.update(0, (s[0] - 1) as nat)) < total(s));
        r3_total_update(s, 0, (s[0] - 1) as nat);  // ◀ R4
    }
}

// R5 · a lemma that follows drain's recursion says `decreases total(s)` and has its OWN
// termination goal at each recursive call (the via fn serves drain only): call the measure lemma
// first. The recursive call is the induction hypothesis. Where the branch condition is known,
// drain unfolds one level by itself.
proof fn r5_drain(s: Seq<nat>)
    ensures
        drain(s).len() == s.len(),
        s.len() > 0 ==> drain(s)[0] == 0,
    decreases total(s),
{
    if s.len() > 0 && s[0] > 0 {
        // ? assert(drain(s) == drain(s.update(0, (s[0] - 1) as nat)));
        r3_total_update(s, 0, (s[0] - 1) as nat);  // ◀ R5
        r5_drain(s.update(0, (s[0] - 1) as nat));  // ◀ R5
    }
}

// R6 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: the
// multiset of s.update(i, a) becomes known (s's multiset with a added and s[i] removed), and so
// do the multisets of a push and a remove, and the multiset's size. Two updates that exchange
// two values then keep the multiset with no further step.
proof fn r6_exchange_ends(s: Seq<int>)
    requires
        s.len() >= 2,
    ensures
        s.update(0, s.last()).update(s.len() - 1, s[0]).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: zero_all(s) sets the first positive entry to 0 until there is none. Its
// measure total(s) drops at each step: R3's lemma at the scanned index k. The via fn opens the
// branch k >= 0 (R4) and gets k's facts (0 <= k < s.len(), s[k] > 0) from the scan lemma (R1),
// which the measure lemma needs.
pub open spec fn zero_all(s: Seq<nat>) -> Seq<nat>
    decreases total(s)
    via zero_all_dec
{
    let k = first_pos(s, 0);
    if k < 0 { s } else { zero_all(s.update(k, 0)) }
}

#[via_fn]
proof fn zero_all_dec(s: Seq<nat>) {
    let k = first_pos(s, 0);
    if k >= 0 {
        r1_first_pos(s, 0);  // ◀ W1
        r3_total_update(s, k, 0);  // ◀ W1
    }
}

// W2 · R5 + R1: the lemma about zero_all follows the same recursion (R5). The scan lemma (R1)
// gives the base case (no positive entry left) and the index facts the measure lemma needs.
proof fn w2_zero_all(s: Seq<nat>)
    ensures
        zero_all(s).len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> zero_all(s)[i] == 0,
    decreases total(s),
{
    let k = first_pos(s, 0);
    r1_first_pos(s, 0);  // ◀ W2
    if k >= 0 {
        r3_total_update(s, k, 0);  // ◀ W2
        w2_zero_all(s.update(k, 0));  // ◀ W2
    }
}

} // verus!
