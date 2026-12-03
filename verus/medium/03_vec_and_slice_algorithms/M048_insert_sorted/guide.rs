/* Guide for M048 (Insert into sorted Vec).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M048_insert_sorted/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M048` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorted Vec, no `<=` scan).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u64, Vec and v@,
spec fn, proof fn, `&mut` parameters with old(v) and final(v)).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// tri(n) = 0 + 1 + ... + n, and the lemma that it is monotone. The lemma needs induction, so the
// verifier knows "tri(a) <= tri(b)" only where the lemma is called.
pub open spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

proof fn lemma_tri_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        tri(a) <= tri(b),
    decreases b,
{
    if a < b {
        lemma_tri_mono(a, (b - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: vstd's facts
// about s.to_multiset() (the multiset of s's elements: each value with how often it occurs) become
// known in this scope, among them to_multiset_insert:
// s.insert(i, a).to_multiset() == s.to_multiset().insert(a) (one more a, the rest unchanged).
// Without it the verifier knows nothing about to_multiset.
proof fn r1_insert_count(s: Seq<u64>, i: int, a: u64, b: u64)
    requires
        0 <= i <= s.len(),
        a != b,
    ensures
        s.insert(i, a).to_multiset().count(b) == s.to_multiset().count(b),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
    // ? assert(s.insert(i, a).to_multiset() == s.to_multiset().insert(a));
    // ? assert(s.insert(i, a).to_multiset().count(a) == s.to_multiset().count(a) + 1);
}

// R2 · `v.insert(i, x);` adds a GOAL (its precondition i <= v.len()) and then changes the CONTEXT:
// afterwards v@ is the old v@ with x put at position i, v@ == (v@ before).insert(i as int, x), so
// v.len() grew by one. `let ghost before = v@;` names the contents before the call, so later
// asserts can talk about them.
fn r2_insert(v: &mut Vec<u64>, i: usize)
    requires
        i <= old(v).len(),  // ◀ R2
    ensures
        final(v).len() == old(v).len() + 1,
        final(v)[i as int] == 7,
{
    let ghost before = v@;
    v.insert(i, 7);  // ◀ R2
    // ? assert(v@ == before.insert(i as int, 7));
    // ? assert(forall|k: int| 0 <= k < i ==> v[k] == before[k]);
}

// R3 · index shifting is already in the CONTEXT: the verifier knows the entries of s.insert(i, x)
// in three cases, positions k < i hold s[k], position i holds x, and positions k > i hold s[k - 1]:
// everything from i on moves up by one. It uses these facts for every position a goal mentions. A
// goal that asks for SOME position (`contains`, an `exists`) needs the position written down:
// assert the entry at it.
proof fn r3_shift(s: Seq<u64>, i: int, j: int, x: u64)
    requires
        0 <= i <= j < s.len(),
    ensures
        s.insert(i, x).contains(s[j]),
{
    // ? assert(s.insert(i, x)[j] == s[j]);
    assert(s.insert(i, x)[j + 1] == s[j]);  // ◀ R3
}

// R4 · `assert forall|a: int, b: int| P(a, b) implies Q(a, b) by { … }` changes the CONTEXT: inside
// the block a and b are arbitrary with P(a, b) known, and the block proves Q(a, b); afterwards
// "for all a, b: P(a, b) ==> Q(a, b)" is known. That is how to prove a pairwise property
// (sortedness, or tri of a sorted sequence) when each pair needs its own step, here a lemma call.
proof fn r4_pairs(s: Seq<u64>)
    requires
        forall|a: int, b: int| 0 <= a < b < s.len() ==> s[a] <= s[b],
    ensures
        forall|a: int, b: int| 0 <= a < b < s.len() ==> tri(s[a] as nat) <= tri(s[b] as nat),
{
    // ? assert forall|a: int, b: int| 0 <= a < b < s.len() implies tri(s[a] as nat) <= tri(s[b] as nat) by { }
    assert forall|a: int, b: int| 0 <= a < b < s.len() implies tri(s[a] as nat) <= tri(s[b] as nat) by {
        lemma_tri_mono(s[a] as nat, s[b] as nat);  // ◀ R4
    }
}

// R5 · `while i < v.len() && v[i] == 0` with `decreases v.len() - i` changes the GOAL LIST. `&&`
// evaluates its right side only when the left is true, so the guard's own i < v.len() makes v[i]
// safe. In the body the guard is known; after the loop its negation is: i == v.len() or
// v[i] != 0. The invariant i <= v.len() is what is known about i AFTER the loop (here for the
// postcondition; in a caller that inserts at i, for insert's precondition). `decreases` makes
// Verus prove the loop ends.
fn r5_skip_zeros(v: &Vec<u64>) -> (i: usize)
    ensures
        i <= v.len(),
        forall|k: int| 0 <= k < i ==> v[k] == 0,
        i < v.len() ==> v[i as int] != 0,
{
    let mut i: usize = 0;
    while i < v.len() && v[i] == 0
        invariant
            i <= v.len(),  // ◀ R5
            forall|k: int| 0 <= k < i ==> v[k] == 0,  // ◀ R5
        decreases v.len() - i,  // ◀ R5
    {
        // ? assert(v[i as int] == 0);
        i += 1;
    }
    // ? assert(i == v.len() || v[i as int] != 0);
    i
}

// ==== Part W ==================================================================================

// W1 · R5 + R2 + R3 + R1: put y right after the leading block of zeros, and return where it went.
// The scan (R5) finds the first non-zero position p; insert at p (R2); the entries from p on are
// the old ones shifted up by one (R3); the multiset gains one y (R1).
fn w1_after_zeros(w: &mut Vec<u64>, y: u64) -> (p: usize)
    ensures
        p <= old(w).len(),
        forall|k: int| 0 <= k < p ==> final(w)[k] == 0,
        p < old(w).len() ==> old(w)[p as int] != 0,
        final(w)[p as int] == y,
        forall|k: int| p < k <= old(w).len() ==> final(w)[k] == old(w)[k - 1],
        final(w)@.to_multiset().count(y) == old(w)@.to_multiset().count(y) + 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W1
    let mut i: usize = 0;
    while i < w.len() && w[i] == 0
        invariant
            i <= w.len(),  // ◀ W1
            forall|k: int| 0 <= k < i ==> w[k] == 0,  // ◀ W1
        decreases w.len() - i,
    {
        i += 1;
    }
    w.insert(i, y);
    i
}

} // verus!
