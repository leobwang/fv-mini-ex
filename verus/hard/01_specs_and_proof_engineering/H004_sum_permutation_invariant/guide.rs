/* Guide for H004 (Sum is permutation-invariant).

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
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H004_sum_permutation_invariant/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H004` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sum, no permutation lemma).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
Seq with subrange and `=~=`, choose (E028), a recursive proof fn with `decreases` as an induction
(M006, M007), M004 (sum over a concatenation, by induction on the right operand), and E053
(multisets, and the push fact of group_to_multiset_ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// count(s, x) = how many times x occurs in s. Like the exercise's sum it peels off the LAST
// element: count(s, x) is defined from count(s.drop_last(), x).
pub open spec fn count(s: Seq<int>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
}

// count over a concatenation: M004's lemma, for count. W1 calls it.
pub proof fn lemma_count_concat(a: Seq<int>, b: Seq<int>, x: int)
    ensures
        count(a + b, x) == count(a, x) + count(b, x),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_count_concat(a, b.drop_last(), x);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// ==== Part R ==================================================================================

// R1 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT for the rest
// of the function. Of its six facts about a.to_multiset(), these four are used here, for every
// a, i, x (the other two are about a.insert(i, x) and a.update(i, x)):
//   a.push(x).to_multiset() == a.to_multiset().insert(x)          (one more x)
//   a.remove(i).to_multiset() == a.to_multiset().remove(a[i])     (one fewer a[i]; 0 <= i < a.len())
//   a.to_multiset().len() == a.len()
//   a.contains(x) <==> a.to_multiset().count(x) > 0
// a.remove(i) is a without its element at index i: a.subrange(0, i) + a.subrange(i + 1, a.len()).
// Without the group the verifier knows nothing about to_multiset: vstd proves these by induction.
proof fn r1_multiset(a: Seq<int>, i: int)
    requires
        0 <= i < a.len(),
    ensures
        a.remove(i).to_multiset() == a.to_multiset().remove(a[i]),
        a.remove(i).to_multiset().len() == a.len() - 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R1
    // ? assert(a.push(7).to_multiset() == a.to_multiset().insert(7));
}

// R2 · a broadcast fact is used only when its TRIGGER term occurs in the proof. The `contains`
// fact fires on a term a.to_multiset().count(x), the length fact on a.to_multiset().len(). When
// the goal does not mention that term, write it yourself: an assert that mentions it changes the
// CONTEXT (the fact fires, here for a and, the two multisets being equal, for b).
proof fn r2_contains(a: Seq<int>, b: Seq<int>, i: int)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= i < a.len(),
    ensures
        b.contains(a[i]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // ? assert(b.contains(a[i]));
    assert(a.to_multiset().count(a[i]) > 0);  // ◀ R2
}

proof fn r2_len(a: Seq<int>, b: Seq<int>)
    requires
        a.len() == 0,
        a.to_multiset() == b.to_multiset(),
    ensures
        b.len() == 0,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(b.to_multiset().len() == 0);  // ◀ R2
}

// R3 · `let j = choose|j: int| 0 <= j < b.len() && b[j] == x;` changes the CONTEXT: b.contains(x)
// IS `exists|k: int| 0 <= k < b.len() && b[k] == x`, and choose names such a k. choose promises
// only its condition: keep the range in it, or j may lie outside b.
proof fn r3_choose(b: Seq<int>, x: int) -> (j: int)
    requires
        b.contains(x),
    ensures
        0 <= j < b.len(),
        b[j] == x,
{
    // ? assert(exists|k: int| 0 <= k < b.len() && b[k] == x);
    let j = choose|j: int|
        0 <= j < b.len() &&  // ◀ R3
        b[j] == x;
    j
}

// R4 · `assert(a =~= a.drop_last().push(a.last()));` changes the CONTEXT. R1's push fact fires on
// a term `….push(…).to_multiset()`, and a.to_multiset() is not one. After the assert, a IS
// a.drop_last().push(a.last()), so the push fact speaks about a.
proof fn r4_push(a: Seq<int>)
    requires
        a.len() > 0,
    ensures
        a.to_multiset() == a.drop_last().to_multiset().insert(a.last()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert(a =~= a.drop_last().push(a.last()));  // ◀ R4
}

// R5 · `assert(b =~= b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));` changes
// the CONTEXT: b is split into the part before j, the element b[j], and the part after it. The
// verifier proves the equation when you state it, but never thinks of it. b.remove(j) is, by its
// definition, the two outer parts concatenated (first probe).
proof fn r5_split(b: Seq<int>, j: int, x: int)
    requires
        0 <= j < b.len(),
    ensures
        count(b, x) == count(b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int), x),
{
    // ? assert(b.remove(j) == b.subrange(0, j) + b.subrange(j + 1, b.len() as int));
    // ? assert(b == b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));
    assert(b =~= b.subrange(0, j) + seq![b[j]] + b.subrange(j + 1, b.len() as int));  // ◀ R5
}

// R6 · `assert(count(seq![v].drop_last(), v) == 0);` changes the CONTEXT. Verus unfolds a
// recursive spec fn one level per term it sees: count(seq![v], v) becomes
// count(seq![v].drop_last(), v) + 1, and that inner term is not unfolded again. Writing it as its
// own term unfolds it (its argument is empty, so it is 0).
proof fn r6_singleton(v: int)
    ensures
        count(seq![v], v) == 1,
{
    // ? assert(count(seq![v], v) == 1);
    // ? assert(seq![v].drop_last() =~= Seq::<int>::empty());
    assert(count(seq![v].drop_last(), v) == 0);  // ◀ R6
}

// R7 · a recursive lemma with `decreases a.len()` changes the GOAL LIST: every recursive call must
// make a shorter, and nothing else. The other arguments are free: here the call passes
// b.drop_first(), not b.drop_last(). The call adds the lemma's ensures at those arguments (the
// induction hypothesis) to the CONTEXT. A call that shrinks only b is rejected (probe).
proof fn r7_free(a: Seq<int>, b: Seq<int>, x: int)
    requires
        a.len() <= b.len(),
    ensures
        count(a, x) <= b.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        r7_free(a.drop_last(), b.drop_first(), x);  // ◀ R7
        // ? r7_free(a, b.drop_first(), x);
    }
}

// R8 · `a.lemma_reverse_to_multiset();` (a vstd lemma called like a method) changes the CONTEXT:
// a.reverse().to_multiset() == a.to_multiset() is known afterwards.
proof fn r8_reverse(a: Seq<int>, x: int)
    ensures
        a.reverse().to_multiset().count(x) == a.to_multiset().count(x),
{
    a.lemma_reverse_to_multiset();  // ◀ R8
}

// ==== Part W ==================================================================================

// W1 · three concat calls + R6: moving one element v out of the middle of l + seq![v] + r
// changes count by 1 if v == x, else 0. (l + seq![v]) + r splits at r, l + seq![v] at seq![v],
// and l + r at r; the one-element count is unfolded with R6.
proof fn w1_take_out(l: Seq<int>, r: Seq<int>, v: int, x: int)
    ensures
        count(l + seq![v] + r, x) == count(l + r, x) + if v == x { 1int } else { 0int },
{
    lemma_count_concat(l + seq![v], r, x);  // ◀ W1
    lemma_count_concat(l, seq![v], x);  // ◀ W1
    lemma_count_concat(l, r, x);  // ◀ W1
    assert(count(seq![v].drop_last(), x) == 0);  // ◀ W1
}

// W2 · R1 + multiset algebra: the same element pushed on both sides cancels. R1's push fact gives
// a.push(x).to_multiset() == a.to_multiset().insert(x); removing x again is a.to_multiset().
proof fn w2_cancel(a: Seq<int>, b: Seq<int>, x: int)
    requires
        a.push(x).to_multiset() == b.push(x).to_multiset(),
    ensures
        a.to_multiset() == b.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2
    // ? assert(a.to_multiset() == a.push(x).to_multiset().remove(x));
    assert(a.to_multiset() =~= a.push(x).to_multiset().remove(x));  // ◀ W2
}

} // verus!
