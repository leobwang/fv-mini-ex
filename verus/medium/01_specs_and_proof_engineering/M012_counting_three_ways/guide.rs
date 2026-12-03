/* Guide for M012 (Counting three ways).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M012_counting_three_ways/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no count of x, no x == y
closure).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
a recursive proof fn with `decreases s.len()` as an induction on a Seq (M004, M005), the
`s.push(y).drop_last() =~= s` unfolding (E078), and the to_multiset lemma group (E031).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = s[0] + s[1] + ... + s[len - 1], the sum. Like count in the exercise it peels off the
// LAST element: total(s) is defined from total(s.drop_last()).
pub open spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · a vstd lemma about sequences is a METHOD of Seq: `t.lemma_filter_push(e, p);` changes the
// CONTEXT with its ensures at (t, e, p): t.push(e).filter(p) is t.filter(p).push(e) when p(e),
// and t.filter(p) otherwise. filter is opaque: without the lemma the verifier has only vstd's
// default facts (no longer than t, elements satisfy p and occur in t), none about a push. The fact is about the closure p exactly as written: `|y: int| y >= 1` means
// the same as `|y: int| y > 0`, but to the verifier it is another function.
proof fn r1_filter_push(s: Seq<int>, e: int)
    ensures
        s.push(e).filter(|y: int| y > 0).len() == s.filter(|y: int| y > 0).len() + if e > 0 { 1int } else { 0int },
{
    s.lemma_filter_push(e, |y: int| y > 0);  // ◀ R1
    // ? assert(s.push(e).filter(|y: int| y >= 1).len() == s.filter(|y: int| y >= 1).len() + if e > 0 { 1int } else { 0int });
}

// R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT for the rest
// of the body: vstd's facts about to_multiset fire wherever their trigger terms appear. One of
// them: t.push(e).to_multiset() == t.to_multiset().insert(e). (E031 used the same group.)
proof fn r2_multiset_push(s: Seq<int>, a: int)
    ensures
        s.push(a).to_multiset().count(a) == s.to_multiset().count(a) + 1,
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R2
    // ? assert(s.push(a).to_multiset().len() == s.len() + 1);
}

// R3 · `assert(s.drop_last().push(s.last()) =~= s);` changes the CONTEXT: s is now known to BE a
// push, so every fact vstd states for t.push(e) (R1, R2) applies to s itself. The verifier
// does not see that by itself; =~= makes it compare the two sequences element by element.
proof fn r3_rebuild(s: Seq<int>)
    requires
        s.len() > 0,
    ensures
        s.to_multiset() == s.drop_last().to_multiset().insert(s.last()),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // ? assert(s.drop_last().push(s.last()).to_multiset() == s.drop_last().to_multiset().insert(s.last()));
    assert(s.drop_last().push(s.last()) =~= s);  // ◀ R3
}

// R4 · `s.lemma_reverse_to_multiset();` changes the CONTEXT with
// s.reverse().to_multiset() =~= s.to_multiset(): reversing keeps the multiset. It is a method
// too (R1), with no arguments besides s.
proof fn r4_reverse(s: Seq<int>, a: int)
    ensures
        s.reverse().to_multiset().count(a) == s.to_multiset().count(a),
{
    // ? assert(s.reverse().len() == s.len());
    s.lemma_reverse_to_multiset();  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · induction + R1 + R3: the sum of the positive elements is at least the sum of all of them.
//   The call at t = s.drop_last() is the induction hypothesis; lemma_filter_push on t says what
//   the filter of t.push(s.last()) is (R1); the =~= assert makes that s (R3). One more =~=
//   (E078's unfolding) lets total of the pushed filter unfold.
proof fn w1_total_pos(s: Seq<int>)
    ensures
        total(s) <= total(s.filter(|y: int| y > 0)),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        w1_total_pos(t);  // ◀ W1
        t.lemma_filter_push(s.last(), |y: int| y > 0);  // ◀ W1
        assert(t.push(s.last()) =~= s);  // ◀ W1
        assert(t.filter(|y: int| y > 0).push(s.last()).drop_last() =~= t.filter(|y: int| y > 0));  // ◀ W1
    }
}

// W2 · R2 + R4, transport: s.reverse() contains a exactly when s does. No induction on reverse:
//   vstd links contains to the multiset (contains(a) <==> to_multiset().count(a) > 0, in the R2
//   group), and R4 says the two multisets are equal. The last assert names the bridging terms,
//   the two multiset counts, so the contains facts fire on both sides.
proof fn w2_reverse_contains(s: Seq<int>, a: int)
    ensures
        s.reverse().contains(a) <==> s.contains(a),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2
    s.lemma_reverse_to_multiset();  // ◀ W2
    // ? assert(s.reverse().contains(a) <==> s.contains(a));
    assert(s.reverse().to_multiset().count(a) == s.to_multiset().count(a));  // ◀ W2
}

} // verus!
