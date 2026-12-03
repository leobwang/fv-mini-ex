/* Guide for E087 (Multiset of a split).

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
  - From a terminal: `tools/check-file verus/easy/E087_multiset_of_a_split/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E087` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a rotation, not a split).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, assert), Seq (s[i], s.len(),
s.subrange(i, j)) and to_multiset with count (E031, E053).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rotate1(s): s with its first element moved to the back (s must be nonempty).
pub open spec fn rotate1(s: Seq<int>) -> Seq<int> {
    s.subrange(1, s.len() as int) + s.subrange(0, 1)
}

// ==== Part R ==================================================================================

// R1 · `assert(t =~= u);` on two sequences changes the CONTEXT: the verifier compares t and u
// element by element (same length, same entry at every position: extensionality), and afterwards
// t == u is known, so any term built from t (here its to_multiset) equals the same term built
// from u. Without it, t and u are two different-looking terms and nothing connects them.
// `a + b` is the concatenation: b's elements after a's, with (a + b).len() == a.len() + b.len().
proof fn r1_glue(s: Seq<int>, i: int, j: int, k: int)
    requires
        0 <= i <= j <= k <= s.len(),
    ensures
        (s.subrange(i, j) + s.subrange(j, k)).to_multiset() == s.subrange(i, k).to_multiset(),
{
    // ? assert(s.subrange(i, j) + s.subrange(j, k) == s.subrange(i, k));
    assert(s.subrange(i, j) + s.subrange(j, k) =~= s.subrange(i, k));  // ◀ R1
}

// R2 · `vstd::seq_lib::lemma_multiset_commutative(a, b);` changes the CONTEXT: it adds
// (a + b).to_multiset() == a.to_multiset().add(b.to_multiset()), for the a and b you pass and
// no others. m.add(n) is the multiset with the copies of both: m.add(n).count(x) ==
// m.count(x) + n.count(x), which the verifier knows by itself. The to_multiset lemma group
// (E031) covers push, remove, insert and update, not +, so this lemma is called by hand.
proof fn r2_concat(a: Seq<int>, b: Seq<int>, x: int)
    ensures
        (a + b).to_multiset().count(x) == a.to_multiset().count(x) + b.to_multiset().count(x),
{
    // ? assert((a + b).to_multiset() == a.to_multiset().add(b.to_multiset())) by { broadcast use vstd::seq_lib::group_to_multiset_ensures; }
    // ? assert(a.to_multiset().add(b.to_multiset()).count(x) == a.to_multiset().count(x) + b.to_multiset().count(x));
    vstd::seq_lib::lemma_multiset_commutative(a, b);  // ◀ R2
    // ? assert((a + b).to_multiset() == (b + a).to_multiset());
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: moving the first element to the back keeps the multiset. R1 writes s as
// front + back; R2 is called once for front + back (that gives s's multiset) and once for
// back + front (that gives rotate1(s)'s); the two adds are equal, since + on counts commutes.
proof fn w1_rotate1(s: Seq<int>)
    requires
        s.len() >= 1,
    ensures
        rotate1(s).to_multiset() == s.to_multiset(),
{
    assert(s =~= s.subrange(0, 1) + s.subrange(1, s.len() as int));  // ◀ W1
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(0, 1), s.subrange(1, s.len() as int));  // ◀ W1
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(1, s.len() as int), s.subrange(0, 1));  // ◀ W1
}

} // verus!
