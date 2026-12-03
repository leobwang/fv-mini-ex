/* Guide for M005 (Reverse is an involution).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M005_reverse_involution/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M005` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rev).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, lemma calls),
Seq<int> with len, s[i], push, drop_last, last, and `+` (concatenation).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the elements of s. Like most recursive spec fns on sequences it peels
// off the LAST element: total(s) is defined from total(s.drop_last()).
pub open spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// rot(s) = s with its last element moved to the front (not recursive).
pub open spec fn rot<A>(s: Seq<A>) -> Seq<A> {
    if s.len() == 0 { s } else { seq![s.last()] + s.drop_last() }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on a smaller argument is a proof by INDUCTION. `decreases
// s.len()` adds a termination goal to the GOAL LIST (every recursive call must make s.len()
// smaller), and the call `r1_nonneg(s.drop_last());` adds its ensures at s.drop_last() to the
// CONTEXT: that is the induction hypothesis (the call's requires, at s.drop_last(), become a goal).
// The `if s.len() > 0` is the case split: the empty case is the base, where nothing is called.
proof fn r1_nonneg(s: Seq<int>)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i] >= 0,
    ensures
        total(s) >= 0,
    decreases s.len(),  // ◀ R1
{
    if s.len() > 0 {
        // ? assert(total(s.drop_last()) >= 0);
        // ? r1_nonneg(s);
        r1_nonneg(s.drop_last());  // ◀ R1
        // ? assert(0 <= total(s.drop_last()));
    }
}

// R2 · `seq![a] + u` is u with a in FRONT (`u.push(a)` puts a at the end). A function that peels
// the last element unfolds total(seq![a] + u) to total((seq![a] + u).drop_last()) + u.last(), and
// the verifier does not connect that argument to seq![a] + u.drop_last() by itself.
// `assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());` changes the CONTEXT: Verus
// proves the two sequences equal element by element (same length, same element at every index),
// and afterwards they are equal, so the two total(..) terms are the same term. (Asserting the same
// fact with `==` works here too: an asserted `==` between sequences is also proved element by
// element. Only mentioning seq![a] + u.drop_last() in an assert that does not state this sequence
// equality does not help.)
proof fn r2_front(a: int, u: Seq<int>)
    requires
        u.len() > 0,
    ensures
        total(seq![a] + u) == total(seq![a] + u.drop_last()) + u.last(),
{
    // ? assert((seq![a] + u)[0] == a);
    // ? assert((seq![a] + u).last() == u.last());
    // ? assert(total(seq![a] + u) == total((seq![a] + u).drop_last()) + u.last());
    // ? assert((seq![a] + u).drop_last() == seq![a] + u.drop_last());
    assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());  // ◀ R2
}

// R3 · the empty case of a front-insertion fact. With u empty, seq![a] + u has one element, and
// unfolding total gives total(seq![a].drop_last()) + a. `assert(seq![a].drop_last() =~= u);`
// changes the CONTEXT: that argument is u itself. Each total(..) term unfolds only one level, so
// total(seq![a]) == a is not known by itself; stating the fact with total(u) on both sides avoids
// needing total(u) == 0.
proof fn r3_empty(a: int, u: Seq<int>)
    requires
        u.len() == 0,
    ensures
        total(seq![a] + u) == a + total(u),
{
    // ? assert(total(seq![a]) == a);
    assert(seq![a].drop_last() =~= u);  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a lemma about total of a sequence with a new FIRST element, by induction on
// u.len(). The parameters a and u are free, more general than any one use: that is what lets the
// recursive call work on u.drop_last().
proof fn w1_total_front(a: int, u: Seq<int>)
    ensures
        total(seq![a] + u) == a + total(u),
    decreases u.len(),
{
    if u.len() == 0 {
        assert(seq![a].drop_last() =~= u);  // ◀ W1
    } else {
        w1_total_front(a, u.drop_last());  // ◀ W1
        assert((seq![a] + u).drop_last() =~= seq![a] + u.drop_last());  // ◀ W1
    }
}

// W2 · call a general lemma at the terms an unfolding produces. rot(s) unfolds to
// seq![s.last()] + s.drop_last(): a sequence with a new first element. W1 at a = s.last(),
// u = s.drop_last() says what total does to it; total(s) unfolds to total(s.drop_last()) +
// s.last(), and the two sides meet.
proof fn w2_rot(s: Seq<int>)
    ensures
        total(rot(s)) == total(s),
{
    if s.len() > 0 {
        // ? assert(total(rot(s)) == s.last() + total(s.drop_last()));
        w1_total_front(s.last(), s.drop_last());  // ◀ W2
    }
}

} // verus!
