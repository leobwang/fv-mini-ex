/* Guide for M285 (Quorum intersection).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M285_quorum_intersection/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M285` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no quorums, no node ids).
Assumed: Verus basics (requires/ensures, spec fn, proof fn, nat), recursive proof fns with
`decreases` (M004), `=~=` on sequences (M004), the set basics contains/len/subset_of (E059).
*/
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = the sum of the elements of s. A set has no first or last element, so the definition
// removes an arbitrary one, s.choose().
pub open spec fn total(s: Set<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s.choose() + total(s.remove(s.choose())) }
}

// evens(s), odds(s) = the even and the odd elements of s. s.filter(p) is the set of the elements
// of s that satisfy p.
pub open spec fn evens(s: Set<nat>) -> Set<nat> {
    s.filter(|x: nat| x % 2 == 0)
}

pub open spec fn odds(s: Set<nat>) -> Set<nat> {
    s.filter(|x: nat| x % 2 == 1)
}

// ==== Part R ==================================================================================

// R1 · induction on a Set changes the CONTEXT: s.choose() is some element of s when s.len() != 0,
// s.remove(x) is s without x, one element smaller, and the lemma's call on s.remove(x) gives
// its ensures there (the induction hypothesis). `decreases s.len()` adds to the GOAL LIST that
// the call is on a smaller set.
proof fn r1_induct(s: Set<nat>)
    requires
        !s.contains(0),
    ensures
        total(s) >= s.len(),
    decreases s.len(),
{
    if s.len() != 0 {
        let x = s.choose();
        // ? assert(s.contains(x));
        // ? assert(s.remove(x).len() == s.len() - 1);
        // ? r1_induct(s);
        r1_induct(s.remove(x));  // ◀ R1
    }
}

// R2 · `assert(A =~= B);` on sets changes the CONTEXT: the verifier compares the two sets element
// by element (is x in A exactly when x is in B?), and afterwards A == B, so A.len() == B.len().
// s.insert(x) is the set s with x added (s itself if x is already in s). Its size is known from the
// size of s; the size of a union is not. The assert turns the second kind of set into the first.
proof fn r2_ext(s: Set<nat>, x: nat)
    requires
        !s.contains(x),
    ensures
        s.union(set![x]).len() == s.len() + 1,
{
    // ? assert(s.insert(x).len() == s.len() + 1);
    // ? assert(s.union(set![x]).len() == s.len() + 1);
    // ? assert(s.union(set![x]) == s.insert(x));
    assert(s.union(set![x]) =~= s.insert(x));  // ◀ R2
}

// R3 · `if s.contains(x) { … } else { … }` in a proof changes the CONTEXT: each branch knows its
// case. Use it when a set is one thing in one case and another thing in the other: neither `=~=`
// is true without its case. After the `if`, what both branches gave is known.
proof fn r3_split(s: Set<nat>, x: nat)
    ensures
        s.intersect(set![x]).len() <= 1,
{
    // ? assert(s.intersect(set![x]) =~= set![x]);
    if s.contains(x) {
        assert(s.intersect(set![x]) =~= set![x]);  // ◀ R3
    } else {
        assert(s.intersect(set![x]) =~= Set::empty());  // ◀ R3
    }
}

// R4 · `lemma_len_subset(small, big);` changes the CONTEXT: it needs small.subset_of(big) and gives
// small.len() <= big.len(). The verifier never compares two set sizes by itself.
// Set::range(lo, hi) is the set {lo, …, hi - 1}; its elements and its size are known by default.
proof fn r4_subset(s: Set<nat>, lo: nat, hi: nat)
    requires
        lo <= hi,
        s.subset_of(Set::range(lo, hi)),
    ensures
        s.len() <= hi - lo,
{
    // ? assert(Set::range(lo, hi).len() == hi - lo);
    // ? assert(s.len() <= Set::range(lo, hi).len());
    // ? lemma_len_subset(Set::range(lo, hi), s);
    lemma_len_subset(s, Set::range(lo, hi));  // ◀ R4
}

// R5 · `assert(d.contains(d.choose()));` changes the CONTEXT: from d.len() > 0 it names an element
// of d, and that element proves an `exists`. The verifier does not search for a witness, and it
// does not connect d.choose() to d's definition until d.contains(..) is written down.
// s.difference(t) is the set of the elements of s that are not in t.
proof fn r5_witness(s: Set<nat>, t: Set<nat>)
    requires
        s.difference(t).len() > 0,
    ensures
        exists|x: nat| s.contains(x) && !t.contains(x),
{
    let d = s.difference(t);
    // ? let x = d.choose(); assert(s.contains(x) && !t.contains(x));
    // ? assert(exists|x: nat| d.contains(x));
    assert(d.contains(d.choose()));  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the even and the odd elements of s add up to all of s. Induction on s; in the
// step, x goes back into one of the two sets, and which one depends on x.
proof fn w1_parity(s: Set<nat>)
    ensures
        evens(s).len() + odds(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(evens(s) =~= Set::empty());  // ◀ W1
        assert(odds(s) =~= Set::empty());  // ◀ W1
    } else {
        let x = s.choose();
        let r = s.remove(x);
        w1_parity(r);  // ◀ W1
        if x % 2 == 0 {
            assert(evens(s) =~= evens(r).insert(x));  // ◀ W1
            assert(odds(s) =~= odds(r));  // ◀ W1
        } else {
            assert(evens(s) =~= evens(r));  // ◀ W1
            assert(odds(s) =~= odds(r).insert(x));  // ◀ W1
        }
    }
}

// W2 · W1 + R4 + R5: a pigeonhole. The odd elements fit in lo .. hi - 1 and s has more elements than
// that range, so some element of s is even. First the count (W1), then the bound on one part (R4):
// the other part has a positive size. Then its witness (R5).
proof fn w2_some_even(s: Set<nat>, lo: nat, hi: nat)
    requires
        lo <= hi,
        odds(s).subset_of(Set::range(lo, hi)),
        s.len() > hi - lo,
    ensures
        exists|x: nat| s.contains(x) && x % 2 == 0,
{
    w1_parity(s);  // ◀ W2
    lemma_len_subset(odds(s), Set::range(lo, hi));  // ◀ W2
    // ? assert(evens(s).len() > 0);
    // ? assert(exists|x: nat| s.contains(x) && x % 2 == 0);
    let e = evens(s);
    assert(e.contains(e.choose()));  // ◀ W2
}

} // verus!
