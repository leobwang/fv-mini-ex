/* Guide for M168 (Why the checksum verifies).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M168_ones_complement_sum_facts/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M168` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a count of nonzero bytes and
residues mod 9: no words, no one's-complement addition, no checksum).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, Seq and its indexing, s.len(),
s.drop_last(), s.last(), s.update(k, v), recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// nz(s) = how many entries of s are nonzero. Like most recursive spec fns on sequences it peels
// off the LAST element: nz(s) is defined from nz(s.drop_last()).
pub open spec fn nz(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { nz(s.drop_last()) + if s.last() != 0 { 1int } else { 0int } }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on `s.drop_last()` is a proof by induction on s. The call
// changes the CONTEXT: the lemma's own `ensures` for the shorter sequence (the induction
// hypothesis) become known, and the verifier unfolds nz(s) one level by itself to connect the
// two. The recursion needs `decreases s.len()` and a guard `if s.len() > 0`; without the call
// the verifier never learns any range of nz, which takes all the levels at once.
proof fn r1_nz_range(s: Seq<u8>)
    ensures
        0 <= nz(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(0 <= nz(s.drop_last()));
        // ? r1_nz_range(s);
        r1_nz_range(s.drop_last());  // ◀ R1
    }
}

// R2 · `%` by a literal changes the CONTEXT: for every x the verifier knows x == 9 * (x / 9) +
// x % 9 and 0 <= x % 9 < 9, so facts about residues combine by linear arithmetic, with no lemma.
// A residue alone does not fix a value; a residue plus a range leaves a few candidates. Here y
// is 0 mod 9 and lies in 0 ..= 9, so it is 0 or 9, and nothing tells the two apart.
proof fn r2_residue(a: int, b: int, y: int)
    requires
        a % 9 == b % 9,  // ◀ R2
        0 <= y <= 9,  // ◀ R2
        y % 9 == (b + 9 - a) % 9,
    ensures
        y == 0 || y == 9,
{
    // ? assert((b + 9 - a) % 9 == 0);
    // ? assert(y == 9);
}

// R3 · `assert forall|i: int| R(i) implies Q(i) by { … }` changes the CONTEXT: it proves Q(i) for
// an arbitrary i with R(i), then the forall is known. A forall about s.drop_last() fires only on
// terms s.drop_last()[i], and the goal mentions s[i]: inside the block, assert the link
// `s.drop_last()[i] == s[i]`, which holds only for i < s.len() - 1 (the last index is handled
// by the fact about s.last()).
proof fn r3_extend(s: Seq<u8>)
    requires
        s.len() > 0,
        s.last() < 10,
        forall|i: int| 0 <= i < s.len() - 1 ==> s.drop_last()[i] < 10,
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] < 10,
{
    assert forall|i: int| 0 <= i < s.len() implies s[i] < 10 by {
        // ? assert(s.drop_last()[i] == s[i]);
        if i < s.len() - 1 {
            assert(s.drop_last()[i] == s[i]);  // ◀ R3
        }
    }
}

// R4 · `update` and `drop_last` do not commute by themselves. For a with at least 2 entries,
// `assert(a.update(0, x).drop_last() =~= a.drop_last().update(0, x));` changes the CONTEXT: the
// two sequences are compared element by element, and afterwards nz of one is nz of the other.
// The same holds at any position j < a.len() - 1. Single entries are known without help:
// a.update(0, x).last() == a.last().
proof fn r4_update_drop(a: Seq<u8>, x: u8)
    requires
        a.len() >= 2,
    ensures
        nz(a.update(0, x)) == nz(a.drop_last().update(0, x)) + if a.last() != 0 { 1int } else { 0int },
{
    // ? assert(a.update(0, x).last() == a.last());
    assert(a.update(0, x).drop_last() =~= a.drop_last().update(0, x));  // ◀ R4
}

// R5 · a lemma call `l(x);` in proof code changes the CONTEXT: l's `ensures`, with its parameter
// replaced by the argument x, are known from that line on. It says nothing about other values:
// call the lemma once for each sequence you need facts about.
proof fn r5_two_calls(s: Seq<u8>, t: Seq<u8>)
    ensures
        nz(s) + nz(t) <= s.len() + t.len(),
{
    r1_nz_range(s);  // ◀ R5
    r1_nz_range(t);  // ◀ R5
}

// R6 · writing entry j twice leaves the second value: `a.update(j, x).update(j, y)` and
// `a.update(j, y)` have the same entries, but as arguments of a spec fn they are different terms.
// `assert(a.update(j, x).update(j, y) =~= a.update(j, y));` changes the CONTEXT: the two are equal,
// so nz of one is nz of the other, and so is any lemma's fact about one of them.
proof fn r6_overwrite(a: Seq<u8>, j: int, x: u8, y: u8)
    requires
        0 <= j < a.len(),
    ensures
        nz(a.update(j, x).update(j, y)) == nz(a.update(j, y)),
{
    // ? assert(a.update(j, x).update(j, y)[j] == y);
    assert(a.update(j, x).update(j, y) =~= a.update(j, y));  // ◀ R6
}

// R7 · a known `F <==> (forall|i| … ==> b[i] == 0)` gives !F only when the verifier sees an index
// j with b[j] != 0, and it does not search for one. `assert(b[j] != 0);` with a concrete j changes
// the CONTEXT: the term b[j] appears, so the forall is refuted at j, and !F follows.
proof fn r7_witness(a: Seq<u8>, j: int, x: u8)
    requires
        0 <= j < a.len(),
        x != 0,
        nz(a.update(j, x)) == 0 <==> (forall|i: int| 0 <= i < a.len() ==> a.update(j, x)[i] == 0),
    ensures
        nz(a.update(j, x)) != 0,
{
    assert(a.update(j, x)[j] != 0);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R3, with a `requires`: if nz(s) == s.len(), every entry is nonzero. Induction on s
//   (R1), but the recursive call now has a precondition to meet: nz(s.drop_last()) is full too.
//   That needs R1's range lemma on s.drop_last() (its count is at most its length, so both parts
//   of nz(s) are full). Then R3 moves the induction hypothesis from s.drop_last() to s.
proof fn w1_nz_full(s: Seq<u8>)
    requires
        nz(s) == s.len(),
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] != 0,
    decreases s.len(),
{
    if s.len() > 0 {
        r1_nz_range(s.drop_last());  // ◀ W1
        w1_nz_full(s.drop_last());  // ◀ W1
        assert forall|i: int| 0 <= i < s.len() implies s[i] != 0 by {
            if i < s.len() - 1 {
                assert(s.drop_last()[i] == s[i]);  // ◀ W1
            }
        }
    }
}

// W2 · R1 + R4, on `+` instead of `update`: nz(a + b) == nz(a) + nz(b), by induction on b, the
//   sequence whose last entry is peeled off. (a + b).drop_last() and a + b.drop_last() have the
//   same entries but are different terms, so link them with `=~=` (the move of R4), then call the
//   lemma on b.drop_last(). The empty case needs nothing.
proof fn w2_nz_concat(a: Seq<u8>, b: Seq<u8>)
    ensures
        nz(a + b) == nz(a) + nz(b),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());  // ◀ W2
        w2_nz_concat(a, b.drop_last());  // ◀ W2
    }
}

} // verus!
