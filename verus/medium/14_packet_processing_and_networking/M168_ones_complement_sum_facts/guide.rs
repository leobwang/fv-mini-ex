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
        s.last() == 0,
        forall|i: int| 0 <= i < s.len() - 1 ==> s.drop_last()[i] == 0,
    ensures
        forall|i: int| 0 <= i < s.len() ==> s[i] == 0,
{
    assert forall|i: int| 0 <= i < s.len() implies s[i] == 0 by {
        // ? assert(s.drop_last()[i] == s[i]);
        if i < s.len() - 1 {
            assert(s.drop_last()[i] == s[i]);  // ◀ R3
        }
    }
}

// R4 · `s.update(k, v)` and `drop_last` do not commute by themselves. For k < s.len() - 1,
// `assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));` changes the CONTEXT: the
// two sequences are compared element by element, and afterwards nz of one is nz of the other.
// Single entries are known without help: s.update(k, v).last() == s.last().
proof fn r4_update_drop(s: Seq<u8>, k: int, v: u8)
    requires
        0 <= k < s.len() - 1,
    ensures
        nz(s.update(k, v)) == nz(s.drop_last().update(k, v)) + if s.last() != 0 { 1int } else { 0int },
{
    // ? assert(s.update(k, v).last() == s.last());
    assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));  // ◀ R4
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

// R6 · writing entry k twice leaves the second value: `s.update(k, 0).update(k, v)` and
// `s.update(k, v)` have the same entries, but as arguments of a spec fn they are different terms.
// `assert(s.update(k, 0).update(k, v) =~= s.update(k, v));` changes the CONTEXT: the two are equal,
// so nz of one is nz of the other, and so is any lemma's fact about one of them.
proof fn r6_overwrite(s: Seq<u8>, k: int, v: u8)
    requires
        0 <= k < s.len(),
    ensures
        nz(s.update(k, 0).update(k, v)) == nz(s.update(k, v)),
{
    // ? assert(s.update(k, 0).update(k, v)[k] == v);
    assert(s.update(k, 0).update(k, v) =~= s.update(k, v));  // ◀ R6
}

// R7 · a known `F <==> (forall|i| … ==> t[i] == 0)` gives !F only when the verifier sees an index
// j with t[j] != 0, and it does not search for one. `assert(t[j] != 0);` with a concrete j changes
// the CONTEXT: the term t[j] appears, so the forall is refuted at j, and !F follows.
proof fn r7_witness(s: Seq<u8>, k: int, v: u8)
    requires
        0 <= k < s.len(),
        v != 0,
        nz(s.update(k, v)) == 0 <==> (forall|i: int| 0 <= i < s.len() ==> s.update(k, v)[i] == 0),
    ensures
        nz(s.update(k, v)) != 0,
{
    assert(s.update(k, v)[k] != 0);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: nz(s) == s.len() exactly when every entry is nonzero. Induction on s (R1): the
//   recursive call gives both facts for s.drop_last(). The direction "nz is full ==> every entry
//   is nonzero" needs the range (nz of the shorter sequence is at most its length) to see that
//   both parts are full, then an assert forall that links s[i] to s.drop_last()[i] (R3).
proof fn w1_nz_full(s: Seq<u8>)
    ensures
        nz(s) <= s.len(),
        nz(s) == s.len() <==> (forall|i: int| 0 <= i < s.len() ==> s[i] != 0),
    decreases s.len(),
{
    if s.len() > 0 {
        w1_nz_full(s.drop_last());  // ◀ W1
        if nz(s) == s.len() {
            assert forall|i: int| 0 <= i < s.len() implies s[i] != 0 by {
                if i < s.len() - 1 {
                    assert(s.drop_last()[i] == s[i]);  // ◀ W1
                }
            }
        }
    }
}

// W2 · R1 + R4: changing one entry changes nz by at most one. Induction on s, with a case split
//   on where k sits. k is the last index: s.update(k, v) without its last entry is s.drop_last().
//   k is earlier: R4's link, then the recursive call on s.drop_last() at the same k.
proof fn w2_nz_update(s: Seq<u8>, k: int, v: u8)
    requires
        0 <= k < s.len(),
    ensures
        nz(s.update(k, v)) <= nz(s) + 1,
    decreases s.len(),
{
    if k == s.len() - 1 {
        assert(s.update(k, v).drop_last() =~= s.drop_last());  // ◀ W2
    } else {
        assert(s.update(k, v).drop_last() =~= s.drop_last().update(k, v));  // ◀ W2
        w2_nz_update(s.drop_last(), k, v);  // ◀ W2
    }
}

} // verus!
