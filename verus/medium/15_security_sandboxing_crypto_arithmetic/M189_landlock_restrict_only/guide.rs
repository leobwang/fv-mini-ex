/* Guide for M189 (Landlock policies only restrict).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M189_landlock_restrict_only/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M189` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (AND instead of OR, a
threshold instead of a path prefix, sums instead of masks; no rules, layers or paths).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, if/else, Seq and its len, last,
drop_last, push, take, insert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Like most recursive spec fns on sequences, these peel off the LAST element: f(s) is defined
// from f(s.drop_last()) and s.last().
// low_and(s, t): the AND of the entries of s that are below t. With no such entry it is all
// ones, 0xFFFF_FFFF_FFFF_FFFF, the neutral element of AND.
pub open spec fn low_and(s: Seq<u64>, t: u64) -> u64
    decreases s.len(),
{
    if s.len() == 0 {
        0xFFFF_FFFF_FFFF_FFFF
    } else if s.last() < t {
        low_and(s.drop_last(), t) & s.last()
    } else {
        low_and(s.drop_last(), t)
    }
}

// total(s): the sum of the entries of s.
pub open spec fn total(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() }
}

// starts_with(s, t): the bytes t are the first t.len() bytes of s.
pub open spec fn starts_with(s: Seq<u8>, t: Seq<u8>) -> bool {
    t.len() <= s.len() && s.take(t.len() as int) == t
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector)` in a proof fn on plain u64 words changes the GOAL: &, |, ! on
// machine words mean nothing to the default solver, so a plain assert of a bit fact fails even
// when it is true. by (bit_vector) proves F on the 64-bit words themselves, from F and an
// attached `requires` only: the function's own requires are not visible. So a hypothesis goes in
// that attached requires, or on the left of ==>. bit_vector cannot use a call it cannot inline
// (s.len(), or a recursive spec fn such as low_and(s, t)) inside F, so the fact is a lemma on
// plain words, called later at those values.
proof fn r1_and_keeps(a: u64, b: u64, c: u64)
    requires
        a & !b == 0,
    ensures
        (a & c) & !(b & c) == 0,
        (a & c) & !b == 0,
{
    // ? assert((a & c) & !b == 0);
    // ? assert((a & c) & !b == 0) by (bit_vector);
    assert((a & c) & !(b & c) == 0) by (bit_vector) requires a & !b == 0;  // ◀ R1
    assert(a & !b == 0 ==> (a & c) & !b == 0) by (bit_vector);  // ◀ R1
}

// R2 · a recursive call of a proof fn on a shorter sequence (induction) changes the CONTEXT: the
// fn's own ensures, for s.drop_last(), become known. `decreases s.len()` makes each such call a
// termination goal: s.drop_last() is shorter. The spec fn total(s) unfolds one level by itself
// (onto total(s.drop_last()) + s.last()), but nothing is known about total(s.drop_last()) until
// the call.
proof fn r2_total_bound(s: Seq<u32>)
    ensures
        total(s) <= s.len() * 0xFFFF_FFFF,
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(total(s.drop_last()) <= (s.len() - 1) * 0xFFFF_FFFF);
        r2_total_bound(s.drop_last());  // ◀ R2
    }
}

// R3 · `assert(s.take(n) =~= u.take(n));` changes the CONTEXT: a prefix of a prefix is a prefix,
// but the verifier only knows that u's first n entries are t, and must be told that s and u agree
// on their first n entries. =~= compares them entry by entry (s.take(n)[k] == s[k] ==
// u.take(u.len())[k] == u[k] for k < n), and afterwards the two take(n) are equal. take(n) is
// subrange(0, n).
proof fn r3_starts_trans(s: Seq<u8>, u: Seq<u8>, t: Seq<u8>)
    requires
        starts_with(s, u),
        starts_with(u, t),
    ensures
        starts_with(s, t),
{
    // ? assert(s.take(t.len() as int) == t);
    assert(s.take(t.len() as int) =~= u.take(t.len() as int));  // ◀ R3
}

// R4 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. total(s.push(x)) unfolds onto
// total(s.push(x).drop_last()), and the verifier does not see by itself that this sequence is s.
// After the =~= it is s, and total(s) is the term the ensures mentions. The same holds for
// s.insert(i, x).drop_last(): it is s when i == s.len(), and s.drop_last().insert(i, x) when
// i < s.len() (W2).
proof fn r4_total_push(s: Seq<u32>, x: u32)
    ensures
        total(s.push(x)) == total(s) + x,
{
    // ? assert(s.push(x).last() == x);
    assert(s.push(x).drop_last() =~= s);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: the higher the threshold, the more entries are ANDed in, so the fewer bits are
// left: low_and(s, t2) is a subset of low_and(s, t1) (x & !y == 0 says every bit of x is in y).
//   no entries: all ones on both sides, one bit_vector fact;
//   otherwise: the recursive call for s.drop_last() (R2), then R1's lemma at the two shorter
//   values and s.last(): its first ensures when s.last() is ANDed into both, its second when only
//   into the t2 side. The comparison s.last() < t1 needs no help: it is plain arithmetic.
proof fn w1_low_and_shrinks(s: Seq<u64>, t1: u64, t2: u64)
    requires
        t1 <= t2,
    ensures
        low_and(s, t2) & !low_and(s, t1) == 0,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(0xFFFF_FFFF_FFFF_FFFFu64 & !0xFFFF_FFFF_FFFF_FFFFu64 == 0) by (bit_vector);  // ◀ W1
    } else {
        w1_low_and_shrinks(s.drop_last(), t1, t2);  // ◀ W1
        r1_and_keeps(low_and(s.drop_last(), t2), low_and(s.drop_last(), t1), s.last());  // ◀ W1
    }
}

// W2 · R2 + R4 on insert: inserting x at any index i adds x to the total. Case split on where x
// lands: at the end, the insert is a push (R4); before the end, the last entry stays the last
// one, and the recursive call (R2) covers the shorter sequence once R4's =~= says what dropping
// the last entry of the insert gives.
proof fn w2_total_insert(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i <= s.len(),
    ensures
        total(s.insert(i, x)) == total(s) + x,
    decreases s.len(),
{
    if i == s.len() {
        assert(s.insert(i, x).drop_last() =~= s);  // ◀ W2
    } else {
        // ? assert(s.insert(i, x).last() == s.last());
        w2_total_insert(s.drop_last(), i, x);  // ◀ W2
        assert(s.insert(i, x).drop_last() =~= s.drop_last().insert(i, x));  // ◀ W2
    }
}

} // verus!
