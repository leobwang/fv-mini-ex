/* Guide for H117 (SECDED (72,64) decoder).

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
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H117_secded_72_64/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H117` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no codeword, no syndrome).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, Vec and v@,
recursive spec fns with decreases, assert, proof { } blocks in exec code), u8 and its operator ^.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ones(s): how many bits of a dirty-bit map s are set (a population count).
// xsum(s): the XOR of the bytes of a RAID-5 stripe s, its parity byte.
// Both peel off the LAST element: they are defined from s.drop_last() and s.last().
pub open spec fn ones(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else if s.last() { ones(s.drop_last()) + 1 } else { ones(s.drop_last()) }
}

pub open spec fn xsum(s: Seq<u8>) -> u8
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { xsum(s.drop_last()) ^ s.last() }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold xsum of the prefix one element longer, the verifier needs "that prefix without its last
// element is the shorter prefix". It does not see it alone: `=~=` compares the two sequences
// element by element (extensionality). Its last element, s[k], it knows already.
proof fn r1_prefix(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        xsum(s.subrange(0, k + 1)) == xsum(s.subrange(0, k)) ^ s[k],
{
    // ? assert(s.subrange(0, k + 1).last() == s[k]);
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R1
}

// R2 · an exec loop that folds a Vec keeps "the accumulator is the spec fn of the scanned prefix",
// x == xsum(v@.subrange(0, i as int)), with the `requires` it needs restated (loop isolation). The
// body unfolds the prefix one element (R1, here by calling r1_prefix), and after the loop one
// more `=~=` turns the full prefix into v@.
fn r2_stripe(v: &Vec<u8>) -> (x: u8)
    requires
        v.len() == 16,
    ensures
        x == xsum(v@),
{
    let mut x: u8 = 0;
    for i in 0..16usize
        invariant
            v.len() == 16,  // ◀ R2
            x == xsum(v@.subrange(0, i as int)),  // ◀ R2
    {
        proof {
            r1_prefix(v@, i as int);  // ◀ R2
        }
        x = x ^ v[i];
    }
    assert(v@.subrange(0, 16) =~= v@);  // ◀ R2
    x
}

// R3 · `c: &mut Vec<bool>` with `c.set(j, b)` changes the CONTEXT: afterwards c@ is the old c@
// updated at j. In the ensures, old(c) is c at the call and final(c) at the return. A u64 used as
// an index is cast to usize; inside `if k < 16` the cast keeps the value and the read is in bounds.
fn r3_toggle(c: &mut Vec<bool>, k: u64)
    requires
        old(c).len() == 16,
    ensures
        k < 16 ==> final(c)@ == old(c)@.update(k as int, !old(c)@[k as int]),
        k >= 16 ==> final(c)@ == old(c)@,
{
    // ? let bad = c[k as usize];
    if k < 16 {
        let j = k as usize;
        let b = c[j];
        c.set(j, !b);  // ◀ R3
    }
}

// R4 · `s.update(p, v)` against a last-element spec fn changes the CONTEXT in two cases. If p is
// the last index, dropping the last element removes the change: `s.update(p, v).drop_last() =~=
// s.drop_last()`. Otherwise the change survives in the shorter sequence: `=~= s.drop_last()
// .update(p, v)`. Each is an extensionality assert; the last element itself is known.
proof fn r4_update(s: Seq<bool>, p: int, v: bool)
    requires
        0 <= p < s.len(),
    ensures
        ones(s.update(p, v)) == if p == s.len() - 1 {
            ones(s.drop_last()) + (if v { 1nat } else { 0nat })
        } else {
            ones(s.drop_last().update(p, v)) + (if s.last() { 1nat } else { 0nat })
        },
{
    if p == s.len() - 1 {
        assert(s.update(p, v).drop_last() =~= s.drop_last());  // ◀ R4
    } else {
        // ? assert(s.update(p, v).last() == s.last());
        assert(s.update(p, v).drop_last() =~= s.drop_last().update(p, v));  // ◀ R4
    }
}

// R5 · a recursive call of a proof fn on s.drop_last() changes the CONTEXT: it is the induction
// hypothesis, the lemma's ensures for the shorter sequence. `decreases s.len()` makes the call
// legal (the shorter sequence is smaller). The case s.len() == 0 unfolds by itself.
proof fn r5_bound(s: Seq<bool>)
    ensures
        ones(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r5_bound(s.drop_last());  // ◀ R5
    }
}

// R6 · XOR algebra on values of a recursive spec fn. The ordinary solver does not know what ^
// computes, and the bit-vector solver cannot take a recursive spec fn (xsum). So prove the fact
// by (bit_vector) once, in a proof fn over plain u8 parameters, and call that fn with the spec
// values: the call changes the CONTEXT with the fact at xsum(s).
proof fn xor_cancel(a: u8, x: u8)
    ensures
        (a ^ x) ^ x == a,
{
    assert((a ^ x) ^ x == a) by (bit_vector);  // ◀ R6
}

proof fn r6_cancel(s: Seq<u8>, x: u8)
    ensures
        (xsum(s) ^ x) ^ x == xsum(s),
{
    // ? assert((xsum(s) ^ x) ^ x == xsum(s));
    xor_cancel(xsum(s), x);  // ◀ R6
}

// R7 · `by (bit_vector) requires A` changes the GOAL LIST: A is a goal first, then the bit-vector
// solver proves the fact from A alone; it does not see the fn's `requires`. "Two different
// values XOR to nonzero" needs x != y there. An int in range cast to u8 keeps its value, so
// distinct ints below 256 give distinct u8s with no step.
proof fn xor_ne(x: u8, y: u8)
    requires
        x != y,
    ensures
        x ^ y != 0,
{
    // ? assert(x ^ y != 0) by (bit_vector);
    assert(x ^ y != 0) by (bit_vector) requires x != y;  // ◀ R7
}

proof fn r7_distinct(i: int, j: int)
    requires
        0 <= i < 200,
        0 <= j < 200,
        i != j,
    ensures
        (i as u8) ^ (j as u8) != 0,
{
    // ? assert((i as u8) != (j as u8));
    xor_ne(i as u8, j as u8);  // ◀ R7
}

// ==== Part W ==================================================================================

// More XOR algebra for W1, proved as in R6.
proof fn xor_swap(a: u8, x: u8, y: u8, z: u8)
    ensures
        ((a ^ x) ^ y) ^ z == ((a ^ z) ^ x) ^ y,
{
    assert(((a ^ x) ^ y) ^ z == ((a ^ z) ^ x) ^ y) by (bit_vector);
}

// W1 · R4 + R5 + R6: the RAID-5 small write. Writing v over the byte at p changes the parity by
// the old byte and the new one: xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v. Induction on s
// (R5); in each case the update meets drop_last as in R4; then XOR algebra on the spec values
// (R6): at the last index the old byte cancels, elsewhere the last byte moves past s[p] and v.
proof fn w1_raid_update(s: Seq<u8>, p: int, v: u8)
    requires
        0 <= p < s.len(),
    ensures
        xsum(s.update(p, v)) == xsum(s) ^ s[p] ^ v,
    decreases s.len(),
{
    let d = s.drop_last();
    if p == s.len() - 1 {
        assert(s.update(p, v).drop_last() =~= d);  // ◀ W1
        xor_cancel(xsum(d), s[p]);  // ◀ W1
    } else {
        assert(s.update(p, v).drop_last() =~= d.update(p, v));  // ◀ W1
        w1_raid_update(d, p, v);  // ◀ W1
        xor_swap(xsum(d), s[p], v, s.last());  // ◀ W1
    }
}

} // verus!
