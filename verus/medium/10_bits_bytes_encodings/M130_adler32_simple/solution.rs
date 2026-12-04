// M130 | Adler-32 | 15-20 min | unreduced spec sums, reduced running state (% 65521) in invariants, drop_last unfold of coupled sums, shift-and-or packing by (bit_vector)
// GOAL
//   Adler-32 (RFC 1950 §9, the checksum of zlib streams) of a byte string s with n = s.len().
//   The spec sums are unreduced ints: sum_bytes(s) = s[0] + … + s[n-1]; sum_a(s) = 1 + sum_bytes(s)
//   (A starts at 1); sum_b(s) = sum_a(p) added up over every non-empty prefix p of s (B starts at
//   0). adler32(s) = (sum_b(s) % 65521) * 65536 + sum_a(s) % 65521: both sums mod 65521 (the
//   largest prime below 2^16), B in the high 16 bits. Return adler32(data@) for data of any
//   length. Check value (given, proved): adler32("Wikipedia") == 0x11E60398.
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · adler32_bytes
  1. Two u32 running values, a (start 1) and b (start 0), and one loop: for i in 0..data.len().
     Each pass adds the byte to a, then adds the NEW a to b, reducing both with `% 65521`:
     sum_b of the longer prefix adds sum_a of the longer prefix, not of the shorter one.      R2
  2. Invariants, one per running value (W1 has one; here there are two): a and b are the
     spec sums of the prefix read so far, REDUCED:                                         R1 W1
       a == sum_a(data@.subrange(0, i as int)) % 65521
       b == …  (the same with sum_b)
     The `%` does two jobs. The unreduced sums outgrow a u32, so a and b can only be equal to
     them mod 65521. And a value `% 65521` is below 65521, which keeps a + data[i] and b + a
     from overflowing. The verifier proves (x % 65521 + y) % 65521 == (x + y) % 65521 by
     itself, because the modulus is a literal: no lemma.
  3. In the body, before the updates: unfold the sums one byte on the longer prefix. One =~=
     assert unfolds sum_bytes, sum_a and sum_b together.                                   R2 W1
  4. After the loop: turn data@.subrange(0, data.len() as int) into data@.                 R3 W1
  5. Pack as zlib does: r = (b << 16) | a, then one bit_vector assert r == b * 65536 + a.  R4 W1
     The bit-vector solver sees only the assert's own requires: exactly three, one per line.
       hypothesis              why                                                 entry
       r == (b << 16) | a      the solver does not see the `let`                    R4
       a < 65536               a's bits stay below bit 16, so `|` adds               R4
       b < 65536               b << 16 drops none of b's bits                        R4
     (Returning b * 65536 + a, with no shift, also verifies with no assert: step 5 is the
     price of `<<` and `|`.)
  Checkpoints. Without the R2 step: "invariant not satisfied at end of loop body" on both
  invariants. With b updated before a: the same, on the b invariant only. Without the `% 65521`
  in the invariants: "possible arithmetic underflow/overflow" on both updates (and "requires not
  satisfied" on a < 65536 and b < 65536). Without the R3 step, or without the bit_vector assert:
  "postcondition not satisfied". Without any one of its three requires: "bitvector assertion not
  satisfied".
*/
// BEGIN SPEC
spec fn sum_bytes(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_bytes(s.drop_last()) + s.last() }
}

spec fn sum_a(s: Seq<u8>) -> int {
    1 + sum_bytes(s)
}

spec fn sum_b(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_b(s.drop_last()) + sum_a(s) }
}

spec fn adler32(s: Seq<u8>) -> int {
    (sum_b(s) % 65521) * 65536 + sum_a(s) % 65521
}

proof fn adler32_check_value()
    ensures adler32(seq![0x57u8, 0x69u8, 0x6Bu8, 0x69u8, 0x70u8, 0x65u8, 0x64u8, 0x69u8, 0x61u8]) == 0x11E6_0398,
{
    assert(adler32(seq![0x57u8, 0x69u8, 0x6Bu8, 0x69u8, 0x70u8, 0x65u8, 0x64u8, 0x69u8, 0x61u8]) == 0x11E6_0398) by (compute);
}

fn adler32_bytes(data: &[u8]) -> (r: u32)
    ensures r == adler32(data@),
// END SPEC
{
    let mut a: u32 = 1;
    let mut b: u32 = 0;
    for i in 0..data.len()
        invariant
            a == sum_a(data@.subrange(0, i as int)) % 65521,
            b == sum_b(data@.subrange(0, i as int)) % 65521,
    {
        assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
        a = (a + data[i] as u32) % 65521;
        // WHY: b adds the NEW a: sum_b of the longer prefix adds sum_a of the longer prefix.
        b = (b + a) % 65521;
    }
    assert(data@.subrange(0, data.len() as int) =~= data@);
    let r = (b << 16) | a;
    // WHY: the bit-vector solver sees only these requires, not the `let` or the invariants.
    assert(r == b * 65536 + a) by (bit_vector)
        requires
            r == (b << 16) | a,
            a < 65536,
            b < 65536,
    ;
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep both sums reduced as you go, like W1's c, but two of them: add the byte to a, then the
    new a to b, each `% 65521` (R1). Unfold the sums on the longer prefix (R2), turn the prefix
    into data@ after the loop (R3), and pack with one bit_vector assert (R4).
H2. Invariants: a is sum_a of the prefix read so far mod 65521, and b is sum_b of it mod 65521
    (R1); the bounds a, b < 65521 follow from the `%`. Body: the R2 assert, then
    a = (a + data[i] as u32) % 65521; b = (b + a) % 65521. After the loop: the R3 assert, then
    r = (b << 16) | a and a bit_vector assert r == b * 65536 + a whose requires restate r and
    bound a and b below 65536 (R4).
H3. invariant a == sum_a(data@.subrange(0, i as int)) % 65521,
              b == sum_b(data@.subrange(0, i as int)) % 65521,
    body: assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
          a = (a + data[i] as u32) % 65521;  b = (b + a) % 65521;
*/
