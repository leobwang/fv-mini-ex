// E111 | 32-bit Kogge-Stone in one bit_vector call | 2-3 min | by (bit_vector) requires, wires as hypotheses, generate/propagate, wrap(x) for a 32-bit result
// GOAL
//   A Kogge-Stone adder adds two 32-bit words a, b with a parallel-prefix network of 5 levels
//   (log2 32). Bit i of g0 = a & b is 1 when bit i generates a carry; bit i of p0 = a ^ b is 1
//   when it propagates an incoming carry. Level k (k = 0..4) merges each bit's group with the
//   group 2^k bits below it (x << 2^k moves bit i - 2^k to position i; zeros shift in):
//   g(k+1) = gk | (pk & (gk << 2^k)), p(k+1) = pk & (pk << 2^k). Then bit i of g5 is the carry
//   out of bit i, so the sum word is p0 ^ (g5 << 1). Prove it equals wrap(a + b), the low 32 bits
//   of a + b, where wrap(x) = x mod 2^32 as a u32 (the topic's meaning of a 32-bit result). The
//   circuit is ks32's parameter list, one per wire; its requires are the wire equations.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ks32
  1. The ordinary solver knows nothing about &, |, ^, <<, so the whole fact goes to the
     bit-vector solver in one `assert(..) by (bit_vector)` (E029).                               R1
  2. That solver sees only the assert's own `requires`, not ks32's: restate all 11 wire
     equations there. Each is first checked against ks32's requires, so a typo is caught.       R1
  3. Write the asserted fact in the ensures' own terms, with wrap(a + b): `(a + b) as u32` means
     the same inside bit_vector, but outside it the ordinary solver cannot match it to wrap.     R2
  Checkpoints. With no `requires` on the assert, or with one wire left out (p4, say): "bitvector
  assertion not satisfied". With a mistyped wire (`<< 4u32` for `<< 8u32` in g4): "requires not
  satisfied" on that wire, and "bitvector assertion not satisfied". With `(a + b) as u32` for
  wrap(a + b): the assert verifies, then "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

proof fn ks32(a: u32, b: u32, g0: u32, p0: u32, g1: u32, p1: u32, g2: u32, p2: u32,
    g3: u32, p3: u32, g4: u32, p4: u32, g5: u32)
    requires
        g0 == a & b,
        p0 == a ^ b,
        g1 == g0 | (p0 & (g0 << 1u32)),
        p1 == p0 & (p0 << 1u32),
        g2 == g1 | (p1 & (g1 << 2u32)),
        p2 == p1 & (p1 << 2u32),
        g3 == g2 | (p2 & (g2 << 4u32)),
        p3 == p2 & (p2 << 4u32),
        g4 == g3 | (p3 & (g3 << 8u32)),
        p4 == p3 & (p3 << 8u32),
        g5 == g4 | (p4 & (g4 << 16u32)),
    ensures
        p0 ^ (g5 << 1u32) == wrap(a + b),
// END SPEC
{
    // WHY: the bit-vector solver sees only these requires, not ks32's: every wire is restated.
    assert(p0 ^ (g5 << 1u32) == wrap(a + b)) by (bit_vector)
        requires
            g0 == a & b,
            p0 == a ^ b,
            g1 == g0 | (p0 & (g0 << 1u32)),
            p1 == p0 & (p0 << 1u32),
            g2 == g1 | (p1 & (g1 << 2u32)),
            p2 == p1 & (p1 << 2u32),
            g3 == g2 | (p2 & (g2 << 4u32)),
            p3 == p2 & (p2 << 4u32),
            g4 == g3 | (p3 & (g3 << 8u32)),
            p4 == p3 & (p3 << 8u32),
            g5 == g4 | (p4 & (g4 << 16u32));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ks32's requires do not reach the bit-vector solver (R1): what must the assert carry?
H2. One assert by (bit_vector) whose conclusion is the ensures itself, with wrap (R2), and whose
    requires are the 11 wire equations, copied from ks32's requires (R1; W1 does the same with 4).
H3. assert(p0 ^ (g5 << 1u32) == wrap(a + b)) by (bit_vector)
        requires g0 == a & b, p0 == a ^ b, g1 == g0 | (p0 & (g0 << 1u32)), …, g5 == g4 | (p4 & (g4 << 16u32));
*/
