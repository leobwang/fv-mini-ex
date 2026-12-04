// M142 | RV32M DIV and REM corner cases | 15-20 min | signed() convention, wrapping_sub as negation, sign/magnitude reduction, u32 / and %, truncating division, lemma_fundamental_div_mod, nonlinear_arith with requires, tuple results
// GOAL
//   RV32M DIV and REM (RISC-V Unprivileged ISA 20191213, chapter 7; the signed DIV and REM only,
//   no DIVU, REMU or MUL*). The dividend a and the divisor b are 32-bit registers (u32).
//   signed(x) is the two's-complement value of a u32 x: x if x < 2^31, else x - 2^32. wrap(x) is
//   x mod 2^32 as a u32. mag(x) is |x|. tdiv(x, y) divides x by y rounding toward zero:
//   mag(x) / mag(y) (int division of two non-negative values), negated when x and y have
//   opposite signs ((x >= 0) != (y > 0)).
//   The ISA's table, with sa = signed(a) and sb = signed(b): b == 0 gives DIV = 0xFFFF_FFFF (-1) and
//   REM = a; the overflow case a == 0x8000_0000 (-2^31), b == 0xFFFF_FFFF (-1) gives DIV = a and
//   REM = 0; otherwise DIV = wrap(tdiv(sa, sb)) and REM = wrap(sa - sb * tdiv(sa, sb)), so the
//   remainder has the sign of the dividend. div_isa and rem_isa state that. A divider produces
//   both results at once (the manual suggests fusing DIV and REM): implement div_rem, which
//   returns the pair (DIV, REM).
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

/* SKELETON · div_rem
  1. The table's two special rows first, b == 0 and then the overflow case, both before any
     division. b == 0 needs an early `return (…, …);` with both results: a divisor not known to
     be nonzero is a "possible division by zero" (R2). For the overflow row only the case split
     matters: the general path computes the same words, but the verifier needs the `if` on that
     case to see it (an early return with the table's values is the plain way to write it).
  2. Signs and magnitudes. a >= 0x8000_0000 says signed(a) < 0. The u32 magnitude of
     signed(a) is a itself when a is non-negative and its wrapping negation when it is
     negative (R1); the same for b. mag(signed(0x8000_0000u32)) is 2^31: it fits a u32 (it
     would not fit an i32).                                                                    R1
  3. Divide the magnitudes with u32 `/` and `%`. The ordinary solver already reads them as the
     int quotient and remainder, which is tdiv's mag(x) / mag(y) (R2).                          R2
  4. Signs back: negate the quotient (a wrapping negation again) when the signs differ; the
     remainder takes the sign of a. The DIV clause now verifies with no proof text.            R1
  5. The REM clause needs two facts, in a `proof { }` block before the return:
       the division identity for the two magnitudes (exec values go in `as int`)             R3
       signed(b) * tdiv(signed(a), signed(b)) in terms of (magnitude of b) * (quotient), one
       nonlinear_arith fact per sign case, with that case's values of signed(b) and of the
       tdiv term as its `requires`. When a and b are both non-negative nothing is needed.      R4
  Checkpoints. Without the b == 0 return: "possible division by zero" on the u32 division.
  Without the overflow-case `if` (the whole branch): "postcondition not satisfied" on the DIV
  clause (the general path computes the same word, but the verifier does not see it). Deleting
  only its `return`, so an empty `if` stays, verifies: the branch alone splits the case for
  the solver. Without the R3 call, or without any one of the R4 facts: "postcondition not
  satisfied" on the REM clause only.
  With a wrong value in a case's `requires` (t equal to the quotient where the signs differ):
  "requires not satisfied" on it, plus "assertion failed" on the fact. With the i32 route,
  `(a as i32) / (b as i32)`: "precondition not satisfied" on the division, since a cast that
  does not fit is unknown outside bit_vector. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn mag(x: int) -> int {
    if x >= 0 { x } else { -x }
}

spec fn tdiv(x: int, y: int) -> int {
    if (x >= 0) == (y > 0) { mag(x) / mag(y) } else { -(mag(x) / mag(y)) }
}

spec fn div_isa(a: u32, b: u32) -> u32 {
    if b == 0 {
        0xFFFF_FFFF
    } else if a == 0x8000_0000 && b == 0xFFFF_FFFF {
        a
    } else {
        wrap(tdiv(signed(a), signed(b)))
    }
}

spec fn rem_isa(a: u32, b: u32) -> u32 {
    if b == 0 {
        a
    } else if a == 0x8000_0000 && b == 0xFFFF_FFFF {
        0
    } else {
        wrap(signed(a) - signed(b) * tdiv(signed(a), signed(b)))
    }
}

fn div_rem(a: u32, b: u32) -> (r: (u32, u32))
    ensures
        r.0 == div_isa(a, b),
        r.1 == rem_isa(a, b),
// END SPEC
{
    if b == 0 {
        return (0xFFFF_FFFF, a);
    }
    if a == 0x8000_0000 && b == 0xFFFF_FFFF {
        return (a, 0);
    }
    let neg_a = a >= 0x8000_0000;
    let neg_b = b >= 0x8000_0000;
    // WHY: the magnitude of -2^31 is 2^31, which a u32 holds and an i32 does not.
    let ma = if neg_a { 0u32.wrapping_sub(a) } else { a };
    let mb = if neg_b { 0u32.wrapping_sub(b) } else { b };
    let q = ma / mb;
    let m = ma % mb;
    proof {
        lemma_fundamental_div_mod(ma as int, mb as int);
        let t = tdiv(signed(a), signed(b));
        // WHY: the ordinary solver does not move a minus sign through a product of two unknowns;
        // nonlinear_arith does, from its own `requires` only.
        if neg_a && neg_b {
            assert(signed(b) * t == -(mb * q)) by (nonlinear_arith)
                requires signed(b) == -mb, t == q;
        } else if neg_a {
            assert(signed(b) * t == -(mb * q)) by (nonlinear_arith)
                requires signed(b) == mb, t == -q;
        } else if neg_b {
            assert(signed(b) * t == mb * q) by (nonlinear_arith)
                requires signed(b) == -mb, t == -q;
        }
    }
    let d = if neg_a != neg_b { 0u32.wrapping_sub(q) } else { q };
    let r = if neg_a { 0u32.wrapping_sub(m) } else { m };
    (d, r)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Special rows first. Then sign and magnitude: u32 magnitudes by a wrapping negation (R1),
    unsigned `/` and `%` (R2), and the signs put back by a wrapping negation. The DIV clause
    needs nothing more. The REM clause needs the division identity (R3) and the sign of a
    product, one case at a time, as in W2 (R4).
H2. With neg_a = a >= 0x8000_0000, ma the magnitude of signed(a) (likewise neg_b, mb), q = ma / mb
    and m = ma % mb: DIV is q, negated when neg_a != neg_b; REM is m, negated when neg_a. Proof:
    the identity at (ma as int, mb as int); then, with t = tdiv(signed(a), signed(b)), split on
    the signs. In each case signed(b) is mb or -mb and t is q or -q.
H3. let ma = if neg_a { 0u32.wrapping_sub(a) } else { a };   (mb likewise)
    let d = if neg_a != neg_b { 0u32.wrapping_sub(q) } else { q };
    let r = if neg_a { 0u32.wrapping_sub(m) } else { m };
    proof: lemma_fundamental_div_mod(ma as int, mb as int); then, for neg_a && neg_b:
        assert(signed(b) * t == -(mb * q)) by (nonlinear_arith) requires signed(b) == -mb, t == q;
    only neg_a: the same fact with requires signed(b) == mb, t == -q; only neg_b:
    signed(b) * t == mb * q with requires signed(b) == -mb, t == -q.
*/
