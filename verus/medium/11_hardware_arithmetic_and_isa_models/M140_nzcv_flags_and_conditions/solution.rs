// M140 | NZCV flags and condition codes | 10-15 min | signed-overflow rule from sign bits, carry from the wrapped sum, wrapping_add/wrapping_sub, bit_vector bridge facts, struct-valued ensures, enum match, Ghost parameters
// GOAL
//   AArch32 flags after ADDS, SUBS and CMP on 32-bit words (Arm ARM, A32; those three instructions
//   only). Condition codes EQ, NE, CS/HS, CC/LO, HI, LS, GE, LT, GT, LE (CS and CC are Arm's other
//   names for HS and LO); MI, PL, VS and VC are left out because each reads one flag as it is, and
//   AL because it reads none. wrap(x) is x mod 2^32 as a u32; signed(x) is the two's-complement
//   value of a u32 x (x if x < 2^31, else x - 2^32); in_i32(x) says -2^31 <= x < 2^31. For ADDS
//   r = wrap(a + b); for SUBS and CMP r = wrap(a - b). The flags: N = r is negative
//   (signed(r) < 0); Z = r is 0; C = the unsigned carry out: a + b >= 2^32 for ADDS, and NOT
//   borrow, a >= b, for SUBS and CMP; V = signed overflow: signed(a) + signed(b) for ADDS, or
//   signed(a) - signed(b) for SUBS and CMP, is not in_i32. adds_flags and subs_flags state that.
//   Implement adds and subs the way the ALU does: from the words a, b and r only, with no wider
//   or signed integer type (BANNED below, along with checked_add, which would hand you C). Then
//   implement cond_passed: it gets only the flags f of CMP a, b (a and b are ghost) and decides a
//   condition code c. holds(c, a, b) says what c means as a comparison of a and b: unsigned for
//   HS, LO, HI, LS, and signed for GE, LT, GT, LE.
// BANNED: i32, i64, i128, u64, u128, checked_add
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Flags {
    n: bool,
    z: bool,
    c: bool,
    v: bool,
}

enum Cond { Eq, Ne, Hs, Lo, Hi, Ls, Ge, Lt, Gt, Le }

spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn in_i32(x: int) -> bool {
    -0x8000_0000 <= x < 0x8000_0000
}

spec fn adds_flags(a: u32, b: u32) -> Flags {
    Flags {
        n: signed(wrap(a + b)) < 0,
        z: wrap(a + b) == 0,
        c: a + b >= 0x1_0000_0000,
        v: !in_i32(signed(a) + signed(b)),
    }
}

spec fn subs_flags(a: u32, b: u32) -> Flags {
    Flags {
        n: signed(wrap(a - b)) < 0,
        z: wrap(a - b) == 0,
        c: a >= b,
        v: !in_i32(signed(a) - signed(b)),
    }
}

spec fn holds(c: Cond, a: u32, b: u32) -> bool {
    match c {
        Cond::Eq => a == b,
        Cond::Ne => a != b,
        Cond::Hs => a >= b,
        Cond::Lo => a < b,
        Cond::Hi => a > b,
        Cond::Ls => a <= b,
        Cond::Ge => signed(a) >= signed(b),
        Cond::Lt => signed(a) < signed(b),
        Cond::Gt => signed(a) > signed(b),
        Cond::Le => signed(a) <= signed(b),
    }
}
// END SPEC

/* SKELETON · adds
  1. Compute r with a wrapping add: there is no overflow goal, and the ordinary solver knows r's
     value, r == wrap(a + b).                                                                  R3
  2. Return a Flags literal. Z is the test r == 0. C, the carry out, must come from r and a (no
     wider type): ask what the wrapped r looks like when a + b reached 2^32.
  3. N and V are tests on signs. A word's sign is its bit 31: whether it is at least
     0x8000_0000. For V, work out which signs of a, b and r mean that signed(a) + signed(b) left
     the i32 range. Try small cases: two large positives, two negatives, one of each.
  4. A sign written as a comparison (`x >= 0x8000_0000u32`) needs nothing more. A bit test, the
     way an emulator writes it (`x >> 31u32 == 1`, or bit 31 of a formula with `^` and `&`),
     needs one bit-vector fact per field that turns the whole test into comparisons.         R1 R2
  Checkpoints. With N as the bit test `r >> 31u32 == 1` but without step 4's fact for it:
  "postcondition not satisfied" on `f == adds_flags(a, b)`, with ✘ on `f.n` in the tree. With V
  as a bit formula but without its fact: the same clause, ✘ on `f.v`. With a V rule that is
  wrong in some case (only "a and b have the same sign", say): the same ✘ on `f.v`, whatever
  facts you add. With the V fact written with sign bits (`a >> 31u32`, …) in place of
  comparisons: the fact verifies, then the same ✘ on `f.v`. With `a + b` in place of the
  wrapping add: "possible arithmetic underflow/overflow".
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn adds(a: u32, b: u32) -> (f: Flags)
    ensures
        f == adds_flags(a, b),
// END SPEC
{
    let r = a.wrapping_add(b);
    proof {
        // WHY: the ordinary solver cannot read `>>`, `^`, `&`. Each fact turns a gate into
        // comparisons, true for every r, which it combines with r == wrap(a + b) by itself.
        // Returning the comparisons themselves would need no facts at all.
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
        assert((((a ^ r) & (b ^ r)) >> 31u32 == 1u32) == ((a >= 0x8000_0000u32) == (b >= 0x8000_0000u32)
            && (r >= 0x8000_0000u32) != (a >= 0x8000_0000u32))) by (bit_vector);
    }
    // WHY: the carry out is set exactly when the sum wrapped, and then r = a + b - 2^32 < a.
    Flags { n: r >> 31u32 == 1, z: r == 0, c: r < a, v: ((a ^ r) & (b ^ r)) >> 31u32 == 1 }
}

/* SKELETON · subs
  The same plan as adds, with a wrapping subtraction (R3). C is NOT borrow: a comparison of a
  and b. For V, work out which signs of a, b and r mean that signed(a) - signed(b) left the i32
  range; it is not ADDS's rule (R1, R2).
  Checkpoints. With ADDS's V rule: "postcondition not satisfied" on `f == subs_flags(a, b)`,
  ✘ on `f.v`. With N as a bit test but without its fact: the same clause, ✘ on `f.n`.
*/
// BEGIN SPEC
fn subs(a: u32, b: u32) -> (f: Flags)
    ensures
        f == subs_flags(a, b),
// END SPEC
{
    let r = a.wrapping_sub(b);
    proof {
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
        assert((((a ^ b) & (a ^ r)) >> 31u32 == 1u32) == ((a >= 0x8000_0000u32) != (b >= 0x8000_0000u32)
            && (r >= 0x8000_0000u32) != (a >= 0x8000_0000u32))) by (bit_vector);
    }
    Flags { n: r >> 31u32 == 1, z: r == 0, c: a >= b, v: ((a ^ b) & (a ^ r)) >> 31u32 == 1 }
}

/* SKELETON · cond_passed
  1. a and b are ghost parameters: the body cannot read them (E040). It reads the fields of *f,
     and the `requires` says what each one means: a fact about a and b.                        R4
  2. match on c, one arm per condition code, each a boolean formula of f's fields. The
     verifier checks each arm knowing its variant (R4), against holds' arm for that variant.
     The unsigned conditions come from C and Z. The signed ones need N and V together: N alone
     is the sign of a wrapped difference, which is wrong exactly when V is set.
  3. Nothing to prove: once every arm is right, the verifier checks the table by itself.
  Checkpoints. With a wrong arm (GE returning `!f.n`, say): "postcondition not satisfied" on
  `r == holds(*c, a, b)`. Do not trust the ✘ marks of the tree to find the arm: test one arm
  at a time on a copy.
*/
// BEGIN SPEC
fn cond_passed(c: &Cond, f: &Flags, Ghost(a): Ghost<u32>, Ghost(b): Ghost<u32>) -> (r: bool)
    requires
        *f == subs_flags(a, b),
    ensures
        r == holds(*c, a, b),
// END SPEC
{
    match c {
        Cond::Eq => f.z,
        Cond::Ne => !f.z,
        Cond::Hs => f.c,
        Cond::Lo => !f.c,
        Cond::Hi => f.c && !f.z,
        Cond::Ls => !f.c || f.z,
        // WHY: N is the sign of the wrapped difference; when V is set that sign is flipped.
        Cond::Ge => f.n == f.v,
        Cond::Lt => f.n != f.v,
        Cond::Gt => !f.z && f.n == f.v,
        Cond::Le => f.z || f.n != f.v,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Z needs no thought. C, N and V are tests on the signs (bit 31) and sizes of a, b and r: find
    the rule on small cases before writing code. A comparison needs no proof; a bit test needs a
    bridge fact (R1, R2). In cond_passed each field of *f is a fact about a and b; the verifier
    checks the match arm by arm (R4).
H2. ADDS carries out exactly when the wrapped r is smaller than a. ADDS overflows when a and b
    have the same sign and r's sign differs from a's; SUBS overflows when a and b have different
    signs and r's sign differs from a's. Conditions: HS is C, HI is C && !Z; GE is N == V (N is
    the true sign unless V); GT adds !Z to GE.
H3. In adds, after `let r = a.wrapping_add(b);`, either return comparisons
        v: (a >= 0x8000_0000) == (b >= 0x8000_0000) && (r >= 0x8000_0000) != (a >= 0x8000_0000)
    or return the gates `n: r >> 31u32 == 1, v: ((a ^ r) & (b ^ r)) >> 31u32 == 1` with
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
    and the same kind of fact equating the V gate with the comparison form above. subs: `!=`
    between the signs of a and b, and the gate `((a ^ b) & (a ^ r)) >> 31u32 == 1`. cond_passed:
    Eq => f.z, Hs => f.c, Hi => f.c && !f.z, Ge => f.n == f.v, Gt => !f.z && f.n == f.v, and the
    negations for Ne, Lo, Ls, Lt, Le.
*/
