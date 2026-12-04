// M140 | NZCV flags and condition codes | 10-15 min | bit_vector bridge facts for frozen gate formulas, signed-overflow rule from sign bits, wrapping_add/wrapping_sub as numbers, struct-valued ensures, enum match, Ghost parameters
// GOAL
//   AArch32 flags after ADDS, SUBS and CMP on 32-bit words (Arm ARM, A32; those three instructions
//   only), and the condition codes EQ, NE, CS/HS, CC/LO, MI, PL, VS, VC, HI, LS, GE, LT, GT, LE
//   (CS and CC are Arm's other names for HS and LO; AL, which reads no flag, is left out).
//   wrap(x) is x mod 2^32 as a u32; signed(x) is the two's-complement value of a u32 x (x if
//   x < 2^31, else x - 2^32); in_i32(x) says -2^31 <= x < 2^31. For ADDS r = wrap(a + b); for
//   SUBS and CMP r = wrap(a - b). The flags: N = r is negative (signed(r) < 0); Z = r is 0;
//   C = the unsigned carry out: a + b >= 2^32 for ADDS, and NOT borrow, a >= b, for SUBS and
//   CMP; V = signed overflow: signed(a) + signed(b) for ADDS, or signed(a) - signed(b) for SUBS
//   and CMP, is not in_i32. adds_flags and subs_flags state that. The bodies of adds and subs
//   are frozen: they compute the flags the way an emulator does, as gate formulas on the 32-bit
//   words a, b and r only (N is bit 31 of r; V is bit 31 of a formula with ^ and &). Their
//   proof blocks are the holes: prove that each gate is the flag the spec asks for. Then
//   implement cond_passed: it gets only the flags f of CMP a, b (a and b are ghost) and decides a
//   condition code c. holds(c, a, b) says what c means: a comparison of a and b (unsigned for
//   HS, LO, HI, LS; signed for GE, LT, GT, LE), the sign of r for MI and PL, and the overflow
//   for VS and VC.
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

enum Cond { Eq, Ne, Hs, Lo, Mi, Pl, Vs, Vc, Hi, Ls, Ge, Lt, Gt, Le }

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
        Cond::Mi => signed(wrap(a - b)) < 0,
        Cond::Pl => signed(wrap(a - b)) >= 0,
        Cond::Vs => !in_i32(signed(a) - signed(b)),
        Cond::Vc => in_i32(signed(a) - signed(b)),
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
  1. The body is frozen. Its wrapping add has no overflow goal, and the ordinary solver knows
     r's value, r == wrap(a + b). Z and C are comparisons of numbers it knows: they need
     nothing. N and V are bit tests, which it cannot read.                                    R3
  2. N: one bit-vector fact that turns the test `r >> 31u32 == 1` into a comparison of r.      R1
  3. V: first work out, on small cases (two large positives, two negatives, one of each), which
     signs of a, b and r mean that signed(a) + signed(b) left the i32 range. Then state one
     bit-vector fact equating the whole gate with that rule, each sign written as a comparison
     (`x >= 0x8000_0000u32`). r may stay a name, since the fact holds for every r.             R2
  Checkpoints. With the proof block empty: "postcondition not satisfied" on
  `f == adds_flags(a, b)`, with ✘ on `f.n` and on `f.v` in the tree. Without step 2: the same
  clause, ✘ on `f.n` only. Without step 3: ✘ on `f.v` only. With a rule in step 3 that is wrong
  in some case (only "a and b have the same sign", say): "bitvector assertion not satisfied" on
  the fact, and the postcondition still fails, ✘ on `f.v`. With the signs written as sign bits (`a >> 31u32`, …) in place of comparisons: the
  fact verifies, then the postcondition fails with ✘ on `f.v`.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn adds(a: u32, b: u32) -> (f: Flags)
    ensures
        f == adds_flags(a, b),
{
    let r = a.wrapping_add(b);
    proof {
    // END SPEC
        // WHY: the ordinary solver cannot read `>>`, `^`, `&`. Each fact turns a gate into
        // comparisons, true for every r, which it combines with r == wrap(a + b) by itself (R3).
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
        // WHY: an addition overflows exactly when a and b have the same sign and r's differs.
        assert((((a ^ r) & (b ^ r)) >> 31u32 == 1u32) == ((a >= 0x8000_0000u32) == (b >= 0x8000_0000u32)
            && (r >= 0x8000_0000u32) != (a >= 0x8000_0000u32))) by (bit_vector);
    // BEGIN SPEC
    }
    Flags { n: r >> 31u32 == 1, z: r == 0, c: r < a, v: ((a ^ r) & (b ^ r)) >> 31u32 == 1 }
}
// END SPEC

/* SKELETON · subs
  The same plan as adds. The body is frozen, with a wrapping subtraction (R3), and C is the
  comparison a >= b. N needs the same fact as in adds (R1). For V, work out which signs of a, b
  and r mean that signed(a) - signed(b) left the i32 range: it is not ADDS's rule. Then one fact
  for the subtraction's gate (R2).
  Checkpoints. With ADDS's rule in the V fact (a and b of the same sign): "bitvector assertion
  not satisfied" on the fact, and "postcondition not satisfied" on `f == subs_flags(a, b)`, ✘ on
  `f.v`. Without the N fact: the same clause, ✘ on `f.n`.
*/
// BEGIN SPEC
fn subs(a: u32, b: u32) -> (f: Flags)
    ensures
        f == subs_flags(a, b),
{
    let r = a.wrapping_sub(b);
    proof {
    // END SPEC
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
        // WHY: a subtraction overflows exactly when a and b have different signs and r's sign
        // differs from a's.
        assert((((a ^ b) & (a ^ r)) >> 31u32 == 1u32) == ((a >= 0x8000_0000u32) != (b >= 0x8000_0000u32)
            && (r >= 0x8000_0000u32) != (a >= 0x8000_0000u32))) by (bit_vector);
    // BEGIN SPEC
    }
    Flags { n: r >> 31u32 == 1, z: r == 0, c: a >= b, v: ((a ^ b) & (a ^ r)) >> 31u32 == 1 }
}
// END SPEC

/* SKELETON · cond_passed
  1. a and b are ghost parameters: the body cannot read them (E040). It reads the fields of *f,
     and the `requires` says what each one means: a fact about a and b.                        R4
  2. match on c, one arm per condition code, each a boolean formula of f's fields. The
     verifier checks each arm knowing its variant (R4), against holds' arm for that variant.
     MI, PL, VS and VC read one flag each. The unsigned conditions come from C and Z. The signed
     ones need N and V together: N alone is the sign of a wrapped difference, which is wrong
     exactly when V is set.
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
        Cond::Mi => f.n,
        Cond::Pl => !f.n,
        Cond::Vs => f.v,
        Cond::Vc => !f.v,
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
H1. N and V are bit tests on the words: each needs one bit-vector fact that turns it into
    comparisons (R1 for N, R2 for V's gate). Find the V rule on small cases before writing its
    fact. Z and C need nothing (R3). In cond_passed each field of *f is a fact about a and b; the
    verifier checks the match arm by arm (R4).
H2. ADDS overflows when a and b have the same sign and r's sign differs from a's; SUBS overflows
    when a and b have different signs and r's sign differs from a's. Conditions: HS is C, HI is
    C && !Z; MI is N, VS is V; GE is N == V (N is the true sign unless V); GT adds !Z to GE.
H3. adds:
        assert((r >> 31u32 == 1u32) == (r >= 0x8000_0000u32)) by (bit_vector);
        assert((((a ^ r) & (b ^ r)) >> 31u32 == 1u32) == ((a >= 0x8000_0000u32) == (b >= 0x8000_0000u32)
            && (r >= 0x8000_0000u32) != (a >= 0x8000_0000u32))) by (bit_vector);
    subs: the same N fact, and for its gate `((a ^ b) & (a ^ r)) >> 31u32 == 1u32` the same form
    with `!=` between the signs of a and b. cond_passed: Eq => f.z, Hs => f.c, Mi => f.n,
    Vs => f.v, Hi => f.c && !f.z, Ge => f.n == f.v, Gt => !f.z && f.n == f.v, and the negations
    for Ne, Lo, Pl, Vc, Ls, Lt, Le.
*/
