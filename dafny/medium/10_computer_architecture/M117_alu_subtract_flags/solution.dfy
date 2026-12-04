// M117 | ALU subtract flags and signed branches | 10-15 min | bv8 xor/and/shift, unsigned vs signed order, signed overflow, method call contract, match on datatype, ghost function
// GOAL
//   An 8-bit ALU subtracts the way ARM's SUBS does (CMP a, b computes the same a - b but keeps
//   only the flags): s = a - b on bv8 (8-bit bitvectors; arithmetic wraps around mod 256) and four
//   flags: N (bit 7 of s, the sign bit, is 1), Z (s is 0), C (carry = NO borrow: a >= b as
//   unsigned numbers; `x as int` is x's unsigned value 0..255) and V (signed overflow). Signed(x)
//   is x's two's-complement value: x as int, minus 256 when bit 7 is 1. V is pinned by the test
//   of BLT, ARM's signed "branch if less than": N != V exactly when Signed(a) < Signed(b).
//   Implement SubFlags with bit operations. Then implement Taken, which decides ten ARM condition
//   codes from the flags alone; Holds says what each means (EQ NE: equal, not equal; LT GE GT LE:
//   signed <, >=, >, <=; LO HS HI LS: unsigned <, >=, >, <=). The frozen CompareAndBranch runs
//   SubFlags, then Taken, and must establish Holds. Signed and Holds are ghost (code cannot call
//   them), and `as` is banned outside the spec: no conversion to int, so the flags come from the
//   bits, as in the hardware. {:isolate_assertions} makes Dafny prove, and report, each ensures
//   of SubFlags on its own.
// BANNED: as
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the function below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
ghost function Signed(x: bv8): int { if x < 0x80 then x as int else x as int - 256 }

datatype Flags = Flags(n: bool, z: bool, c: bool, v: bool)
// END SPEC

/* SKELETON · SubFlags
  1. s is the wrapped difference a - b. On bv8 it never fails; it wraps around.               R1
  2. N is bit 7 of s: shift it down to bit 0 and compare with 1. Z: compare s with 0.          R2
  3. C: `>=` on two bv8 values compares their unsigned values, which is exactly what
     a as int >= b as int says. (C is "no borrow": R1's requires is the no-borrow case.)       R1, R3
  4. V. When a - b fits in -128..127 (no signed overflow), the sign bit N of s is exactly
     Signed(a) < Signed(b), so V must be 0. When it overflows, N is wrong, so V must be 1.
     Overflow needs operands of different signs (R4 is the + version), and then it shows as
     an s whose sign differs from a's. Write that test with ^ (the bits where two values
     differ), & and >> 7. W1 does the same for +.                                             R2, R4, W1
  5. Pack the four flags into f with the Flags constructor.
  Checkpoints. V always false, or W1's test for + used here: one error, "a postcondition could not
  be proved on this return path", at ensures (f.n != f.v) == (Signed(a) < Signed(b)). C written as
  a borrow (a < b): the same error at ensures f.c == (a as int >= b as int). V computed with
  Signed: rejected before verification, "ghost variables such as v are allowed only in
  specification contexts". Any `as` in your code: ./check reports "banned for this problem: as".
*/

// BEGIN SPEC
method {:isolate_assertions} SubFlags(a: bv8, b: bv8) returns (s: bv8, f: Flags)
  ensures s == a - b
  ensures f.n == (s >> 7 == 1)
  ensures f.z == (s == 0)
  ensures f.c == (a as int >= b as int)
  ensures (f.n != f.v) == (Signed(a) < Signed(b))
// END SPEC
{
  s := a - b;
  // WHY: signed overflow needs a and b of different signs, and then flips the sign of s against a's.
  var v := ((a ^ b) & (a ^ s)) >> 7 == 1;
  f := Flags(s >> 7 == 1, s == 0, a >= b, v);
}

/* SKELETON · Taken
  1. Taken sees only the flags. CompareAndBranch calls SubFlags, and a method call gives the
     caller only the callee's ensures, never its body: Taken must be right for every Flags
     value those ensures allow.                                                               R5
  2. One match arm per condition. EQ, NE: Z. LO, HS: C. LT, GE: N and V, read off the last
     ensures of SubFlags.                                                                     W2
  3. GT, LE, HI and LS also need Z: "greater" is "greater or equal, and not equal", like W2's
     Pos, which needs both N and Z.                                                           W2
  Checkpoints. Taken still false: one error, "a postcondition could not be proved on this return
  path", at ensures taken == Holds(cc, a, b) of CompareAndBranch. GT written as N == V alone (no
  Z): the same error. The error does not say which arm is wrong; cheatsheet.md (Traps) shows how
  to test one condition at a time.
*/

// BEGIN SPEC
datatype Cond = EQ | NE | LT | GE | GT | LE | LO | HS | HI | LS

ghost predicate Holds(cc: Cond, a: bv8, b: bv8) {
  match cc
  case EQ => a == b
  case NE => a != b
  case LT => Signed(a) < Signed(b)
  case GE => Signed(a) >= Signed(b)
  case GT => Signed(a) > Signed(b)
  case LE => Signed(a) <= Signed(b)
  case LO => a as int < b as int
  case HS => a as int >= b as int
  case HI => a as int > b as int
  case LS => a as int <= b as int
}

function Taken(cc: Cond, f: Flags): bool
// END SPEC
{
  match cc
  case EQ => f.z
  case NE => !f.z
  case LT => f.n != f.v
  case GE => f.n == f.v
  case GT => !f.z && f.n == f.v
  case LE => f.z || f.n != f.v
  case LO => !f.c
  case HS => f.c
  case HI => f.c && !f.z
  case LS => !f.c || f.z
}

// BEGIN SPEC
method CompareAndBranch(cc: Cond, a: bv8, b: bv8) returns (taken: bool)
  ensures taken == Holds(cc, a, b)
{
  var s, f := SubFlags(a, b);
  taken := Taken(cc, f);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. N, Z and C are one comparison each on bv8 (R1–R3). For V, ask when a - b can leave the range
    -128..127 of Signed, and what bit 7 of s looks like then (R4, W1). For Taken, which flag
    tells "equal" (W2)?
H2. V is 1 exactly when a and b have different sign bits AND s's sign bit differs from a's: the
    subtraction version of W1's rule. Taken: LT is N != V (SubFlags's last ensures); GT and HI
    are "GE and not equal" and "HS and not equal", as W2's Pos is "not negative and not zero".
H3. var v := ((a ^ b) & (a ^ s)) >> 7 == 1;   f := Flags(s >> 7 == 1, s == 0, a >= b, v);
    (Also correct, but no overflow test: v := ((a ^ 0x80) < (b ^ 0x80)) != (s >> 7 == 1);
    signed order is unsigned order after flipping bit 7.)
    Taken: GT => !f.z && f.n == f.v   LE => f.z || f.n != f.v   HI => f.c && !f.z   LS => !f.c || f.z
*/
