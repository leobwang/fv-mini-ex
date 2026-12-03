// M026 | Division by a constant via multiply and shift | 15-20 min | pow2 and lemma_pow2_adds, variable shift as division (lemma_u64_shr_is_div), div-mod converse, nonlinear_arith, Ghost divisor
// GOAL
//   Compilers turn a / b for a constant b > 0 into a multiply and a shift: for a 32-bit a they
//   emit (a * c) >> (32 + s), with a magic multiplier c and a shift s (Granlund–Montgomery 1994,
//   round-up method, magic c < 2^32 only). x >> k is x / 2^k rounded down; pow2(k) is 2^k (vstd,
//   on nat). magic_ok(b, c, s) says that c is 2^(32+s) / b rounded up closely enough: the excess
//   e = c * b - 2^(32+s) satisfies 0 <= e <= 2^s, with 0 < c < 2^32 and s < 32.
//   lemma_magic: prove that then a / b == (a * c) / 2^(32+s) for every 0 <= a < 2^32.
//   div_magic: compute a / b for a: u32. b is a Ghost parameter that only the proof sees, so the
//   code must multiply and shift, and no step may overflow. magic_constants: prove that the
//   constants compilers emit for / 10 (c = 0xCCCC_CCCD, s = 3) and / 3 (c = 0xAAAA_AAAB, s = 1)
//   satisfy magic_ok. Banned: the `nonlinear` attribute, which turns on nonlinear reasoning for a
//   whole function; the products are the lesson.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_adds, lemma2_to64};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::bits::lemma_u64_shr_is_div;

verus! {

// BEGIN SPEC
spec fn magic_ok(b: int, c: int, s: nat) -> bool {
    &&& b > 0
    &&& 0 < c < 0x1_0000_0000
    &&& s < 32
    &&& 0 <= c * b - pow2(32 + s) <= pow2(s)
}
// END SPEC

/* SKELETON · lemma_magic
  The idea: c is 2^(32+s) / b rounded up by the excess e, so a * c is (a / b) * 2^(32+s) plus a
  remainder that stays below one 2^(32+s). Dividing by 2^(32+s) gives back a / b.
  Name n = pow2(32 + s) as int and e = c * b - n with `let` (proof code may use int).
  1. Make n a product with a literal: lemma2_to64(); lemma_pow2_adds(32, s);
     together they give n == 0x1_0000_0000 * pow2(s).                                         R1
  2. Split a by b: let q = a / b; let m = a % b; and lemma_fundamental_div_mod(a, b) gives
     a == b * q + m (M021).                                                                    W1
  3. The error term a * e is below one n:
       assert(0 <= a * e < n) by (nonlinear_arith)
           requires 0 <= e <= pow2(s), 0 <= a < 0x1_0000_0000, n == 0x1_0000_0000 * pow2(s), n > 0;
     The block sees only this list, not the `let`s, so e's bound is stated with e itself.      R2
  4. The remainder of a * c by n lies in [0, n), because b * (a * c - q * n) == m * n + a * e:
       assert(0 <= a * c - q * n < n) by (nonlinear_arith)
           requires a == b * q + m, e == c * b - n, 0 <= m < b, 0 <= a * e < n;               R2
  5. Name the quotient: lemma_fundamental_div_mod_converse(a * c, n, q, a * c - q * n);       R3
  Checkpoints. Without step 1 (either call): "requires not satisfied" on n == 0x1_0000_0000 *
  pow2(s) and on n > 0 in step 3's list. Without step 2's lemma call: "requires not satisfied"
  on a == b * q + m in step 4's list. Without step 3: "requires not satisfied" on 0 <= a * e < n
  in step 4's list. Without step 4: "precondition not satisfied" on the converse call. Without
  step 5: "postcondition not satisfied" on a / b == (a * c) / (pow2(32 + s) as int). Step 3
  with magic_ok(b, c, s), e == c * b - n in place of 0 <= e <= pow2(s): "assertion failed" on
  that assert, since the block does not know n == pow2(32 + s) (listing it too verifies).
*/
// BEGIN SPEC
proof fn lemma_magic(a: int, b: int, c: int, s: nat)
    requires
        magic_ok(b, c, s),
        0 <= a < 0x1_0000_0000,
    ensures
        a / b == (a * c) / (pow2(32 + s) as int),
// END SPEC
{
    let n = pow2(32 + s) as int;
    let e = c * b - n;
    lemma2_to64();
    lemma_pow2_adds(32, s);
    let q = a / b;
    let m = a % b;
    lemma_fundamental_div_mod(a, b);
    // WHY: the block sees only its list, not `let n`: e's bound is stated with e, not via magic_ok
    assert(0 <= a * e < n) by (nonlinear_arith)
        requires 0 <= e <= pow2(s), 0 <= a < 0x1_0000_0000, n == 0x1_0000_0000 * pow2(s), n > 0;
    assert(0 <= a * c - q * n < n) by (nonlinear_arith)
        requires a == b * q + m, e == c * b - n, 0 <= m < b, 0 <= a * e < n;
    lemma_fundamental_div_mod_converse(a * c, n, q, a * c - q * n);
}

/* SKELETON · div_magic
  magic_ok is not recursive, so its parts (0 < c < 0x1_0000_0000, s < 32, …) are known in the
  body with no step.
  1. Bound the product before the exec multiply:
       assert(a * c <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires c <= 0xFFFF_FFFF;
     (a's bound is its type u32; c is a u64, so its bound is listed.)                          R4
  2. let p = (a as u64) * c; let k = 32 + s; (no overflow: s < 32).
  3. In a proof { } block: lemma_u64_shr_is_div(p, k) gives p >> k == p / pow2(k), and
     lemma_magic(a as int, b, c as int, s as nat) turns that into a / b.                       R5
  4. Return (p >> k) as u32. The cast keeps the value: a / b <= a < 2^32 is known by itself.
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on (a as u64) * c.
  Without the lemma_u64_shr_is_div call, or without the lemma_magic call: "postcondition not
  satisfied" on r == (a as int) / b. The naive body (((a as u64) * c) >> (32 + s)) as u32:
  "possible arithmetic underflow/overflow" on (a as u64) * c and "postcondition not satisfied".
  The body a / b does not compile: "cannot divide `u32` by `vstd::prelude::int`".
*/
// BEGIN SPEC
fn div_magic(a: u32, c: u64, s: u64, Ghost(b): Ghost<int>) -> (r: u32)
    requires
        magic_ok(b, c as int, s as nat),
    ensures
        r == (a as int) / b,
// END SPEC
{
    // WHY: Verus does not multiply the bounds a < 2^32 and c < 2^32 by itself
    assert(a * c <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith)
        requires c <= 0xFFFF_FFFF;
    let p = (a as u64) * c;
    let k = 32 + s;
    proof {
        lemma_u64_shr_is_div(p, k);
        lemma_magic(a as int, b, c as int, s as nat);
    }
    (p >> k) as u32
}

/* SKELETON · magic_constants
  magic_ok unfolds by itself; what is missing is the value of pow2 at 35, 33, 3 and 1.
  1. lemma2_to64(); gives pow2(3) and pow2(1), but nothing from pow2(33) to pow2(63).          R1
  2. lemma_pow2_adds(32, 3); and lemma_pow2_adds(32, 1); give pow2(35) and pow2(33) as
     products with pow2(32): the same split as step 1 of lemma_magic. (vstd's
     lemma2_to64_rest() would also give them as literals; see W3.)                             W3
  Checkpoints. With an empty body, or without step 1: "postcondition not satisfied" on both
  ensures. Without lemma_pow2_adds(32, 3): "postcondition not satisfied" on
  magic_ok(10, 0xCCCC_CCCD, 3) only. assert(magic_ok(10, 0xCCCC_CCCD, 3)) by (compute): "assertion
  failed", since compute stops at vstd's opaque pow ("simplified to … pow(2, 35) …").
*/
// BEGIN SPEC
proof fn magic_constants()
    ensures
        magic_ok(10, 0xCCCC_CCCD, 3),
        magic_ok(3, 0xAAAA_AAAB, 1),
// END SPEC
{
    lemma2_to64();
    // WHY: lemma2_to64 stops at pow2(32); pow2(35) and pow2(33) come from pow2(32) * pow2(s)
    lemma_pow2_adds(32, 3);
    lemma_pow2_adds(32, 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_magic is division with remainder twice: split a by b (lemma_fundamental_div_mod, as in
    W1), then show that the same q is the quotient of a * c by n = pow2(32 + s) with the converse
    (R3). Every product needs nonlinear_arith (R2), and pow2(32 + s) needs R1. div_magic is W2
    with a variable shift and lemma_magic at the end. magic_constants is W3, twice.
H2. lemma_magic: with e = c * b - n, bound the error a * e below n first (a < 2^32, e <= pow2(s),
    n == 2^32 * pow2(s)); then a * c - q * n lies in [0, n), since b times it is m * n + a * e.
    div_magic: bound a * c (R4), multiply in u64, shift by k = 32 + s, and in a proof block call
    lemma_u64_shr_is_div(p, k) (R5) and lemma_magic. magic_constants: split 35 and 33 at 32.
H3. lemma_magic:
      let n = pow2(32 + s) as int; let e = c * b - n;
      lemma2_to64(); lemma_pow2_adds(32, s);
      let q = a / b; let m = a % b; lemma_fundamental_div_mod(a, b);
      assert(0 <= a * e < n) by (nonlinear_arith)
          requires 0 <= e <= pow2(s), 0 <= a < 0x1_0000_0000, n == 0x1_0000_0000 * pow2(s), n > 0;
      assert(0 <= a * c - q * n < n) by (nonlinear_arith)
          requires a == b * q + m, e == c * b - n, 0 <= m < b, 0 <= a * e < n;
      lemma_fundamental_div_mod_converse(a * c, n, q, a * c - q * n);
    div_magic: after the R4 bound, let p = (a as u64) * c; let k = 32 + s;
      proof { lemma_u64_shr_is_div(p, k); lemma_magic(a as int, b, c as int, s as nat); }
      (p >> k) as u32
    magic_constants: lemma2_to64(); lemma_pow2_adds(32, 3); lemma_pow2_adds(32, 1);
*/
