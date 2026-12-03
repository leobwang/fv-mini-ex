// H012 | Inverse mod 2^32 by Newton–Hensel lifting | 1-1.5 h | wrapping_mul/wrapping_sub as exact mod values, Hensel lifting lemma, vstd div_mod lemmas, bit_vector base case, Ghost<int> step bound
// GOAL
//   An odd n: u32 has an inverse modulo 2^32 (0x1_0000_0000): exactly one r < 2^32 with
//   n * r % 2^32 == 1, the product taken over unbounded int. inv_mod_2_32 returns it.
//   mont_neg_inv returns N' = -n^(-1) mod 2^32, the constant that Montgomery's REDC uses (H013):
//   n * r % 2^32 == 2^32 - 1. The intended code is Newton–Hensel lifting. Write "a == b mod m" for
//   a % m == b % m. If n * x == 1 mod pk, then x' = x * (2 - n * x) gives n * x' == 1 mod pk * pk,
//   so each step doubles the number of correct low bits. x0 = n is already right mod 4 (an odd
//   square is 1 mod 4), and four steps go 4 -> 16 -> 256 -> 2^16 -> 2^32. The code uses only u32
//   wrapping_mul and wrapping_sub, whose specs are the exact int results reduced mod 2^32.
//   Banned: the `nonlinear` attribute, which turns on nonlinear reasoning for a whole function.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used. The first
//   also plans the five milestones above it, where one Newton step is built and proved.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_mod_mod;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;
use vstd::arithmetic::div_mod::lemma_small_mod;

verus! {

// MILESTONE (optional: change or delete)
// The base case: x0 = n is n's inverse modulo 4.
proof fn lemma_odd_square(n: u32)
    requires
        n % 2 == 1,
    ensures
        (n * n) % 4 == 1,
{
    assert((n * n) % 4 == 1) by (bit_vector) requires n % 2 == 1;
}

// MILESTONE (optional: change or delete)
// Hensel lifting over int: if p == 1 mod pk, then p * (2 - p) == 1 mod pk * pk.
proof fn lemma_hensel(p: int, pk: int)
    requires
        pk > 1,
        p % pk == 1,
    ensures
        (p * (2 - p)) % (pk * pk) == 1,
{
    let k = p / pk;
    lemma_fundamental_div_mod(p, pk);
    // WHY: (1 + pk * k) * (1 - pk * k) == 1 - (pk * pk) * (k * k): the error term is squared.
    assert(p * (2 - p) == (pk * pk) * (-(k * k)) + 1) by (nonlinear_arith) requires p == pk * k + 1;
    assert(pk * pk > 1) by (nonlinear_arith) requires pk > 1;
    lemma_mod_multiples_vanish(-(k * k), 1, pk * pk);
    lemma_small_mod(1, (pk * pk) as nat);
}

// MILESTONE (optional: change or delete)
// The three wrapping results of one step compute p * (2 - p) modulo 2^32, with p = n * x.
proof fn lemma_wrapped_step(n: int, x: int, nx: int, s: int, x2: int)
    requires
        nx == (n * x) % 0x1_0000_0000,
        s == (2 - nx) % 0x1_0000_0000,
        x2 == (x * s) % 0x1_0000_0000,
    ensures
        (n * x2) % 0x1_0000_0000 == ((n * x) * (2 - n * x)) % 0x1_0000_0000,
{
    lemma_mul_mod_noop_right(n, x * s, 0x1_0000_0000);
    assert(n * (x * s) == (n * x) * s) by (nonlinear_arith);
    // WHY: s's inner `% 2^32` (on n * x) drops by itself, since the modulus is a literal.
    lemma_mul_mod_noop_right(n * x, 2 - n * x, 0x1_0000_0000);
}

// MILESTONE (optional: change or delete)
// Reducing modulo 2^32 first loses nothing modulo a divisor t of 2^32.
proof fn lemma_mod_down(v: int, t: int)
    requires
        t > 0,
        0x1_0000_0000int % t == 0,
    ensures
        (v % 0x1_0000_0000) % t == v % t,
{
    lemma_fundamental_div_mod(0x1_0000_0000, t);
    lemma_mod_mod(v, t, 0x1_0000_0000int / t);
}

// MILESTONE (optional: change or delete)
// One Newton step: n * x == 1 mod pk gives n * x2 == 1 mod pk * pk (pk * pk must divide 2^32).
fn newton_step(n: u32, x: u32, Ghost(pk): Ghost<int>) -> (x2: u32)
    requires
        pk > 1,
        0x1_0000_0000int % (pk * pk) == 0,
        (n * x) % pk == 1,
    ensures
        (n * x2) % (pk * pk) == 1,
{
    let nx = n.wrapping_mul(x);
    let s = 2u32.wrapping_sub(nx);
    let x2 = x.wrapping_mul(s);
    proof {
        lemma_hensel(n * x, pk);
        lemma_wrapped_step(n as int, x as int, nx as int, s as int, x2 as int);
        lemma_mod_down(n * x2, pk * pk);
        lemma_mod_down((n * x) * (2 - n * x), pk * pk);
    }
    x2
}

/* SKELETON · inv_mod_2_32
  Milestones first (above), then this function. Write p for n * x and M for 0x1_0000_0000.
  1. lemma_odd_square: one bit_vector assert, from n odd to n * n == 1 mod 4:                    R2
       assert((n * n) % 4 == 1) by (bit_vector) requires n % 2 == 1;
  2. lemma_hensel: name the quotient k = p / pk and make p == pk * k + 1 known (R3). Multiply
     p * (2 - p) out as a multiple of pk * pk plus 1, where MULT is an int expression in k that
     you work out from p == pk * k + 1. The form:                                                R3
       assert(p * (2 - p) == (pk * pk) * (MULT) + 1) by (nonlinear_arith)
           requires p == pk * k + 1;
     Then let the multiple of pk * pk vanish and reduce the 1 that is left (R4). Both lemmas
     need a positive modulus, and the second needs 1 < pk * pk:                                  R4
       assert(pk * pk > 1) by (nonlinear_arith) requires pk > 1;
  3. lemma_wrapped_step: each requires is one wrapping result (R1). Start from n * x2. Replace
     x2 by the unreduced x * s, regroup, then replace s by its unreduced value. Each replacement
     is one lemma_mul_mod_noop_right call whose product is the term in front of you (R5). The
     regroup between them:                                                                    R5 R3
       assert(n * (x * s) == (n * x) * s) by (nonlinear_arith);
     The % M on n * x inside s needs no lemma, because the modulus is a literal (R1).
  4. lemma_mod_down: make M the product of t and a second factor (W3), then use lemma_mod_mod
     on that product.                                                                            R6
  5. newton_step: three wrapping calls compute nx = n * x, s = 2 - nx and x2 = x * s (R1). In a
     proof block, combine the milestones: lemma_hensel gives p * (2 - p) == 1 mod pk * pk, and
     lemma_wrapped_step gives n * x2 == p * (2 - p) mod M. lemma_mod_down brings each side of
     that equation from modulus M to pk * pk. Work out the arguments of each call.            R1 R6
  6. This function: the base case (step 1), then four newton_step calls starting from x = n,
     one per step of the GOAL's schedule (Ghost(pk) is the modulus already reached). Each call's
     ensures is the next call's requires. The last call's modulus pk * pk must be M.             R7
  Checkpoints. Fix the clause under `failed this postcondition`, not every ✘ in the tree.
  Without step 6's lemma_odd_square call: "precondition not satisfied" at the first
  newton_step call, on its `requires (n * x) % pk == 1`. The tree shows that requires at your
  arguments: `n * n % 4 == 1 ✘` for newton_step(n, n, Ghost(4)), `n * x % 4 == 1 ✘` when x is
  a local holding n. Without step 1's assert: "postcondition not satisfied" on
  (n * n) % 4 == 1. Without the fact p == pk * k + 1 (no lemma_fundamental_div_mod call): "requires
  not satisfied" on p == pk * k + 1 in the multiply-out step. Without the multiply-out step, the
  lemma_mod_multiples_vanish call or the lemma_small_mod call: "postcondition not satisfied" on
  (p * (2 - p)) % (pk * pk) == 1. Without pk * pk > 1: "precondition not satisfied" on both
  lemma calls after it. Without either lemma_mul_mod_noop_right call or the regroup in step 3:
  "postcondition not satisfied" on lemma_wrapped_step's ensures. Without step 4's
  lemma_fundamental_div_mod call: "postcondition not satisfied", and "precondition not satisfied"
  on the lemma_mod_mod call. Without any one lemma call in step 5: "postcondition not satisfied"
  on (n * x2) % (pk * pk) == 1. The textbook body x * (2 - n * x) in plain u32 arithmetic:
  "possible arithmetic underflow/overflow" on that line (n * x overflows, and 2 - n * x goes
  below 0). The four wrapping updates with no proof: "postcondition not satisfied" on
  (n * r) % 0x1_0000_0000 == 1.
*/
// BEGIN SPEC
fn inv_mod_2_32(n: u32) -> (r: u32)
    requires
        n % 2 == 1,
    ensures
        (n * r) % 0x1_0000_0000 == 1,
// END SPEC
{
    proof {
        lemma_odd_square(n);
    }
    let x = newton_step(n, n, Ghost(4));
    let x = newton_step(n, x, Ghost(16));
    let x = newton_step(n, x, Ghost(256));
    let x = newton_step(n, x, Ghost(0x1_0000));
    x
}

/* SKELETON · mont_neg_inv
  1. x = inv_mod_2_32(n), then negate with a wrapping subtraction from 0 (R1). Call it r. Its
     value is (0 - x) % 0x1_0000_0000.                                                           R1
  2. Take the % 0x1_0000_0000 out of n * r with one lemma_mul_mod_noop_right call (R5).          R5
  3. assert(n * (-x) == -(n * x)) by (nonlinear_arith);                                          R3
  4. Nothing more: from (n * x) % 2^32 == 1, Verus gets (-(n * x)) % 2^32 == 2^32 - 1 by itself,
     because the modulus is a literal.
  Checkpoints. Without step 2 or step 3: "postcondition not satisfied" on
  (n * r) % 0x1_0000_0000 == 0xFFFF_FFFF, the clause under `failed this postcondition`. The
  plain negation 0 - x: "possible arithmetic underflow/overflow" on that line (the tree shows
  0 <= 0 - x ✘), an underflow. That is the only error: past it Verus assumes 0 - x >= 0, so
  x == 0, which contradicts n * x == 1 mod 2^32. x.wrapping_neg(): an error before
  verification, "`…wrapping_neg` is not supported".
*/
// BEGIN SPEC
fn mont_neg_inv(n: u32) -> (r: u32)
    requires
        n % 2 == 1,
    ensures
        (n * r) % 0x1_0000_0000 == 0xFFFF_FFFF,
// END SPEC
{
    let x = inv_mod_2_32(n);
    let r = 0u32.wrapping_sub(x);
    proof {
        lemma_mul_mod_noop_right(n as int, -x, 0x1_0000_0000);
        assert(n * (-x) == -(n * x)) by (nonlinear_arith);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build one Newton step as newton_step and call it four times from x = n (R7). Its proof is
    algebra over int (lemma_hensel: R3, R4), the link from the wrapping results to that algebra
    (lemma_wrapped_step: R1, R5), and moving from modulus 2^32 down to pk * pk (lemma_mod_down: R6).
    W1, W2 and W3 are those three pieces on 16-bit and toy objects.
H2. With p = n * x == pk * k + 1, p * (2 - p) == (1 + pk * k) * (1 - pk * k) == 1 - (pk * k)^2: the
    error pk * k is squared. The wrapping code computes x2 == x * (2 - p) mod 2^32, so
    n * x2 == p * (2 - p) mod 2^32, and pk * pk divides 2^32, so that is 1 mod pk * pk.
    The lemma_mul_mod_noop_right calls: in lemma_wrapped_step at (n, x * s) and at
    (n * x, 2 - n * x); in mont_neg_inv at (n as int, -x). lemma_mod_down: 2^32 is
    t * (2^32 / t), so lemma_mod_mod(v, t, 0x1_0000_0000int / t).
    mont_neg_inv: r = 0u32.wrapping_sub(inv_mod_2_32(n)), and n * r == -(n * x) mod 2^32.
H3. newton_step body:
      let nx = n.wrapping_mul(x); let s = 2u32.wrapping_sub(nx); let x2 = x.wrapping_mul(s);
      proof { lemma_hensel(n * x, pk);
              lemma_wrapped_step(n as int, x as int, nx as int, s as int, x2 as int);
              lemma_mod_down(n * x2, pk * pk); lemma_mod_down((n * x) * (2 - n * x), pk * pk); }
      x2
    lemma_hensel: let k = p / pk; lemma_fundamental_div_mod(p, pk); MULT is -(k * k):
      assert(p * (2 - p) == (pk * pk) * (-(k * k)) + 1) by (nonlinear_arith)
          requires p == pk * k + 1;
      assert(pk * pk > 1) by (nonlinear_arith) requires pk > 1;
      lemma_mod_multiples_vanish(-(k * k), 1, pk * pk); lemma_small_mod(1, (pk * pk) as nat);
    lemma_wrapped_step: lemma_mul_mod_noop_right(n, x * s, 0x1_0000_0000); the regroup;
      lemma_mul_mod_noop_right(n * x, 2 - n * x, 0x1_0000_0000);
    lemma_mod_down: lemma_fundamental_div_mod(0x1_0000_0000, t);
      lemma_mod_mod(v, t, 0x1_0000_0000int / t);
    inv_mod_2_32: proof { lemma_odd_square(n); } then x = newton_step(n, x, Ghost(pk)) for pk = 4,
    16, 256, 0x1_0000, starting from x = n.
    mont_neg_inv: let x = inv_mod_2_32(n); let r = 0u32.wrapping_sub(x);
      proof { lemma_mul_mod_noop_right(n as int, -x, 0x1_0000_0000); step 3's assert } r
*/
