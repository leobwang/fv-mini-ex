// M013 | Modular product under the rlimit | 10-15 min | nonlinear_arith budget, rlimit errors, vstd div_mod lemmas, lemma reuse
// GOAL
//   x % m is the remainder of x divided by m (0 <= x % m < m for m > 0). For m > 0 and a, b, c >= 0
//   prove lemma_mod_mul: (a * b) % m == ((a % m) * (b % m)) % m, then lemma_mod_mul3:
//   (a * b * c) % m == ((((a % m) * (b % m)) % m) * c) % m by calling lemma_mod_mul (proving it
//   afresh takes two splits of the product). One `by (nonlinear_arith)` on either goal gives
//   "Resource limit (rlimit) exceeded": split the proof into steps the solver can take. Banned: the `rlimit` and `nonlinear` attributes, which raise the budget or change the
//   solver, and the vstd lemmas that already state the identity.
// BANNED: rlimit, nonlinear
// BANNED: lemma_mul_mod_noop, lemma_mul_mod_noop_general, lemma_mul_mod_noop_left, lemma_mul_mod_noop_right, lemma_mod_mul_equivalent
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_vanish, lemma_mod_twice};

verus! {

/* SKELETON · lemma_mod_mul
  Write a and b as quotient and remainder, multiply out, and drop the multiple of m. The
  nonlinear_arith step only multiplies out and needs no property of `%`; every fact about what
  `%` means comes from a vstd lemma.
  1. Split a and b: lemma_fundamental_div_mod(a, m) and lemma_fundamental_div_mod(b, m) give
     a == m * (a / m) + a % m and the same for b.                                              R2
  2. Name the parts, qa = a / m, ra = a % m, qb = b / m, rb = b % m, and a multiplier k: every
     term of (m * qa + ra) * (m * qb + rb) except ra * rb has a factor m, and k is their sum
     divided by m: k == m * qa * qb + qa * rb + ra * qb. The shorter qa * b + ra * qb is the
     same number (b == m * qb + rb); either verifies. One nonlinear_arith step:
       assert(a * b == m * k + ra * rb) by (nonlinear_arith) requires …;
     Its requires: the two splits of step 1 written with the names, and k == <its formula>.
     The block sees nothing else (b >= 0 and m > 0 are not needed). The names only help reading:
     with a % m in place of ra the step verifies too, as a % m is just a value to it.          R1
  3. Drop the multiple of m: lemma_mod_multiples_vanish(k, ra * rb, m) gives
     (m * k + ra * rb) % m == (ra * rb) % m. With step 2 that is the goal.                     R3
  Checkpoints. Without step 3, or without step 2: "postcondition not satisfied" on the ensures.
  Without one of the step 1 calls: "requires not satisfied" on that split in step 2's
  `requires`. Without k's formula in step 2's `requires`: "assertion failed" on step 2. Step 3
  as `assert((m * k + ra * rb) % m == (ra * rb) % m) by (nonlinear_arith) requires m > 0;`, or
  the whole goal as one nonlinear_arith assert: "Resource limit (rlimit) exceeded" on it.
*/
// BEGIN SPEC
proof fn lemma_mod_mul(a: int, b: int, m: int)
    requires
        m > 0,
        a >= 0,
        b >= 0,
    ensures
        (a * b) % m == ((a % m) * (b % m)) % m,
// END SPEC
{
    lemma_fundamental_div_mod(a, m);
    lemma_fundamental_div_mod(b, m);
    let qa = a / m;
    let ra = a % m;
    let qb = b / m;
    let rb = b % m;
    // WHY: every term of (m * qa + ra) * (m * qb + rb) but ra * rb has a factor m; k collects them.
    let k = qa * b + ra * qb;
    // WHY: this step only multiplies out, which nonlinear_arith affords. It needs no property of
    // `%`: ra and rb are plain values here. The names are for reading; a % m in place of ra works.
    assert(a * b == m * k + ra * rb) by (nonlinear_arith)
        requires
            a == m * qa + ra,
            b == m * qb + rb,
            k == qa * b + ra * qb,
    ;
    // WHY: this step needs what `%` means; as a nonlinear_arith assert it runs out of budget.
    lemma_mod_multiples_vanish(k, ra * rb, m);
}

/* SKELETON · lemma_mod_mul3
  No new arithmetic: call lemma_mod_mul three times and remove one doubled `% m`. a * b * c is
  (a * b) * c. Write X for ((a % m) * (b % m)) % m, the inner part of the right side.
  1. lemma_mod_mul(a * b, c, m): the left side equals (((a * b) % m) * (c % m)) % m. The call's
     requires a * b >= 0 is known.                                                             W2
  2. lemma_mod_mul(X, c, m): the right side equals ((X % m) * (c % m)) % m. The call's requires
     X >= 0 is known (a remainder by m > 0 is >= 0).                                           W2
  3. lemma_mod_mul(a, b, m): (a * b) % m == X, so X % m is ((a * b) % m) % m.                   W2
  4. lemma_mod_twice(a * b, m): ((a * b) % m) % m == (a * b) % m, so the two sides meet.       R4
     (lemma_mod_twice((a % m) * (b % m), m), which gives X % m == X, works as well.)
  Checkpoints. Without any one of the four calls: "postcondition not satisfied" on the ensures.
  The whole goal as one nonlinear_arith assert: "Resource limit (rlimit) exceeded" on it.
*/
// BEGIN SPEC
proof fn lemma_mod_mul3(a: int, b: int, c: int, m: int)
    requires
        m > 0,
        a >= 0,
        b >= 0,
        c >= 0,
    ensures
        (a * b * c) % m == ((((a % m) * (b % m)) % m) * c) % m,
// END SPEC
{
    // WHY: the left side, with c reduced.
    lemma_mod_mul(a * b, c, m);
    // WHY: the right side, with c reduced and an extra `% m` on X = ((a % m) * (b % m)) % m.
    lemma_mod_mul(((a % m) * (b % m)) % m, c, m);
    // WHY: X is (a * b) % m.
    lemma_mod_mul(a, b, m);
    // WHY: removes the extra `% m`, so both sides read (((a * b) % m) * (c % m)) % m.
    lemma_mod_twice(a * b, m);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. nonlinear_arith runs out of budget on a step that needs what `%` by a variable m means, such
    as (m * k + r) % m == r % m or the whole goal. A step that only multiplies out fits easily,
    even with a % m inside it as a plain value (R1, R3). So let nonlinear_arith multiply out, and
    get every property of `%` from vstd lemmas (R2, R3). W1 does this for a sum.
H2. lemma_mod_mul: split a and b with lemma_fundamental_div_mod (R2), prove
    a * b == m * k + (a % m) * (b % m) with one nonlinear_arith step (R1), then
    lemma_mod_multiples_vanish at (k, (a % m) * (b % m), m) (R3). lemma_mod_mul3: lemma_mod_mul
    at (a * b, c), at (((a % m) * (b % m)) % m, c) and at (a, b), plus lemma_mod_twice (R4). W2
    does the same with two calls.
H3. lemma_mod_mul, with qa = a / m, ra = a % m, qb = b / m, rb = b % m, after the two splits:
      let k = qa * b + ra * qb;
      assert(a * b == m * k + ra * rb) by (nonlinear_arith)
          requires a == m * qa + ra, b == m * qb + rb, k == qa * b + ra * qb;
      lemma_mod_multiples_vanish(k, ra * rb, m);
    lemma_mod_mul3:
      lemma_mod_mul(a * b, c, m); lemma_mod_mul(((a % m) * (b % m)) % m, c, m);
      lemma_mod_mul(a, b, m); lemma_mod_twice(a * b, m);
*/
