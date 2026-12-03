// M022 | Euclidean division for i64 | 15-20 min | Euclidean vs truncating division, u64 magnitudes, sign case split, i64::MIN boundaries, nonlinear_arith
// GOAL
//   Divide any a: i64 by any b: i64 the Euclidean way: return Some((q, m)) with a == b*q + m
//   and 0 <= m < |b| (abs(x) = |x|), so the remainder is never negative: -7 == 2*(-4) + 1 and
//   7 == (-2)*(-3) + 1. This pair is unique, and it is what spec `/` and `%` on int compute.
//   Return None exactly when no such pair fits in i64: b == 0, or a == i64::MIN and b == -1
//   (q would be 2^63). Exec `/` and `%` on i64 truncate toward zero instead (-7 / 2 == -3,
//   -7 % 2 == -1), and for a negative operand Verus knows little about them. Banned:
//   checked_div_euclid and checked_rem_euclid, whose specs return the answer outright; i128,
//   which would sidestep the i64::MIN asymmetry; and the `nonlinear` attribute, which turns on
//   nonlinear reasoning for a whole function.
// BANNED: checked_div_euclid, checked_rem_euclid, i128, nonlinear
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

/* SKELETON · div_rem_euclid
  Divide magnitudes in u64, where `/` and `%` round down, then fix the signs. Write ub for |b|,
  and (q, m) for the answer with divisor ub: a == ub * q + m, 0 <= m < ub.
  1. Return None when b == 0 || (a == i64::MIN && b == -1): the same condition that exec
     signed `/` requires. Exec a / b itself is no use: it truncates, and for b < 0 Verus
     knows nothing about its result.                                                         R1
  2. ub: u64 = |b| by E081's route: b as u64 when b > 0, else (-(b + 1)) as u64 + 1.        E081
  3. q and m, by the sign of a:
       a >= 0: ua = a as u64, uq = ua / ub, um = ua % ub, then
               lemma_fundamental_div_mod(ua as int, ub as int); q = uq and m = um.           R2
       a < 0:  ua = (-(a + 1)) as u64 (that is |a| - 1, at most i64::MAX); uq, um and the
               lemma as above. Then a == ub * (-uq - 1) + (ub - 1 - um), after the step       R2 R3
                 assert(ub * (-uq - 1) == -(ub * uq) - ub) by (nonlinear_arith);
               q = -(uq as i64) - 1 and m = (ub - 1 - um) as i64.                             R4
  4. b > 0: return Some((q, m)). b < 0: return Some((-q, m)), after two steps:              R5
       assert(q > i64::MIN) by (nonlinear_arith)
           requires a == ub * q + m, 0 <= m < ub, ub >= 2 || a != i64::MIN;
       assert(b * (-q) == ub * q) by (nonlinear_arith) requires b == -ub;
  Checkpoints. The naive body Some((a / b, a % b)) after the None test: "postcondition not
  satisfied" on the `r matches Some((q, m)) ==> …` clause, with a == b * q + m and 0 <= m ✘.
  The None test `if b == 0` alone: "requires not satisfied" on `ub >= 2 || a != i64::MIN` in
  step 4. ub = (-b) as u64: "possible arithmetic underflow/overflow" on -b. ub = b as u64:
  "possible division by zero" on ua / ub, and "requires not satisfied" on `a == ub * q + m`
  in step 4. Without a lemma call, or without the step-3 nonlinear_arith step: "postcondition
  not satisfied" on the `r matches` clause, and "requires not satisfied" on `a == ub * q + m`
  in step 4. q = -((uq + 1) as i64): "possible arithmetic underflow/overflow" on it (and
  "postcondition not satisfied"). Without the q > i64::MIN step: "possible arithmetic
  underflow/overflow" on -q. Without the b * (-q) step: "postcondition not satisfied" on the
  `r matches` clause. In every postcondition failure, fix the clause marked "failed this
  postcondition"; the ✘ lines under it say which part is unproved.
*/
// BEGIN SPEC
spec fn abs(x: int) -> int {
    if x < 0 { -x } else { x }
}

fn div_rem_euclid(a: i64, b: i64) -> (r: Option<(i64, i64)>)
    ensures
        r is None <==> (b == 0 || (a == i64::MIN && b == -1)),
        r matches Some((q, m)) ==> a == b * q + m && 0 <= m < abs(b as int),
// END SPEC
{
    // WHY: i64::MIN / -1 == 2^63 does not fit in i64; this is the only quotient that cannot.
    if b == 0 || (a == i64::MIN && b == -1) {
        return None;
    }
    let ub: u64 = if b > 0 { b as u64 } else { (-(b + 1)) as u64 + 1 };
    let (q, m): (i64, i64) = if a >= 0 {
        let ua = a as u64;
        let uq = ua / ub;
        let um = ua % ub;
        proof {
            lemma_fundamental_div_mod(ua as int, ub as int);
        }
        (uq as i64, um as i64)
    } else {
        let ua = (-(a + 1)) as u64;
        let uq = ua / ub;
        let um = ua % ub;
        proof {
            lemma_fundamental_div_mod(ua as int, ub as int);
        }
        assert(ub * (-uq - 1) == -(ub * uq) - ub) by (nonlinear_arith);
        // WHY: -((uq + 1) as i64) would cast 2^63 when a == i64::MIN and b == 1.
        (-(uq as i64) - 1, (ub - 1 - um) as i64)
    };
    if b > 0 {
        Some((q, m))
    } else {
        assert(q > i64::MIN) by (nonlinear_arith)
            requires a == ub * q + m, 0 <= m < ub, ub >= 2 || a != i64::MIN;
        assert(b * (-q) == ub * q) by (nonlinear_arith)
            requires b == -ub;
        Some((-q, m))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not divide a by b in i64 (R1). Divide magnitudes in u64 instead, where `/` and `%` mean
    what the spec means once lemma_fundamental_div_mod links them (R2), and fix the signs
    afterwards: first the sign of a (W1), then the sign of b (W2).
H2. With ub = |b| (E081): for a >= 0 divide a by ub. For a < 0 divide |a| - 1 = -(a + 1) by ub,
    which gives q = -uq - 1 and m = ub - 1 - um (R3), built without casting 2^63 (R4). Both cases
    give a == ub * q + m with 0 <= m < ub. For b < 0 the answer is (-q, m); -q cannot overflow
    because the None test removed a == i64::MIN, b == -1 (R5).
H3. let ub: u64 = if b > 0 { b as u64 } else { (-(b + 1)) as u64 + 1 };
    let (q, m): (i64, i64) = if a >= 0 { … (uq as i64, um as i64) } else {
        let ua = (-(a + 1)) as u64; let uq = ua / ub; let um = ua % ub;
        proof { lemma_fundamental_div_mod(ua as int, ub as int); }
        assert(ub * (-uq - 1) == -(ub * uq) - ub) by (nonlinear_arith);
        (-(uq as i64) - 1, (ub - 1 - um) as i64)
    };
    then Some((q, m)) for b > 0, and the two R5 steps of the SKELETON before Some((-q, m)).
*/
