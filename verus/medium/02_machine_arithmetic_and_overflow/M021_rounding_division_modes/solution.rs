// M021 | Ceiling and round-half-even division | 15-20 min | variable-divisor div_mod lemma, nonlinear_arith, overflow-safe rounding, characterization specs
// GOAL
//   For a, b: u64 with b > 0, write two divisions that round the exact quotient a/b differently.
//   div_ceil returns ceil(a/b): the r with a <= r*b < a + b. div_round_half_even returns a/b
//   rounded to the nearest integer, a tie (a/b exactly halfway) going to the even neighbour
//   (IEEE 754 roundTiesToEven): with abs(x) = |x|, 2*|a - r*b| <= b, and r is even when
//   2*|a - r*b| == b. The specs are over unbounded int and say what r is without `/`. The code
//   must not overflow: no step may leave u64, for any a and any b > 0. Banned: the std method
//   checked_next_multiple_of, whose spec already rounds a up to a multiple of b, and the
//   `nonlinear` attribute, which turns on nonlinear reasoning for a whole function.
// BANNED: checked_next_multiple_of, nonlinear
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

/* SKELETON · div_ceil
  Start from the floor quotient q = a / b and the remainder m = a % b, and add 1 when m != 0.
  1. let q = a / b; let m = a % b; (exec, no overflow). Verus knows m < b and q <= a by
     itself, but not how q, m, a and b are related.
  2. Link them: lemma_fundamental_div_mod(a as int, b as int) gives a == b * q + m.          R1
  3. m == 0: return q. Nothing more to prove: the ensures follow from R1's b * q == a.
  4. m != 0: return q + 1, after two nonlinear facts:
       q < a, so that q + 1 cannot overflow: from step 2's equation, m > 0 and b > 0         R2
       (q + 1) * b == q * b + b, so that the ensures about r * b follow from step 2         R3
  Checkpoints. Without the R1 step: "requires not satisfied" on step 2's equation in the R2
  step's `requires`, and "postcondition not satisfied" on r * b >= a. Without the R2 step:
  "possible arithmetic underflow/overflow" on q + 1. Without the R3 step: "postcondition not
  satisfied", with both ensures ✘ in the tree. The textbook body (a + b - 1) / b: "possible
  arithmetic underflow/overflow" on a + b (and "postcondition not satisfied").
*/
// BEGIN SPEC
fn div_ceil(a: u64, b: u64) -> (r: u64)
    requires
        b > 0,
    ensures
        r * b >= a,
        r * b < a + b,
// END SPEC
{
    let q = a / b;
    let m = a % b;
    proof {
        lemma_fundamental_div_mod(a as int, b as int);
    }
    if m == 0 {
        q
    } else {
        assert(q < a) by (nonlinear_arith)
            requires a == b * q + m, m > 0, b > 0;
        assert((q + 1) * b == q * b + b) by (nonlinear_arith);
        q + 1
    }
}

/* SKELETON · div_round_half_even
  The two candidates are q = a / b (distance m = a % b below a) and q + 1 (distance b - m
  above a). Pick the nearer one; on a tie pick the even one.
  1. q, m and lemma_fundamental_div_mod as in div_ceil.                                       R1
  2. Compare the distances: m against b - m, never 2 * m against b (R4). b - m cannot
     underflow, since m < b.                                                                  R4
       m < b - m:  return q.
       otherwise:  the R2 step q < a (m > 0 follows from m >= b - m) and the R3 step        R2 R3
                   (q + 1) * b == q * b + b, then
                   m > b - m: return q + 1;  m == b - m (a tie): q if q is even, else q + 1.
  3. abs unfolds by itself: a - q * b == m and a - (q + 1) * b == m - b need no step.
  Checkpoints. Without the R1 step: "requires not satisfied" on the R2 step's equation, and
  "postcondition not satisfied" on 2 * abs(a - r * b) <= b. Without the R2 step: "possible
  arithmetic underflow/overflow" on q + 1. Without the R3 step: "postcondition not
  satisfied", with both ensures ✘ in the tree. Testing 2 * m < b: "possible arithmetic
  underflow/overflow" on 2 * m. Returning q + 1 on every tie (round half up): one "postcondition
  not satisfied", on the tie clause r % 2 == 0 only. The tree still marks both ensures ✘, the
  true one too: the clause under "failed this postcondition" is the one to fix.
*/
// BEGIN SPEC
spec fn abs(x: int) -> int {
    if x < 0 { -x } else { x }
}

fn div_round_half_even(a: u64, b: u64) -> (r: u64)
    requires
        b > 0,
    ensures
        2 * abs(a - r * b) <= b,
        2 * abs(a - r * b) == b ==> r % 2 == 0,
// END SPEC
{
    let q = a / b;
    let m = a % b;
    proof {
        lemma_fundamental_div_mod(a as int, b as int);
    }
    if m < b - m {  // WHY: 2 * m < b overflows when b > 2^63
        q
    } else {
        assert(q < a) by (nonlinear_arith)
            requires a == b * q + m, m > 0, b > 0;
        assert((q + 1) * b == q * b + b) by (nonlinear_arith);
        if m > b - m || q % 2 == 1 {
            q + 1
        } else {
            q
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both results are q = a / b or q + 1 (W1). Verus knows nothing linking q, a % b, a and b until
    you call lemma_fundamental_div_mod (R1); after that, the only missing facts are about products,
    which need nonlinear_arith (R2, R3).
H2. div_ceil: q when a % b == 0, else q + 1. Before q + 1, prove q < a (so it fits) and multiply out
    (q + 1) * b. div_round_half_even: m = a % b is the distance down to q * b and b - m the distance
    up to (q + 1) * b (W2); compare m with b - m (R4), and on a tie test q % 2.
H3. In both functions, after `let q = a / b; let m = a % b;`:
      proof { lemma_fundamental_div_mod(a as int, b as int); }
    and before returning q + 1:
      assert(q < a) by (nonlinear_arith) requires a == b * q + m, m > 0, b > 0;
      assert((q + 1) * b == q * b + b) by (nonlinear_arith);
    div_round_half_even: if m < b - m { q } else if m > b - m || q % 2 == 1 { q + 1 } else { q }.
*/
