// H011 | Barrett reduction for a 64-bit word | 40-70 min | Barrett reciprocal, literal dividend over a variable divisor, nonlinear_arith inequality chains, u128 product and exact narrowing, remainder uniqueness, correction-count witness
// GOAL
//   Barrett reduction (Barrett 1986; here the reciprocal has 64 fraction bits, and one correction
//   step follows) computes x mod n with a multiply by a precomputed reciprocal in place of a
//   division by n. For a modulus n > 1, precompute mu = floor(2^64 / n) once (2^64 is 2 to the
//   power 64, the literal 0x1_0000_0000_0000_0000 in code; `^` is XOR). For a word x, the quotient
//   estimate q = barrett_q(x, mu) = floor(x * mu / 2^64) is never above the true quotient
//   floor(x / n) and at most 1 below it, so x - q * n is below 2n and one conditional subtraction
//   of n gives x mod n. Implement barrett_mu (computes mu); prove lemma_barrett_bounds (q * n <= x
//   and x - q * n < 2n, the theorem behind Barrett); implement barrett_reduce, which returns
//   r.0 = x mod n and r.1 = c, the number of subtractions of n (0 or 1), with
//   x == (barrett_q(x, mu) + c) * n + r.0; implement mulmod_barrett, (a * b) mod n for a, b < n
//   < 2^32, by one barrett_reduce. The count c ties r.0 to the estimate, so a bare exec `x % n`
//   fails the spec. The spec cannot forbid an exec `/` or `%` by n elsewhere: avoiding them is
//   the point of the exercise, not something the checker enforces. u128 is allowed for x * mu and
//   for 2^64 / n; nothing may overflow. Banned: the `nonlinear` attribute, which turns on
//   nonlinear reasoning for a whole function: the products are the lesson.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;

verus! {

// BEGIN SPEC
spec fn barrett_q(x: int, mu: int) -> int {
    (x * mu) / 0x1_0000_0000_0000_0000int
}
// END SPEC

// MILESTONE (optional: change or delete)
// mu brackets 2^64 between two neighbouring multiples of n, and mu <= 2^63, so it fits in u64.
proof fn lemma_mu_bracket(n: int, mu: int)
    requires
        n > 1,
        mu == 0x1_0000_0000_0000_0000int / n,
    ensures
        mu * n <= 0x1_0000_0000_0000_0000,
        0x1_0000_0000_0000_0000 < (mu + 1) * n,
        mu <= 0x8000_0000_0000_0000,
{
    // WHY: the div-mod equation for a variable divisor is not known by itself.
    lemma_fundamental_div_mod(0x1_0000_0000_0000_0000int, n);
    assert((mu + 1) * n == mu * n + n) by (nonlinear_arith);
    assert(mu <= 0x8000_0000_0000_0000) by (nonlinear_arith)
        requires mu * n <= 0x1_0000_0000_0000_0000, n >= 2, mu >= 0;
}

/* SKELETON · barrett_mu
  1. Divide in u128: p = 0x1_0000_0000_0000_0000u128 / (n as u128). The dividend 2^64 does not
     fit in u64, and the u128 division by a nonzero n cannot overflow.
  2. Milestone lemma_mu_bracket(n, mu): one step per ensures.                          R1 R5 R2
       mu * n <= 2^64        R1 on the literal 2^64 and n: n * mu + 2^64 % n == 2^64
       2^64 < (mu + 1) * n   the same equation, once (mu + 1) * n is multiplied out (R5)
       mu <= 2^63            a chain step (R2): 2 * mu <= n * mu <= 2^64; its list holds the
                             first bracket fact, n >= 2 and the sign of mu (mu >= 0 is
                             known with no step, R1's first probe)
  3. Call lemma_mu_bracket(n as int, p as int) in a proof block, then return p as u64. The
     cast keeps the value only because mu <= 2^63 is now known (R3).                         R3
  Checkpoints. Without the lemma call (or with the plain body `(0x1_0000_0000_0000_0000u128 /
  (n as u128)) as u64`): "postcondition not satisfied" on mu == 0x1_0000_0000_0000_0000int /
  (n as int). The body `u64::MAX / n`: the same error (it is one too small when n divides 2^64).
  In lemma_mu_bracket: without the R1 call, "requires not satisfied" on mu * n <=
  0x1_0000_0000_0000_0000 in the mu <= 2^63 step, and "postcondition not satisfied" on the
  ensures mu * n <= 0x1_0000_0000_0000_0000; without the (mu + 1) * n step, "postcondition not
  satisfied" on 0x1_0000_0000_0000_0000 < (mu + 1) * n; without the mu <= 2^63 step,
  "postcondition not satisfied" on mu <= 0x8000_0000_0000_0000. If you first state the bracket
  as a plain assert(mu * n <= 0x1_0000_0000_0000_0000) (as W1 does), the missing R1 call shows
  instead as "assertion failed" on that assert, plus "postcondition not satisfied" on
  0x1_0000_0000_0000_0000 < (mu + 1) * n. The tree under such an error
  marks earlier ensures ✘ too: fix the clause under `failed this postcondition` only.
*/
// BEGIN SPEC
fn barrett_mu(n: u64) -> (mu: u64)
    requires
        n > 1,
    ensures
        mu == 0x1_0000_0000_0000_0000int / (n as int),
// END SPEC
{
    let p: u128 = 0x1_0000_0000_0000_0000u128 / (n as u128);
    proof {
        lemma_mu_bracket(n as int, p as int);
    }
    p as u64
}

/* SKELETON · lemma_barrett_bounds
  Name q = barrett_q(x, mu). Two brackets are the whole input:
    q * 2^64 <= x * mu < (q + 1) * 2^64   known by itself: `/` by a literal (R3's probes)
    mu * n <= 2^64 < (mu + 1) * n         milestone lemma_mu_bracket(n, mu)                    R1
  1. Lower bound q * n <= x: chain the LOWER halves of the two brackets through mu (multiply the
     first by n). W1 is this step one width down. One nonlinear_arith step.                 R2 W1
  2. Upper bound x - q * n < 2 * n: chain the UPPER halves through mu (multiply x by the second
     bracket), which also uses x < 2^64. One nonlinear_arith step.                             R2
  A nonlinear_arith step sees only its own requires list (R2): list every bracket half it
  chains and every bound it uses, and the sign of each factor it multiplies an inequality by.
  Checkpoints. Without the lemma_mu_bracket call: "requires not satisfied" on mu * n <=
  0x1_0000_0000_0000_0000 in step 1 and on 0x1_0000_0000_0000_0000 < (mu + 1) * n in step 2.
  Without step 1: "postcondition not satisfied" on barrett_q(x, mu) * n <= x. Without step 2:
  "postcondition not satisfied" on x - barrett_q(x, mu) * n < 2 * n. Dropping x >= 0 or n > 0
  from step 1's or step 2's list: "assertion failed" on that step; dropping x < 2^64 from
  step 2's list: the same. The empty body: "postcondition not satisfied" on both ensures.
*/
// BEGIN SPEC
proof fn lemma_barrett_bounds(x: int, n: int, mu: int)
    requires
        0 <= x < 0x1_0000_0000_0000_0000,
        n > 1,
        mu == 0x1_0000_0000_0000_0000int / n,
    ensures
        barrett_q(x, mu) * n <= x,
        x - barrett_q(x, mu) * n < 2 * n,
// END SPEC
{
    lemma_mu_bracket(n, mu);
    let q = barrett_q(x, mu);
    // WHY: each nonlinear_arith step sees only its list, so both bracket halves it chains and
    // the signs of x and n (plain ints here, no type range) are listed; the upper bound also
    // uses x < 2^64.
    assert(q * n <= x) by (nonlinear_arith)
        requires q * 0x1_0000_0000_0000_0000 <= x * mu, mu * n <= 0x1_0000_0000_0000_0000,
            x >= 0, n > 0;
    assert(x - q * n < 2 * n) by (nonlinear_arith)
        requires x * mu < (q + 1) * 0x1_0000_0000_0000_0000,
            0x1_0000_0000_0000_0000 < (mu + 1) * n, x < 0x1_0000_0000_0000_0000, x >= 0, n > 0;
}

// MILESTONE (optional: change or delete)
// The quotient estimate, computed in u128.
fn barrett_estimate(x: u64, mu: u64) -> (q: u64)
    ensures
        q == barrett_q(x as int, mu as int),
{
    // WHY: without a bound on the product, the u128 multiply may overflow (Verus does not
    // multiply the bounds of x and mu by itself).
    assert(x * mu <= u64::MAX * u64::MAX) by (nonlinear_arith);
    let p: u128 = (x as u128) * (mu as u128);
    // WHY: `/` by the literal 2^64, not `p >> 64`: Verus knows nothing about the shift's value.
    (p / 0x1_0000_0000_0000_0000) as u64
}

// MILESTONE (optional: change or delete)
// A remainder is unique: if x == q * n + r with 0 <= r < n, then r is x % n.
proof fn lemma_unique_rem(x: int, n: int, q: int, r: int)
    requires
        n > 0,
        x == q * n + r,
        0 <= r < n,
    ensures
        r == x % n,
{
    lemma_fundamental_div_mod_converse(x, n, q, r);
}

/* SKELETON · barrett_reduce
  1. q = barrett_estimate(x, mu) (milestone): R3 one width up. A tight nonlinear_arith bound on
     x * mu, the u128 product, `/` by the literal 2^64, then the cast to u64. The cast keeps the
     value: p / 2^64 < 2^64 follows by itself from the bound.                                   R3
  2. lemma_barrett_bounds(x as int, n as int, mu as int) in a proof block. Now q * n <= x is
     known about the product term itself, so exec m = x - q * n neither overflows nor underflows,
     with no further step; and m < 2 * n.
  3. One correction. If m >= n, return (m - n, 1): the quotient is q + 1 and the remainder m - n.
     Before it, multiply out (q + 1) * n (R5), then call the milestone lemma_unique_rem (one R4
     call) at that quotient and remainder. In a proof block q + 1 and m - n are int already,
     so they need no cast (W2's last probe).                                                 R5 R4
     Otherwise return (m, 0), after lemma_unique_rem at quotient q and remainder m.             R4
  Checkpoints. Without the lemma_barrett_bounds call: "possible arithmetic underflow/overflow"
  on x - q * n (both the product and the subtraction), and "precondition not satisfied" on the
  first lemma_unique_rem call (its 0 <= r < n). Without the (q + 1) * n step:
  "precondition not satisfied" on the lemma_unique_rem call (its x == q * n + r) and
  "postcondition not satisfied" on x == (barrett_q(x as int, mu as int) + r.1) * n + r.0
  (its "at the end of the function body" marks the whole if/else).
  Without a lemma_unique_rem call: "postcondition not satisfied" on r.0 == x % n. The naive body
  (x % n, 0): "postcondition not satisfied" on the third ensures. In barrett_estimate: without
  the bound, "possible arithmetic underflow/overflow" on the u128 product; with (p >> 64) as u64,
  "postcondition not satisfied" on q == barrett_q(x as int, mu as int).
  As always, fix the clause under `failed this postcondition`, not every ✘ in the tree.
*/
// BEGIN SPEC
fn barrett_reduce(x: u64, n: u64, mu: u64) -> (r: (u64, u64))
    requires
        n > 1,
        mu == 0x1_0000_0000_0000_0000int / (n as int),
    ensures
        r.0 == x % n,
        r.1 <= 1,
        x == (barrett_q(x as int, mu as int) + r.1) * n + r.0,
// END SPEC
{
    let q = barrett_estimate(x, mu);
    proof {
        lemma_barrett_bounds(x as int, n as int, mu as int);
    }
    // WHY: q * n <= x is known about this very product, so the subtraction is safe.
    let m = x - q * n;
    if m >= n {
        proof {
            assert((q + 1) * n == q * n + n) by (nonlinear_arith);
            lemma_unique_rem(x as int, n as int, q + 1, m - n);
        }
        (m - n, 1)
    } else {
        proof {
            lemma_unique_rem(x as int, n as int, q as int, m as int);
        }
        (m, 0)
    }
}

/* SKELETON · mulmod_barrett
  1. Bound the product, so that exec a * b fits in u64 (a, b and n are u64, so their signs come
     with their types; n < 2^32 comes from the requires):                                    R2 R3
       assert(a * b < 0x1_0000_0000_0000_0000) by (nonlinear_arith)
           requires a < n, b < n, n < 0x1_0000_0000;
  2. Return barrett_reduce(a * b, n, mu).0. Its first ensures is this function's.
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on a * b (✘ a * b <
  18446744073709551616). With n < 0x1_0000_0000 missing from the list: "assertion failed" on
  step 1. The stub `0`: "postcondition not satisfied" on r == (a * b) % (n as int).
*/
// BEGIN SPEC
fn mulmod_barrett(a: u64, b: u64, n: u64, mu: u64) -> (r: u64)
    requires
        1 < n < 0x1_0000_0000,
        a < n,
        b < n,
        mu == 0x1_0000_0000_0000_0000int / (n as int),
    ensures
        r == (a * b) % (n as int),
// END SPEC
{
    // WHY: Verus does not multiply the bounds a < n and b < n by itself; the bound n < 2^32 is
    // what keeps the product inside one word, the input barrett_reduce takes.
    assert(a * b < 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires a < n, b < n, n < 0x1_0000_0000;
    barrett_reduce(a * b, n, mu).0
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything rests on two brackets: mu * n <= 2^64 < (mu + 1) * n (milestone lemma_mu_bracket,
    from R1 and R5), and q * 2^64 <= x * mu < (q + 1) * 2^64 (known by itself for `/` by a
    literal, R3). The bounds lemma chains them with nonlinear_arith (R2, W1); barrett_reduce
    subtracts n once and proves the remainder with the converse lemma (R4, W2).
H2. lemma_barrett_bounds: lower bound q * n <= x from the first halves of both brackets; upper
    bound x - q * n < 2n from the second halves plus x < 2^64. In each step list both bracket
    halves, and the signs x >= 0 and n > 0 (x and n are int here, so no type gives them).
    barrett_mu and barrett_estimate: compute in u128, divide by the literal, cast (R3); the
    casts are exact once mu <= 2^63 is known and the product is bounded. barrett_reduce:
    m = x - q * n; if m >= n return (m - n, 1) else (m, 0).
H3. lemma_mu_bracket:
      lemma_fundamental_div_mod(0x1_0000_0000_0000_0000int, n);
      assert((mu + 1) * n == mu * n + n) by (nonlinear_arith);
      assert(mu <= 0x8000_0000_0000_0000) by (nonlinear_arith)
          requires mu * n <= 0x1_0000_0000_0000_0000, n >= 2, mu >= 0;
    lemma_barrett_bounds:
      lemma_mu_bracket(n, mu);
      let q = barrett_q(x, mu);
      assert(q * n <= x) by (nonlinear_arith)
          requires q * 0x1_0000_0000_0000_0000 <= x * mu, mu * n <= 0x1_0000_0000_0000_0000,
              x >= 0, n > 0;
      assert(x - q * n < 2 * n) by (nonlinear_arith)
          requires x * mu < (q + 1) * 0x1_0000_0000_0000_0000,
              0x1_0000_0000_0000_0000 < (mu + 1) * n, x < 0x1_0000_0000_0000_0000, x >= 0, n > 0;
    barrett_estimate: assert(x * mu <= u64::MAX * u64::MAX) by (nonlinear_arith);
      then (((x as u128) * (mu as u128)) / 0x1_0000_0000_0000_0000) as u64.
    barrett_reduce, branch m >= n:
      assert((q + 1) * n == q * n + n) by (nonlinear_arith);
      lemma_unique_rem(x as int, n as int, q + 1, m - n);
    branch m < n: lemma_unique_rem(x as int, n as int, q as int, m as int);
    lemma_unique_rem: lemma_fundamental_div_mod_converse(x, n, q, r);
*/
