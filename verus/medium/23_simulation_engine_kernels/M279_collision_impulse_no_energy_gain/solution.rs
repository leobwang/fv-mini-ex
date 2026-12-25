// M279 | Collision impulse never creates energy | 20 min | staged by (nonlinear_arith), division by a variable (div_mod lemmas), cancelling a positive factor, i128 intermediates, exec / vs spec / [R62]
// GOAL
//   The contact solver of a physics engine, for two bodies on a line. Body 1 is on the left, body 2
//   on the right, and they touch. Body i has a mass m_i (an integer, 1 ..= M_MAX) and a momentum
//   p_i = m_i * v_i, where v_i is its velocity (positive: to the right). Momenta are integers too,
//   within -P_MAX ..= P_MAX. The bounciness is the restitution e = en / ed with 0 <= en <= ed:
//   e = 0 means that the bodies stay together, e = 1 that they bounce apart as fast as they met.
//   The solver applies one impulse J >= 0: it takes J from p1 and adds it to p2.
//     closing d = m2 * p1 - m1 * p2     this is m1 * m2 * (v1 - v2): positive when the bodies approach
//     J = 0                                              if d <= 0 (they do not approach)
//     J = ((ed + en) * d) / (ed * (m1 + m2))             otherwise; `/` in spec code rounds down
//   Without rounding, the last line is the textbook J = (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2).
//   Kinetic energy is p1^2 / (2 * m1) + p2^2 / (2 * m2). To stay in the integers, ke2 is that value
//   times 2 * m1 * m2: p1^2 * m2 + p2^2 * m1.
//   Implement resolve, which returns the momenta after the impulse, with no overflow. Prove that
//     - the total momentum stays the same, and the kinetic energy never grows, although J is rounded;
//     - equal masses with e = 1 that approach each other exchange their momenta exactly (Newton's
//       cradle).
//   Three lemmas prepare this. If rounding could add energy, a box at rest might start to jitter.
//   Example: m1 = 2, m2 = 1, p1 = 6, p2 = 0, e = 1/2. d = 6 and J = (3 * 6) / (2 * 3) = 3, so the
//   momenta become (3, 3), and ke2 drops from 36 to 27.
//   Not modeled: rotation, friction, and more than one contact at a time.
//   Two sittings: finish impulse_bounds and small_impulse_no_gain first. Then take equal_masses_swap
//   and resolve.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_multiples_vanish, lemma_fundamental_div_mod};

verus! {

// BEGIN SPEC
const P_MAX: i64 = 0x8000_0000;  // largest |momentum|: 2^31
const M_MAX: i64 = 0x1_0000;     // largest mass: 2^16
const ED_MAX: i64 = 0x1_0000;    // largest denominator of the restitution en / ed: 2^16

// m1 * m2 * (v1 - v2): positive when the bodies approach.
spec fn closing(p1: int, p2: int, m1: int, m2: int) -> int {
    m2 * p1 - m1 * p2
}

// The impulse J, rounded down. It is 0 when the bodies do not approach.
spec fn impulse(p1: int, p2: int, m1: int, m2: int, en: int, ed: int) -> int {
    let d = closing(p1, p2, m1, m2);
    if d <= 0 { 0 } else { ((ed + en) * d) / (ed * (m1 + m2)) }
}

// The kinetic energy times 2 * m1 * m2.
spec fn ke2(p1: int, p2: int, m1: int, m2: int) -> int {
    p1 * p1 * m2 + p2 * p2 * m1
}
// END SPEC

/* SKELETON · impulse_bounds
  Name the pieces: d = closing(…), s = m1 + m2, j = impulse(…). Here d > 0, so j is the quotient
  n / q, where n and q are short for (ed + en) * d and ed * s. The idea: q * j <= n <= ed * (2 * d),
  and then the factor ed cancels.
  Use n and q only on paper, and write the two products out in the asserts. A nonlinear_arith
  assert does not know what a `let` name stands for, and here it needs the factors of n and q. (If
  you do bind them, add q == ed * s or n == (ed + en) * d to each `requires` that needs it.)
  1. The divisor is positive: q > 0.                                                            R1
  2. The numerator: 0 <= n <= ed * (2 * d), because en <= ed.                                   R1
  3. What the quotient means: n is q * j plus a remainder in 0 .. q. A library lemma.           R3
  4. Cancel ed: from (ed * s) * j <= ed * (2 * d) to s * j <= 2 * d.                        R4, W1
     The other clause, 0 <= j, needs no line of its own once step 1 is there: Verus knows that a
     product of factors >= 0 is >= 0, and so is a value >= 0 divided by a positive one.
  Checkpoints.
  - Without step 1: "precondition not satisfied" at the lemma call, and "postcondition not
    satisfied" on 0 <= impulse(…).
  - Without step 2, or without step 3: "requires not satisfied" in the assert of step 4.
  - Without step 4: "postcondition not satisfied" on the second clause.
  - With `let n = …; let q = …;` and no definition in any `requires`: "assertion failed" on the
    asserts of steps 1, 2 and 4.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
proof fn impulse_bounds(p1: int, p2: int, m1: int, m2: int, en: int, ed: int)
    requires
        m1 >= 1,
        m2 >= 1,
        0 <= en <= ed,
        ed >= 1,
        closing(p1, p2, m1, m2) > 0,
    ensures
        0 <= impulse(p1, p2, m1, m2, en, ed),
        (m1 + m2) * impulse(p1, p2, m1, m2, en, ed) <= 2 * closing(p1, p2, m1, m2),
// END SPEC
{
    let d = closing(p1, p2, m1, m2);
    let s = m1 + m2;
    let j = impulse(p1, p2, m1, m2, en, ed);
    assert(ed * s > 0) by (nonlinear_arith) requires ed >= 1, s >= 1;
    assert(0 <= (ed + en) * d <= ed * (2 * d)) by (nonlinear_arith) requires 0 <= en <= ed, d > 0;
    lemma_fundamental_div_mod((ed + en) * d, ed * s);
    assert(s * j <= 2 * d) by (nonlinear_arith) requires (ed * s) * j <= ed * (2 * d), ed >= 1;
}

/* SKELETON · small_impulse_no_gain
  The idea: with d = closing(…), the energy changes by j * ((m1 + m2) * j - 2 * d). The first
  factor is >= 0 and the second is <= 0. The solver cannot find this in one go, so go in stages.
  1. Expand the term of body 1 alone: (p1 - j) * (p1 - j) * m2 is p1 * p1 * m2 plus j times
     something.                                                                                 R5
  2. Expand the term of body 2 alone, in the same way.                                          R5
  3. The two "j times something" together are <= 0.                                         R6, W2
     The facts it needs go into its `requires`; write closing(…) out as m2 * p1 - m1 * p2.
  Checkpoints.
  - The whole inequality in one nonlinear_arith assert: Verus works for a minute or two, then
    "Resource limit (rlimit) exceeded".
  - The formula above for the whole change, in one nonlinear_arith assert: no message at all for
    more than ten minutes. Do not wait for it: stop the run and go in stages.
  - Without step 1, 2 or 3: "postcondition not satisfied".
  - Step 3 without its `requires`: "assertion failed" on step 3.
*/
// BEGIN SPEC
// Any impulse j that is not too large, rounded or not, creates no energy.
proof fn small_impulse_no_gain(p1: int, p2: int, m1: int, m2: int, j: int)
    requires
        j >= 0,
        (m1 + m2) * j <= 2 * closing(p1, p2, m1, m2),
    ensures
        ke2(p1 - j, p2 + j, m1, m2) <= ke2(p1, p2, m1, m2),
// END SPEC
{
    assert((p1 - j) * (p1 - j) * m2 == p1 * p1 * m2 + j * (m2 * j - 2 * (m2 * p1))) by (nonlinear_arith);
    assert((p2 + j) * (p2 + j) * m1 == p2 * p2 * m1 + j * (m1 * j + 2 * (m1 * p2))) by (nonlinear_arith);
    assert(j * (m2 * j - 2 * (m2 * p1)) + j * (m1 * j + 2 * (m1 * p2)) <= 0) by (nonlinear_arith)
        requires j >= 0, (m1 + m2) * j <= 2 * (m2 * p1 - m1 * p2);
}

/* SKELETON · equal_masses_swap
  With m1 = m2 = m and en = ed, the division has no remainder.
  1. The bodies approach: m * p1 - m * p2 > 0. This selects the branch of `impulse`.             R1
  2. The divisor ed * (m + m) is positive.                                                       R1
  3. The numerator (ed + ed) * (m * p1 - m * p2) is the divisor times (p1 - p2).                 R7
  4. A library lemma: (divisor * x) / divisor is x.                                              R7
  Checkpoints.
  - Without step 1, 3 or 4: "postcondition not satisfied".
  - Without step 2: "precondition not satisfied" at the lemma call.
*/
// BEGIN SPEC
proof fn equal_masses_swap(p1: int, p2: int, m: int, ed: int)
    requires
        m >= 1,
        ed >= 1,
        p1 > p2,
    ensures
        impulse(p1, p2, m, m, ed, ed) == p1 - p2,
// END SPEC
{
    assert(m * p1 - m * p2 > 0) by (nonlinear_arith) requires p1 > p2, m >= 1;
    assert(ed * (m + m) > 0) by (nonlinear_arith) requires m >= 1, ed >= 1;
    assert((ed + ed) * (m * p1 - m * p2) == (ed * (m + m)) * (p1 - p2)) by (nonlinear_arith);
    lemma_div_multiples_vanish(p1 - p2, ed * (m + m));
}

/* SKELETON · resolve
  1. Bound the two products of d, each before it is computed. Then compute d.                   R1
  2. Equal masses, en == ed and p1 > p2: call equal_masses_swap, only in that case. Do it before
     step 3, so that both returns know it.                                                       R8
  3. d <= 0: return the momenta unchanged.
  4. The numerator can reach 2^17 * 2^48 = 2^65: too large for i64. Bound it, then multiply in
     i128. The divisor fits in i64, but its product needs a bound as well.                   R1, R2
     Both are positive here, so exec `/` gives the same quotient as spec `/`.                    R2
  5. Call the first two lemmas. The `ensures` of impulse_bounds are the `requires` of
     small_impulse_no_gain. Arguments of a proof fn on int need `as int`.                        W3
  6. The results must fit in i64: j <= 2 * d is enough. It follows from impulse_bounds.          R4
  Checkpoints.
  - Without a bound of step 1 or 4: "possible arithmetic underflow/overflow" where that product is
    computed. A missing bound can also break a later line that relies on it: "requires not
    satisfied" on the numerator's bound, or "precondition not satisfied" on the division, whose
    divisor must not be 0.
  - The numerator multiplied in i64: the same error, although its bound is known.
  - Without step 2, or with step 2 after step 3: "postcondition not satisfied" on the last clause.
  - Without step 3: "requires not satisfied" on the numerator's bound, and "precondition not
    satisfied" at the call of impulse_bounds, on closing(…) > 0.
  - Without the call of impulse_bounds: "precondition not satisfied" at the call of
    small_impulse_no_gain, and "requires not satisfied" in step 6.
  - Without the call of small_impulse_no_gain: "postcondition not satisfied" on the ke2 clause.
  - Without step 6: "possible arithmetic underflow/overflow" on the last line.
*/
// BEGIN SPEC
fn resolve(p1: i64, p2: i64, m1: i64, m2: i64, en: i64, ed: i64) -> (r: (i64, i64))
    requires
        -P_MAX <= p1 <= P_MAX,
        -P_MAX <= p2 <= P_MAX,
        1 <= m1 <= M_MAX,
        1 <= m2 <= M_MAX,
        0 <= en <= ed,
        1 <= ed <= ED_MAX,
    ensures
        r.0 == p1 - impulse(p1 as int, p2 as int, m1 as int, m2 as int, en as int, ed as int),
        r.1 == p2 + impulse(p1 as int, p2 as int, m1 as int, m2 as int, en as int, ed as int),
        r.0 + r.1 == p1 + p2,
        ke2(r.0 as int, r.1 as int, m1 as int, m2 as int) <= ke2(p1 as int, p2 as int, m1 as int, m2 as int),
        m1 == m2 && en == ed && p1 > p2 ==> r == (p2, p1),
// END SPEC
{
    assert(-P_MAX * M_MAX <= m2 * p1 <= P_MAX * M_MAX) by (nonlinear_arith)
        requires -P_MAX <= p1 <= P_MAX, 1 <= m2 <= M_MAX;
    assert(-P_MAX * M_MAX <= m1 * p2 <= P_MAX * M_MAX) by (nonlinear_arith)
        requires -P_MAX <= p2 <= P_MAX, 1 <= m1 <= M_MAX;
    let d = m2 * p1 - m1 * p2;
    proof {
        if m1 == m2 && en == ed && p1 > p2 {
            equal_masses_swap(p1 as int, p2 as int, m1 as int, ed as int);
        }
    }
    if d <= 0 {
        return (p1, p2);
    }
    let k = ed + en;
    let s = m1 + m2;
    // WHY i128: k * d can reach 2^17 * 2^48 = 2^65.
    assert(0 <= k * d <= (2 * ED_MAX) * (2 * P_MAX * M_MAX)) by (nonlinear_arith)
        requires 0 <= k <= 2 * ED_MAX, 0 < d <= 2 * P_MAX * M_MAX;
    assert(0 < ed * s <= ED_MAX * (2 * M_MAX)) by (nonlinear_arith)
        requires 1 <= ed <= ED_MAX, 1 <= s <= 2 * M_MAX;
    let j = (k as i128 * d as i128) / (ed * s) as i128;
    proof {
        impulse_bounds(p1 as int, p2 as int, m1 as int, m2 as int, en as int, ed as int);
        small_impulse_no_gain(p1 as int, p2 as int, m1 as int, m2 as int, j as int);
        assert(j <= 2 * d) by (nonlinear_arith) requires s * j <= 2 * d, s >= 1, j >= 0;
    }
    (p1 - j as i64, p2 + j as i64)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every product of two variables needs its own by (nonlinear_arith) assert, and each assert sees
    only its own `requires` (R1). impulse_bounds is W1 with a product in the divisor.
    small_impulse_no_gain is W2 with two squares. resolve is W3 with more products to bound.
H2. impulse_bounds: bound the divisor and the numerator, call lemma_fundamental_div_mod on them
    (R3), then cancel ed (R4). small_impulse_no_gain: write each new square times its mass as the
    old one plus j * (…), where the bracket is linear in j; then show that the two j * (…) add up
    to at most 0 (R6). equal_masses_swap: lemma_div_multiples_vanish(p1 - p2, divisor) (R7).
    resolve: |m2 * p1| <= P_MAX * M_MAX = 2^47, so d fits in i64, but (ed + en) * d does not (R2).
H3. impulse_bounds, last step:
        assert(s * j <= 2 * d) by (nonlinear_arith) requires (ed * s) * j <= ed * (2 * d), ed >= 1;
    small_impulse_no_gain:
        assert((p1 - j) * (p1 - j) * m2 == p1 * p1 * m2 + j * (m2 * j - 2 * (m2 * p1))) by (nonlinear_arith);
        the same for body 2, where the bracket is (m1 * j + 2 * (m1 * p2)); then the sum of the two
        j * (…) is <= 0, by (nonlinear_arith) requires j >= 0, (m1 + m2) * j <= 2 * (m2 * p1 - m1 * p2);
    equal_masses_swap, step 3:
        assert((ed + ed) * (m * p1 - m * p2) == (ed * (m + m)) * (p1 - p2)) by (nonlinear_arith);
    resolve: with k = ed + en and s = m1 + m2,
        let j = (k as i128 * d as i128) / (ed * s) as i128;
        and the result is (p1 - j as i64, p2 + j as i64).
*/
