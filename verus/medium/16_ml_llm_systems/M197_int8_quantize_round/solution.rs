// M197 | Symmetric int8 quantization | 15-20 min | sign split before exec signed /, rounding by an offset, lemma_fundamental_div_mod, nonlinear_arith implications, clamp before a narrowing cast
// GOAL
//   Symmetric int8 quantization (the absmax scheme of LLM.int8()) stores a value x as a small
//   integer q, read back as dequant(q) = q * s for a per-tensor scale s >= 1. It rounds x / s to
//   the nearest integer and saturates at ±127, so -128 never appears and -q is always an int8
//   too. There are no floats: x and s are integers (fixed point), and rounding is stated
//   without a rounding function. quantizes(x, s, q) says:
//     -127 <= q <= 127;
//     in range, -127 * s <= x <= 127 * s: -s <= 2 * (x - q * s) <= s, an error of at most half
//       a step (a tie, an error of exactly half a step, 2 * (x - q * s) == ±s, may round
//       either way; for odd s there are no ties);
//     saturation: x > 127 * s gives q == 127, and x < -127 * s gives q == -127.
//   1. quantize_one(x, s) returns such a q for one value x, for 1 <= s <= 2^15, |x| <= 2^24.
//   2. quantize(x, s) does it for every entry of a Vec, with one scale for the whole tensor.
//   Model: one tensor of integer values and one per-tensor scale, one thread. |x| <= 2^24 keeps
//   every exec value inside i32.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

/* SKELETON · quantize_one
  1. Take the magnitude a = |x| with a sign split. `-x` cannot overflow: x >= -2^24.          R1
  2. Round a / s to the nearest integer m: add an offset to a, then divide by s. On a >= 0
     exec `/` on i32 is the spec's floor division (never divide the signed x: exec `/`
     truncates toward zero, which rounds negative values the wrong way). Work out the
     offset: with r = a % s, m should be a / s + 1 when 2 * r > s and a / s when 2 * r < s
     (2 * r == s may go either way). W1 does the same with a whole step for a ceiling.   R2, W1
  3. Link m to the dividend with the vstd lemma, called once on (a + offset, s). With it,
     and s == 2 * (s / 2) + s % 2 (a literal divisor: known for free), the in-range error
     bound is linear once m is known to survive the clamp: no assert beyond step 4's
     in-range implication.                                                                    R3
  4. Two nonlinear implication asserts, one per clamp case:                                  R4
       in range     a <= 127 * s ==> m <= 127, so the clamp in step 5 changes nothing.
                    `requires`: the lower half of step 3's sandwich (s * m <= the dividend),
                    s >= 1, and a bound on the offset in terms of s.
       saturating   a > 127 * s ==> m >= 127, so the clamp gives exactly 127.
                    `requires`: the upper half (the dividend < s * m + s), s >= 1, and the
                    offset is >= 0.
  5. Clamp: c = 127 if m > 127, else m. Now 0 <= c <= 127, so `as i8` is exact.               R5
  6. Put the sign back: -c for x < 0, else c, cast to i8. In the negative branch assert
     (-c) * s == -(c * s) by nonlinear_arith: the error for x is then minus the error for a.  R6
  Checkpoints. Without the step-3 lemma call: "requires not satisfied" on both step-4 asserts.
  Without the in-range assert: "postcondition not satisfied", tree
  ✘ 0 - old(s) <= 2 * (old(x) - q * old(s)) and ✘ 2 * (old(x) - q * old(s)) <= old(s).
  Without the saturating assert: the same two ✘ lines plus ✘ q == 127 and ✘ q == 0 - 127.
  Without the step-6 assert: "postcondition not satisfied" with the first two ✘ lines.
  With m = (x + offset) / s on the signed x and a clamp at ±127 (no step 1): "postcondition
  not satisfied", ✘ on both error-bound parts and both saturation parts, and no assert can
  fix it: x = -11, s = 4 gives m = -9 / 4 = -2 in exec code, while -3 is nearest.
*/
// BEGIN SPEC
spec fn quantizes(x: int, s: int, q: int) -> bool {
    &&& -127 <= q && q <= 127
    &&& -127 * s <= x && x <= 127 * s ==> -s <= 2 * (x - q * s) && 2 * (x - q * s) <= s
    &&& x > 127 * s ==> q == 127
    &&& x < -127 * s ==> q == -127
}

fn quantize_one(x: i32, s: i32) -> (q: i8)
    requires
        1 <= s,
        s <= 0x8000,
        -0x100_0000 <= x,
        x <= 0x100_0000,
    ensures
        quantizes(x as int, s as int, q as int),
// END SPEC
{
    let a: i32 = if x < 0 { -x } else { x };
    // WHY: a >= 0, so exec `/` (toward zero) is the floor division that the proof reasons about.
    let m: i32 = (a + s / 2) / s;
    proof {
        lemma_fundamental_div_mod((a + s / 2) as int, s as int);
    }
    // WHY: each implication puts its case left of ==>; nonlinear_arith sees only these requires.
    assert(a <= 127 * s ==> m <= 127) by (nonlinear_arith)
        requires s * m <= a + s / 2, s >= 1, s / 2 < s;
    assert(a > 127 * s ==> m >= 127) by (nonlinear_arith)
        requires a + s / 2 < s * m + s, s >= 1, s / 2 >= 0;
    let c: i32 = if m > 127 { 127 } else { m };
    if x < 0 {
        // WHY: the solver does not move a minus sign out of a product by itself.
        assert((-c) * s == -(c * s)) by (nonlinear_arith);
        (-c) as i8
    } else {
        c as i8
    }
}

/* SKELETON · quantize
  1. q starts as an empty Vec; one loop: for i in 0..x.len().                                W2
  2. Invariants. Inside the loop the `requires` are not known (loop isolation), and the call
     in step 3 needs them, so restate both:                                                   W2
       1 <= s, s <= 0x8000, and the bound on every x entry       restated from `requires`
       q.len() == i                                              where the next push lands
       every entry pushed so far is right: forall|k: int| 0 <= k < i ==> …
         (the second postcondition, with the bound x.len() replaced by i)
  3. Body: call quantize_one(x[i], s) and push its result. Its `ensures` at x[i] is what keeps
     the last invariant.                                                                      W2
  Checkpoints. Without the restated bounds on s: "precondition not satisfied" on the call,
  tree ✘ 1 <= s and ✘ s <= 32768 (one ✘ line per bound dropped). Without the bound on the x
  entries: the same error, tree ✘ 0 - 16777216 <= tmp% and ✘ tmp% <= 16777216, where tmp% is
  the call's argument x[i]. Without q.len() == i: "postcondition not satisfied" on
  q.len() == x.len(), and "invariant not satisfied at end of loop body" on the entries
  invariant (the push lands at an unknown index). Without the entries invariant:
  "postcondition not satisfied" on the forall, ✘ quantizes(old(x).view().index(i), old(s),
  q.view().index(i)).
*/
// BEGIN SPEC
fn quantize(x: &Vec<i32>, s: i32) -> (q: Vec<i8>)
    requires
        1 <= s,
        s <= 0x8000,
        forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
    ensures
        q.len() == x.len(),
        forall|i: int| 0 <= i < x.len() ==> quantizes(x[i] as int, s as int, q[i] as int),
// END SPEC
{
    let mut q: Vec<i8> = Vec::new();
    for i in 0..x.len()
        invariant
            1 <= s,
            s <= 0x8000,
            forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
            q.len() == i,
            forall|k: int| 0 <= k < i ==> quantizes(x[k] as int, s as int, q[k] as int),
    {
        let v = quantize_one(x[i], s);
        q.push(v);
    }
    q
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. quantize_one: work on a = |x| (R1), so that exec `/` is floor division (R2). Round with an
    offset as W1 does for a ceiling, but add half a step instead of a whole one less one. Then
    clamp (R5) and put the sign back (R6). quantize is W2 with quantize_one as its helper.
H2. The offset is s / 2: m = (a + s / 2) / s. lemma_fundamental_div_mod(a + s / 2, s) (R3)
    gives s * m <= a + s / 2 < s * m + s, and together with s == 2 * (s / 2) + s % 2 (free) that
    settles the in-range error bound by linear arithmetic, once the in-range clamp fact says
    m <= 127 (so c == m). Only the two clamp facts need nonlinear_arith (R4), each written as
    an implication with its case on the left.
H3. let a: i32 = if x < 0 { -x } else { x };
    let m: i32 = (a + s / 2) / s;
    proof { lemma_fundamental_div_mod((a + s / 2) as int, s as int); }
    assert(a <= 127 * s ==> m <= 127) by (nonlinear_arith)
        requires s * m <= a + s / 2, s >= 1, s / 2 < s;
    assert(a > 127 * s ==> m >= 127) by (nonlinear_arith)
        requires a + s / 2 < s * m + s, s >= 1, s / 2 >= 0;
    let c: i32 = if m > 127 { 127 } else { m };
    then -c (after assert((-c) * s == -(c * s)) by (nonlinear_arith);) or c, `as i8`.
    quantize: the push loop of W2, with the invariants of its SKELETON, step 2.
*/
