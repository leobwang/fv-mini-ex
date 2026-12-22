// M277 | Periodic box: wrap and minimum image | 15-20 min | exec % (truncating) vs spec % (Euclidean), lemma_fundamental_div_mod and its converse, nonlinear_arith, exists with a computed witness, assert forall over all images
// GOAL
//   Molecular dynamics simulates a small box of particles as if it were a piece of an endless
//   material: the box is repeated without end in every direction ("periodic boundary conditions").
//   Here is one axis of it. The box has length l, and every particle has copies ("images") at all
//   positions x + k * l, for every integer k: that is the spec fn `image(x, l, k)`.
//   All lengths are fixed-point numbers in an i64: the integer n stands for n / 0x1_0000 angstrom
//   (1 angstrom = 10^-10 m). Implement two functions, for every i64 position or difference:
//     wrap        the image of x inside the box, 0 <= r < l. In spec code this is x % l, because `%`
//                 on int is never negative for l > 0: -3 % 10 == 7. Exec `%` on i64 has the sign of
//                 x instead: -3 % 10 is -3. So a particle that leaves on the left would stay outside.
//     min_image   dx is the difference of two particle positions. Forces use the NEAREST image of the
//                 other particle (the "minimum-image convention"): the image d of dx with the
//                 smallest |d| (abs in the spec) among ALL images, for every integer k. l is even. At
//                 exactly half a box, l/2 and -l/2 are equally near, and the answer is l/2.
//   Example, l = 10: wrap(-3) = 7, wrap(23) = 3; min_image(7) = -3 (the image k = -1),
//   min_image(-12) = -2, min_image(5) = 5, min_image(-5) = 5.
//   Banned: checked_rem_euclid and checked_div_euclid, whose specs return the answer outright.
// BANNED: checked_rem_euclid, checked_div_euclid
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse_mod};

verus! {

/* SKELETON · wrap
  1. m = x % l in exec code, and the result r: m, or m moved up by one box when m is negative.   R1
     Now 0 <= r < l is known. What is missing is that r is the spec's x % l.
  2. For x > 0 nothing more is needed. The rest is a `proof { }` block for x <= 0 (x == 0 needs it
     too):                                                                                       R1
       a. Verus knows m through -x, which is not negative: apply the lemma to -x and l. With the
          quotient q = (-x) / l it says what -x is, and so what x is.                            R2
       b. Name the quotient k of x itself, with x == k * l + r: one value when m is negative,
          another one when m is 0. Both come from q (W1 has such a pair).                        W1
       c. Multiply out k * l for the two values of k, one fact each.                             R4
       d. The converse lemma with k and r: r is x % l.                                           R3
  Checkpoints.
  - Only `x % l` as the body: "postcondition not satisfied" on both clauses.
  - With (x % l + l) % l, the usual idiom, as the body: "possible arithmetic underflow/overflow" on
    the sum (for l > 2^62 it really overflows), and "postcondition not satisfied" as in the next line.
  - Without the whole proof block: "postcondition not satisfied" on the x as int % l as int clause.
  - With `x < 0` in place of `x <= 0`: the same error. The case x == 0 is missing.
  - Without step a, or without one of the two facts of step c: "precondition not satisfied" at the
    call of the converse lemma, with ✘ on x == k * l + r in the tree.
  - Without step d: "postcondition not satisfied" on the x as int % l as int clause.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// The distance of x from 0.
spec fn abs(x: int) -> int {
    if x < 0 { -x } else { x }
}

// The k-th periodic image of x: x moved by k boxes of length l. k may be negative.
spec fn image(x: int, l: int, k: int) -> int {
    x + k * l
}

fn wrap(x: i64, l: i64) -> (r: i64)
    requires
        l >= 1,
    ensures
        0 <= r < l,
        r == x as int % l as int,
// END SPEC
{
    let m = x % l;
    let r = if m < 0 { m + l } else { m };
    proof {
        // WHY: for x > 0 exec and spec `%` agree. Verus does not see x == 0 by itself, so it goes here.
        if x <= 0 {
            lemma_fundamental_div_mod(-x, l as int);
            let q = (-x) / (l as int);
            assert((-q) * l == -(l * q)) by (nonlinear_arith);
            assert((-q - 1) * l == -(l * q) - l) by (nonlinear_arith);
            let k = if m < 0 { -q - 1 } else { -q };
            lemma_fundamental_div_mod_converse_mod(x as int, l as int, k, r as int);
        }
    }
    r
}

/* SKELETON · min_image
  1. r = wrap(dx, l), the image in 0 ..= l - 1. The result d is r, or the image one box to the left
     of r when r is more than half a box. The range clause is then known.
  2. In a `proof { }` block, first the witness of the `exists` clause:
       a. With the quotient q = dx / l (in spec code) the lemma says what dx is.                 R2
       b. Name k0, the number of the image that d is: one value for each of the two cases.       W2
       c. Multiply out k0 * l for the two values, one fact each.                                 R4
       d. Say that d is image k0.                                                                R6
  3. Then the `forall` clause: no image is nearer to 0 than d. For an arbitrary k:               R7
       a. Let j = k - k0: image k lies j boxes away from d. Multiply out j * l. The solver mode
          of R4 does not see your `let`: list j == k - k0 after `requires`.                      R4, R5
       b. For j == 0 it is d itself. For j >= 1 the move j * l is at least one whole box to the
          right, for j <= -1 at least one to the left: one product inequality each.              R5
          As |d| <= l/2, a move by l or more ends at a distance of at least l/2.
  Checkpoints.
  - Only wrap(dx, l) as the body: "postcondition not satisfied" on the range clause (and on others).
  - With `>=` in place of `>` in steps 1 and 2b: "postcondition not satisfied" on the range clause,
    with ✘ on its `<` half in the tree: d can be -l/2. The other two clauses still hold.
  - Without the whole proof block: "postcondition not satisfied" on the `exists` clause and on the
    `forall` clause.
  - Without step 2a, or without a fact of step 2c: "assertion failed" on step 2d.
  - Without step 2d: "postcondition not satisfied" on the `exists` clause.
  - Without step 3a, or without a fact of step 3b: "assertion failed" on the `assert forall`.
  - With step 3a written for j * l but without its `requires`: "assertion failed" on that step.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn min_image(dx: i64, l: i64) -> (d: i64)
    requires
        l >= 2,
        l % 2 == 0,
    ensures
        -(l / 2) < d <= l / 2,
        exists|k: int| d == #[trigger] image(dx as int, l as int, k),
        forall|k: int| abs(d as int) <= abs(#[trigger] image(dx as int, l as int, k)),
// END SPEC
{
    let r = wrap(dx, l);
    let d = if r > l / 2 { r - l } else { r };
    proof {
        lemma_fundamental_div_mod(dx as int, l as int);
        let q = dx as int / l as int;
        assert((-q) * l == -(l * q)) by (nonlinear_arith);
        assert((-q - 1) * l == -(l * q) - l) by (nonlinear_arith);
        let k0 = if r > l / 2 { -q - 1 } else { -q };
        assert(d == image(dx as int, l as int, k0));
        assert forall|k: int| abs(d as int) <= abs(#[trigger] image(dx as int, l as int, k)) by {
            let j = k - k0;
            assert(j * l == k * l - k0 * l) by (nonlinear_arith) requires j == k - k0;
            if j >= 1 {
                assert(j * l >= l) by (nonlinear_arith) requires j >= 1, l >= 1;
            } else if j <= -1 {
                assert(j * l <= -l) by (nonlinear_arith) requires j <= -1, l >= 1;
            }
        }
    }
    d
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. wrap: add l when the exec remainder is negative, then prove that you found the spec's remainder by
    naming the quotient (R3), as in W1. min_image: wrap first, then choose between r and r - l. In its
    proof the witness comes first (R6), and the `forall` compares image k with that witness (R7).
H2. wrap, for x <= 0: with q = (-x) / l the lemma (R2) gives -x == l * q + (-x) % l, and m is
    -((-x) % l). So x == (-q) * l when m == 0, and x == (-q - 1) * l + (m + l) when m < 0.
    min_image: dx == l * q + r with q = dx / l, so r is image -q and r - l is image -q - 1. For any
    other image, j = k - k0 is at least 1 or at most -1, so j * l >= l or j * l <= -l (R5).
H3. In both functions (R4):
        assert((-q) * l == -(l * q)) by (nonlinear_arith);
        assert((-q - 1) * l == -(l * q) - l) by (nonlinear_arith);
    wrap:      let k = if m < 0 { -q - 1 } else { -q };
               lemma_fundamental_div_mod_converse_mod(x as int, l as int, k, r as int);
    min_image: let k0 = if r > l / 2 { -q - 1 } else { -q };
               assert(d == image(dx as int, l as int, k0));
               inside the assert forall: let j = k - k0;
               assert(j * l == k * l - k0 * l) by (nonlinear_arith) requires j == k - k0;
               if j >= 1 { assert(j * l >= l) by (nonlinear_arith) requires j >= 1, l >= 1; }
               and the mirrored fact for j <= -1.
*/
