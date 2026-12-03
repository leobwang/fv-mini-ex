// M027 | GCD by Euclid | 15-20 min | recursive spec, % reasoning, vstd div_mod lemmas [R13]
// GOAL
//   Compute gcd(a, b) with Euclid's loop, prove it equals the recursive spec, and prove the
//   result really divides both inputs.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

/* SKELETON · gcd_iter
  1. Euclid's loop: x, y start at a, b; `while y != 0`, one step per pass (t = x % y; x = y;
     y = t), with `decreases y` (x % y < y is known when y != 0).
  2. Invariant: the gcd of the current pair is the gcd of the inputs, the shape
     gcd(x, y) == gcd(a, b) (with the casts to nat). gcd unfolds one level by itself, which is
     one pass; at y == 0 the base case makes it x == gcd(a, b).                               R1
     (x > 0 may be kept too; it is not needed once step 4 gives gcd(a, b) > 0.)
  3. The divisibility needs induction, so it goes in a helper proof fn of your own, outside the
     spec, by induction following gcd's recursion: lemma_gcd_divides(a: nat, b: nat) with
     requires a > 0, ensures "gcd(a, b) > 0 and it divides a and b" (as % == 0), decreases b. R2
       b == 0: nothing to write (gcd(a, 0) is a; a % a == 0 and 0 % a == 0 are known).
       b != 0: r = a % b; the hypothesis at (b, r) gives g = gcd(b, r) > 0 dividing b and r.  R2
         Call R3 three times: a by b, b by g, r by g (each gives x == d * (x / d) + x % d).   R3
         Then a is g times a k built from b / g, a / b and r / g (exact k in H3): one
         nonlinear_arith assert. Its requires use the PLAIN forms a == b * (a / b) + r,
         b == g * (b / g), r == g * (r / g) (the % g terms are 0 by the hypothesis; R3's
         form with + x % d there fails), and k's definition.                                  R4
         (k * g) % g == 0 finishes a % g == 0; b % g == 0 is the hypothesis.                  R5
  4. After the loop, call the lemma once on the INPUTS: proof { … (a as nat, b as nat); }.    R6
  Checkpoints. Without the gcd invariant: "postcondition not satisfied" on
  `r == gcd(a as nat, b as nat)` (and on `a % r == 0`). Without the R6 call: "postcondition not
  satisfied" on `a % r == 0` and `b % r == 0`. In the lemma: without the recursive call,
  "precondition not satisfied" on the lemma_fundamental_div_mod calls with divisor g (g != 0 is
  unknown); without one of the three R3 calls, "requires not satisfied" on the nonlinear_arith
  assert; without the nonlinear_arith assert or the R5 call, "postcondition not satisfied" on
  `a % gcd(a, b) == 0`. Without `decreases y`: "loop must have a decreases clause".
*/
// BEGIN SPEC
spec fn gcd(a: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 { a } else { gcd(b, a % b) }
}

fn gcd_iter(a: u64, b: u64) -> (r: u64)
    requires a > 0,
    ensures
        r == gcd(a as nat, b as nat),
        r > 0,
        a % r == 0,
        b % r == 0,
// END SPEC
{
    let mut x = a;
    let mut y = b;
    while y != 0
        invariant
            x > 0,
            gcd(x as nat, y as nat) == gcd(a as nat, b as nat),
        decreases y,
    {
        let t = x % y;
        x = y;
        y = t;
    }
    proof { lemma_gcd_divides(a as nat, b as nat); }
    x
}

proof fn lemma_gcd_divides(a: nat, b: nat)
    requires a > 0,
    ensures
        gcd(a, b) > 0,
        a % gcd(a, b) == 0,
        b % gcd(a, b) == 0,
    decreases b,
{
    if b == 0 {
    } else {
        let r = a % b;
        lemma_gcd_divides(b, r);
        let g = gcd(b, r);
        lemma_fundamental_div_mod(a as int, b as int);
        lemma_fundamental_div_mod(b as int, g as int);
        lemma_fundamental_div_mod(r as int, g as int);
        let k = (b / g) * (a / b) + r / g;
        assert(a == k * g) by (nonlinear_arith)
            requires a == b * (a / b) + r, b == g * (b / g), r == g * (r / g), k == (b / g) * (a / b) + r / g;
        lemma_mod_multiples_basic(k as int, g as int);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop part is easy (R1): the invariant is "gcd of the current pair == gcd of the inputs".
    The divisibility part needs its own lemma, by induction following gcd's recursion (R2), called
    once after the loop (R6).
H2. Lemma on (a, b), decreasing b. Base: gcd(a, 0) = a divides a and 0. Step: with
    g = gcd(b, a % b), the hypothesis (R2) gives g > 0, g | b and g | a % b. Write a = b*(a/b) + a%b,
    b = g*(b/g) and a%b = g*((a%b)/g) (R3), factor g out of a by nonlinear_arith (R4), then R5.
    W1 in the guide is the same pattern in the other direction (g | x and g | d, so g | x - d).
H3. proof fn lemma_gcd_divides(a: nat, b: nat) requires a > 0
        ensures gcd(a, b) > 0, a % gcd(a, b) == 0, b % gcd(a, b) == 0 decreases b
    Step: k = (b/g)*(a/b) + (a%b)/g, prove a == k * g by (nonlinear_arith),
    then lemma_mod_multiples_basic(k, g). Loop invariant: x > 0, gcd(x, y) == gcd(a, b).
*/
