// E079 | A calc chain | 2-3 min | calc!, mixed (==)/(<=) steps, lemma requires in a step block
// GOAL
//   pow2(n) is 2^n as a recursive spec fn. Two lemmas about it are given, proved:
//   lemma_pow2_add(a, b) ensures pow2(a + b) == pow2(a) * pow2(b), and lemma_pow2_mono(a, b)
//   requires a <= b and ensures pow2(a) <= pow2(b). Prove pow2(n) * pow2(n) <= pow2(2 * n + k)
//   for n, k: nat as a calc! chain with top relation (<=): an (==) step, then a (<=) step, each
//   justified by one lemma call in its own block.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::calc_macro::calc;

verus! {

// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_add(a: nat, b: nat)
    ensures pow2(a + b) == pow2(a) * pow2(b),
    decreases b,
{
    if b > 0 {
        let p = pow2(a);
        let q = pow2((b - 1) as nat);
        lemma_pow2_add(a, (b - 1) as nat);
        assert(p * (2 * q) == 2 * (p * q)) by (nonlinear_arith);
    } else {
        assert(pow2(a) * 1 == pow2(a));
    }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires a <= b,
    ensures pow2(a) <= pow2(b),
    decreases b,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}
// END SPEC

/* SKELETON · square_le
  1. Write a calc! chain with top relation (<=) through three terms: pow2(n) * pow2(n), then
     pow2(2 * n), then pow2(2 * n + k). Each step gets its own relation and its own block.      R1
  2. Step 1 is an equality: mark it (==). In its block, call lemma_pow2_add at the split
     a + b of the exponent 2 * n.                                                              R1
  3. Step 2 is an inequality: mark it (<=). In its block, call lemma_pow2_mono with the two
     exponents; its requires a <= b becomes a goal at the call.                                R2
  Checkpoints. Without the lemma_pow2_add call: "assertion failed" on the calc!, and the note
  under it shows the (==) step, clip(nat, pow2(n) * pow2(n)) == pow2(clip(nat, 2 * n)).
  Without the lemma_pow2_mono call: the same error, with the (<=) step in the note,
  pow2(clip(nat, 2 * n)) <= pow2(clip(nat, clip(nat, 2 * n) + k)). With lemma_pow2_mono(2 * n, k):
  "precondition not satisfied" at the call (k may be below 2 * n).
*/
// BEGIN SPEC
proof fn square_le(n: nat, k: nat)
    ensures pow2(n) * pow2(n) <= pow2(2 * n + k),
// END SPEC
{
    calc! {
        (<=)
        pow2(n) * pow2(n); (==) {
            lemma_pow2_add(n, n);
        }
        pow2(2 * n); (<=) {
            lemma_pow2_mono(2 * n, 2 * n + k);
        }
        pow2(2 * n + k);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three terms, two steps: pow2(n) * pow2(n) == pow2(2 * n) <= pow2(2 * n + k). Each step's
    relation goes just before its block (R1).
H2. 2 * n is n + n, so step 1 is lemma_pow2_add at (n, n) (R1). Step 2 compares the exponents
    2 * n and 2 * n + k, and 2 * n <= 2 * n + k holds for any k: nat, so lemma_pow2_mono's
    requires is met (R2).
H3. calc! { (<=) pow2(n) * pow2(n); (==) { lemma_pow2_add(n, n); } pow2(2 * n); (<=) { … }
    pow2(2 * n + k); }
*/
