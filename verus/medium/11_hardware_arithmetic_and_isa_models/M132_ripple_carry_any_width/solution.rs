// M132 | Ripple-carry adder at any width | 10-15 min | Seq<bool> induction, drop_first, spec tuples, =~=, nonlinear_arith [R33]
// GOAL
//   Bits are a Seq<bool>, least significant bit first. b2n(x) is 1 for true and 0 for false;
//   val(s) = b2n(s[0]) + 2 * val(s without its first bit), val(empty) = 0; pow2(n) = 2^n.
//   full_add(a, b, c) = (sum bit a xor b xor c, carry: at least two of a, b, c true).
//   ripple(a, b, cin) chains n = a.len() full adders from bit 0 up, each carry feeding the next,
//   and returns (sum bits, carry out). Prove, for every width n and all a, b of the same length n
//   (the `requires` a.len() == b.len()): the sum has n bits, and
//   val(sum) + b2n(carry out) * 2^n == val(a) + val(b) + b2n(cin).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ripple_correct
  The proof is an induction on the width that follows ripple's own recursion (R1).
  1. Split as ripple does: if a.len() == 0 { base } else { step }.
  2. Base. a and b are empty: both sides reduce to b2n(cin). Nothing to add.
  3. Step. Name the parts as ripple's body does (R2):
       let (s, c) = full_add(a[0], b[0], cin);                         bit 0 and its carry
       let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);   the tails' result
  4. Step. The induction hypothesis: call ripple_correct on the two tails with carry c (R1).
  5. Step. The result is seq![s] + rest. To unfold val on it, tell the verifier that dropping
     its first bit gives rest back (R3).
  6. Step. The carry-out term b2n(cout) * pow2(a.len()) is a product of two unknowns. Regroup it
     as 2 * (b2n(cout) * pow2(m)), m = a.len() - 1, with nonlinear_arith, giving pow2's
     unfolding as its `requires` (R4). The full adder's arithmetic needs no help.
  Checkpoints. Without the R1 call: "postcondition not satisfied" on both clauses. Without the
  R3 step or the R4 step: "postcondition not satisfied" on the value clause only.
  With the step first (if a.len() > 0 { … } else { … }) the base case fails instead, and R5
  fixes it there: see Traps in cheatsheet.md. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
spec fn b2n(x: bool) -> nat {
    if x { 1 } else { 0 }
}

spec fn val(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { b2n(s[0]) + 2 * val(s.drop_first()) }
}

spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

spec fn full_add(a: bool, b: bool, c: bool) -> (bool, bool) {
    (a ^ b ^ c, (a && b) || (c && (a ^ b)))
}

spec fn ripple(a: Seq<bool>, b: Seq<bool>, cin: bool) -> (Seq<bool>, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (Seq::empty(), cin)
    } else {
        let (s, c) = full_add(a[0], b[0], cin);
        let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);
        (seq![s] + rest, cout)
    }
}

proof fn ripple_correct(a: Seq<bool>, b: Seq<bool>, cin: bool)
    requires
        a.len() == b.len(),
    ensures
        ripple(a, b, cin).0.len() == a.len(),
        val(ripple(a, b, cin).0) + b2n(ripple(a, b, cin).1) * pow2(a.len() as nat)
            == val(a) + val(b) + b2n(cin),
    decreases a.len(),
// END SPEC
{
    if a.len() == 0 {
        // base: both sides reduce to b2n(cin)
    } else {
        let (s, c) = full_add(a[0], b[0], cin);
        let (rest, cout) = ripple(a.drop_first(), b.drop_first(), c);
        ripple_correct(a.drop_first(), b.drop_first(), c);
        // WHY: val peels the first bit; without this, val(seq![s] + rest) does not reach val(rest).
        assert((seq![s] + rest).drop_first() =~= rest);
        let m = (a.len() - 1) as nat;
        // WHY: the verifier does not regroup the product b2n(cout) * (2 * pow2(m)) by itself.
        assert(b2n(cout) * pow2(a.len() as nat) == 2 * (b2n(cout) * pow2(m))) by (nonlinear_arith)
            requires pow2(a.len() as nat) == 2 * pow2(m);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on the width the way ripple recurses: the lemma calls itself on the tails (R1, W1).
H2. Base first, with nothing to add. In the step, name full_add's outputs and the tails' result
    with tuple lets (R2), call the lemma on the tails with the new carry c, unfold val on
    seq![s] + rest (R3), and regroup the carry-out product (R4).
H3. After the two lets, with m = (a.len() - 1) as nat:
        ripple_correct(a.drop_first(), b.drop_first(), c);
        assert((seq![s] + rest).drop_first() =~= rest);
        assert(b2n(cout) * pow2(a.len() as nat) == 2 * (b2n(cout) * pow2(m))) by (nonlinear_arith)
            requires pow2(a.len() as nat) == 2 * pow2(m);
*/
