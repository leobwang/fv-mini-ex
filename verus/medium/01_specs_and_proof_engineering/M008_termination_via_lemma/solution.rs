// M008 | Digits: termination by a lemma | 15-20 min | decreases when via, #[via_fn], nonlinear_arith, induction
// GOAL
//   ndigits(n, b) is the number of digits of n in base b. Its recursive call is at n / b, and
//   n / b < n is a fact about division by a variable that Verus does not prove by itself. So the
//   definition says `when b >= 2` (for b < 2 the value is left unspecified) and `via
//   ndigits_decreases`: prove the decrease in the body of that proof fn. Then prove that n has
//   d = ndigits(n, b) digits: b^(d-1) <= n < b^d for n >= 1, where b^k is pow(b, k).
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · ndigits_decreases
  Verus checks ndigits' termination goal "n / b < n" for its recursive call at the END of this
  body, under the call's branch condition n >= b. The body supplies the fact.                  R2
  1. The body's context has the `when` condition b >= 2, but not the branch condition: open the
     same branch with `if n >= b { … }` (an implication n >= b ==> … works as well).             R2
  2. Inside it, assert the decrease of the argument. Division by a variable needs
     nonlinear_arith, and that block sees only the facts listed in its own `requires`.           R1
  Checkpoints. Without step 2: "could not prove termination" on the recursive call
  `ndigits(n / b, b)`. Step 2 without the `if` around it: "requires not satisfied" on the
  nonlinear_arith `requires` (n >= b is not known there).
*/
// BEGIN SPEC
spec fn pow(b: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { b * pow(b, (k - 1) as nat) }
}

spec fn ndigits(n: nat, b: nat) -> nat
    decreases n
    when b >= 2
    via ndigits_decreases
{
    if n < b { 1 } else { 1 + ndigits(n / b, b) }
}

#[via_fn]
proof fn ndigits_decreases(n: nat, b: nat)
// END SPEC
{
    // WHY: the body does not know the call's branch condition n >= b; the `if` supplies it.
    if n >= b {
        assert(n / b < n) by (nonlinear_arith) requires n >= b, b >= 2;
    }
}

/* SKELETON · lemma_ndigits_bound
  An induction that follows ndigits' own recursion: one recursive call, at n / b.
  1. After END SPEC, before `{`: decreases n, — this lemma proves its own decrease; the via fn
     cannot be reused for it.                                                                   R3
  2. Branch as ndigits does. n < b: ndigits(n, b) == 1, and the goal needs the value of
     pow(b, 1). The assert the goal needs is pow(b, 1) in the body's form, b * 1; the plain
     pow(b, 1) == b fails. Assert pow(b, 0) == 1 just before it: the finished proof verifies
     without that line, but then the pow(b, 1) assert fails while the step case is unfinished.  R4
  3. n >= b: name m = n / b. Before the call, prove 1 <= m < n with nonlinear_arith (R1):
     m < n is the call's termination goal, 1 <= m its `requires`.                               R3
  4. The call at (m, b) is the induction hypothesis: pow(b, d - 1) <= m < pow(b, d) with
     d = ndigits(m, b).                                                                         R3
  5. ndigits(n, b) == d + 1 and pow(b, d + 1) == b * pow(b, d) unfold by themselves. One
     nonlinear_arith step gives both bounds for n. List in its `requires` the facts it uses:
     m == n / b, the two IH bounds, and pow(b, d) unfolded one level (b >= 2 is not needed).    R1
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause"
  (nothing is verified). Without the assert of step 3: "could not prove termination" and
  "precondition not satisfied" on the call. Without the pow(b, 1) assert of step 2:
  "postcondition not satisfied" on n < pow(b, ndigits(n, b)); with pow(b, 1) == b in its place:
  "assertion failed" on it. Without the pow(b, 0) assert and without the IH bound
  pow(b, d - 1) <= m in step 5: "assertion failed" on the pow(b, 1) assert as well as on step 5.
  Without any one of the four facts in step 5's `requires`: "assertion failed" on that step.
*/
// BEGIN SPEC
proof fn lemma_ndigits_bound(n: nat, b: nat)
    requires
        b >= 2,
        n >= 1,
    ensures
        pow(b, (ndigits(n, b) - 1) as nat) <= n,
        n < pow(b, ndigits(n, b)),
// END SPEC
    decreases n,
{
    if n < b {
        // WHY: `pow(b, 1) == b` is not proved directly; the body's form `b * 1` is. The inner
        // level first keeps that assert from depending on the rest of the function.
        assert(pow(b, 0) == 1);
        assert(pow(b, 1) == b * 1);
    } else {
        let m = n / b;
        assert(1 <= m < n) by (nonlinear_arith) requires n >= b, b >= 2, m == n / b;
        lemma_ndigits_bound(m, b);
        let d = ndigits(m, b);
        assert(pow(b, d) <= n < b * pow(b, d)) by (nonlinear_arith)
            requires
                m == n / b,
                pow(b, d) == b * pow(b, (d - 1) as nat),
                pow(b, (d - 1) as nat) <= m,
                m < pow(b, d),
        ;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ndigits_decreases has no ensures: Verus checks the termination goal of ndigits' recursive
    call at the end of its body, under that call's branch (R2). lemma_ndigits_bound is an
    induction with one recursive call at n / b, which needs its own decrease proof (R3).
H2. Via body: if n >= b, assert n / b < n by nonlinear_arith, with b >= 2 and n >= b in its
    requires (R1, R2). Lemma: decreases n; the base case n < b asserts the value of pow(b, 1)
    (R4); otherwise prove 1 <= n / b < n, call the lemma at n / b, and finish with one
    nonlinear_arith step (W1 has the same shape on rise).
H3. Via body:  if n >= b { assert(n / b < n) by (nonlinear_arith) requires n >= b, b >= 2; }
    Lemma base:  assert(pow(b, 0) == 1); assert(pow(b, 1) == b * 1);
    Lemma step, with m = n / b and d = ndigits(m, b), after the call lemma_ndigits_bound(m, b):
      assert(pow(b, d) <= n < b * pow(b, d)) by (nonlinear_arith)
          requires m == n / b, pow(b, d) == b * pow(b, (d - 1) as nat),
              pow(b, (d - 1) as nat) <= m, m < pow(b, d);
*/
