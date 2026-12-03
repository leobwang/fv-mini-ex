// M007 | Ackermann grows | 10-15 min | lexicographic decreases, nested induction
// GOAL
//   Prove ack(m, n) > n for all m, n, and the closed form ack(1, n) == n + 2.
//   The recursive calls in ack decrease (m, n) lexicographically; so must your proof's.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_ack_gt
  1. After END SPEC, before the body: decreases m, n, (the same measure as ack's).            R1
  2. Follow ack's three branches. m == 0: ack(0, n) == n + 1 unfolds by itself; nothing to add.
  3. m > 0, n == 0: ack(m, 0) is ack(m - 1, 1). One recursive call, the induction hypothesis
     at (m - 1, 1): the first argument drops, so the second may be anything.                   R2
  4. m > 0, n > 0: ack(m, n) is ack(m - 1, k) with k = ack(m, n - 1). Two recursive calls:
       inner, at (m, n - 1): gives k > n - 1                                                   R2
       outer, at (m - 1, k): its second argument is the spec value k; gives ack(m - 1, k) > k  R3
     The two facts chain to ack(m, n) > n (W1 chains two calls the same way).
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause"
  (an error before verification: nothing is verified). With `decreases m,` only: "could not
  prove termination" on the inner call. Without any one of the three calls: "postcondition not
  satisfied" on the ensures.
*/
// BEGIN SPEC
spec fn ack(m: nat, n: nat) -> nat
    decreases m, n,
{
    if m == 0 {
        n + 1
    } else if n == 0 {
        ack((m - 1) as nat, 1)
    } else {
        ack((m - 1) as nat, ack(m, (n - 1) as nat))
    }
}

proof fn lemma_ack_gt(m: nat, n: nat)
    ensures ack(m, n) > n,
// END SPEC
    decreases m, n,
{
    if m > 0 {
        if n == 0 {
            lemma_ack_gt((m - 1) as nat, 1);
        } else {
            lemma_ack_gt(m, (n - 1) as nat);
            lemma_ack_gt((m - 1) as nat, ack(m, (n - 1) as nat));
        }
    }
}

/* SKELETON · lemma_ack_one
  1. After END SPEC: decreases n, (an induction on n alone, like W2).
  2. n == 0: ack(1, 0) unfolds to ack(0, 1), which is not unfolded again: assert its value.     R4
  3. n > 0: the induction hypothesis at n - 1 (R2). Then ack(1, n) unfolds to ack(0, k) with
     k = ack(1, n - 1), and ack(0, k) is not unfolded again: assert what it equals.            R4
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause".
  Without either assert, or without the recursive call: "postcondition not satisfied" on the
  ensures.
*/
// BEGIN SPEC
proof fn lemma_ack_one(n: nat)
    ensures ack(1, n) == n + 2,
// END SPEC
    decreases n,
{
    if n == 0 {
        assert(ack(0, 1) == 2);
    } else {
        lemma_ack_one((n - 1) as nat);
        assert(ack(0, ack(1, (n - 1) as nat)) == ack(1, (n - 1) as nat) + 1);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the three branches of ack: each branch that calls ack on a smaller pair needs one
    recursive call of your lemma at that pair (R2). The m == 0 case is free. In lemma_ack_one,
    every ack(0, _) that appears after one unfolding needs an assert (R4).
H2. decreases m, n (R1). For m > 0, n > 0: ack(m, n) = ack(m-1, k) with k = ack(m, n-1). You need
    k > n - 1 (inner call, R2) and ack(m-1, k) > k (outer call at the spec value k, R3), chained
    as in W1. lemma_ack_one is an induction on n alone (decreases n), shaped like W2.
H3. The outer call: lemma_ack_gt((m - 1) as nat, ack(m, (n - 1) as nat));
    lemma_ack_one, n > 0, after the call lemma_ack_one((n - 1) as nat):
      assert(ack(0, ack(1, (n - 1) as nat)) == ack(1, (n - 1) as nat) + 1);
    and for n == 0 the same kind of assert at ack(0, 1).
*/
