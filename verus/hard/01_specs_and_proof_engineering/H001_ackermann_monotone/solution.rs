// H001 | Ackermann monotonicity | 1-2 h | lexicographic decreases, induction on an interval, requires on lemma calls, lemma at a nested argument, lemma call order, unfolding chains
// GOAL
//   ack(m, n) is the Ackermann function on nat (as in M007): ack(0, n) = n + 1,
//   ack(m, 0) = ack(m - 1, 1), and ack(m, n) = ack(m - 1, ack(m, n - 1)) otherwise. pow2(n) is 2^n
//   as a recursion. Prove five facts: ack is strictly increasing in n (n1 < n2 ==> ack(m, n1) <
//   ack(m, n2)); one step right is at most one level up (ack(m, n + 1) <= ack(m + 1, n)); ack is
//   strictly increasing in m (ack(m, n) < ack(m + 1, n)); and the closed forms ack(2, n) == 2n + 3
//   and ack(3, n) + 3 == 2^(n + 3). The text order of the lemmas does not matter to Verus.
// BANNED: compute, compute_only, rlimit
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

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

spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}
// END SPEC

// MILESTONE (optional: change or delete)
proof fn lemma_ack_gt(m: nat, n: nat)
    ensures ack(m, n) > n,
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

// MILESTONE (optional: change or delete)
proof fn lemma_ack_succ(m: nat, n: nat)
    ensures ack(m, n) < ack(m, n + 1),
{
    if m > 0 {
        // WHY: ack(m, n + 1) unfolds to ack(m - 1, ack(m, n)); gt at that nested argument.
        lemma_ack_gt((m - 1) as nat, ack(m, n));
    }
}

/* SKELETON · lemma_ack_mono_n
  The two milestones above come first; this lemma and the later ones call them. The text order
  does not matter to Verus. A cycle of calls is one recursion and needs a decreases measure
  that every call in it lowers; here, prove bottom-up so that no cycle arises.                 R4
  1. lemma_ack_gt, ack(m, n) > n: M007's proof (decreases m, n, and one call per recursive
     call of ack).
  2. lemma_ack_succ, one step right. m == 0 is free. For m > 0, ack(m, n + 1) unfolds by itself
     to an ack(m - 1, _) at a nested argument: lemma_ack_gt there.
  3. Now this lemma: an induction on the upper end, after END SPEC: decreases n2,              R1
  4. One step below n2, from the milestone: that is the case n1 == n2 - 1.
  5. For n1 < n2 - 1, the induction hypothesis: the recursive call one below n2. Its `requires`
     is a goal at the call: open that case with an `if`.                                       R1
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause"
  (nothing is verified). Without the lemma_ack_succ call or without the recursive call:
  "postcondition not satisfied" on the ensures. The recursive call without its `if`:
  "precondition not satisfied" on the call. A call of lemma_ack_mono_n inside lemma_ack_succ
  (a cycle, and lemma_ack_succ has no decreases): "recursive function must have a decreases
  clause" on lemma_ack_succ.
*/
// BEGIN SPEC
proof fn lemma_ack_mono_n(m: nat, n1: nat, n2: nat)
    requires n1 < n2,
    ensures ack(m, n1) < ack(m, n2),
// END SPEC
    decreases n2,
{
    lemma_ack_succ(m, (n2 - 1) as nat);
    // WHY: the recursive call's `requires n1 < n2 - 1` is a goal; the `if` supplies it.
    if n1 < n2 - 1 {
        lemma_ack_mono_n(m, n1, (n2 - 1) as nat);
    }
}

/* SKELETON · lemma_ack_diag
  1. After END SPEC: decreases n, (an induction on n alone; m stays fixed).
  2. n == 0: ack(m + 1, 0) unfolds to ack(m, 1), the left side: nothing to add.
  3. n > 0: the right side unfolds by itself to ack(m, k) at a nested argument k (name it with a
     `let`). The goal then compares ack(m, _) at n + 1 and at k: lemma_ack_mono_n there, once
     n + 1 <= k is known.                                                                       W2
  4. n + 1 <= k takes two lemma calls: one puts an ack value at or below k, the other puts n
     below that same ack value.                                                            R3, W1
  5. lemma_ack_mono_n is strict: call it under an `if`. In the other case the goal already
     holds.                                                                                     R2
  Checkpoints. Without either call of step 4 or without the lemma_ack_mono_n call:
  "postcondition not satisfied" on the ensures (the `if` then skips the call; it does not report
  it). The lemma_ack_mono_n call without its `if`: "precondition not satisfied" on the call.
  Without the decreases line: "recursive function must have a decreases clause".
*/
// BEGIN SPEC
proof fn lemma_ack_diag(m: nat, n: nat)
    ensures ack(m, n + 1) <= ack(m + 1, n),
// END SPEC
    decreases n,
{
    if n > 0 {
        let k = ack(m + 1, (n - 1) as nat);
        lemma_ack_diag(m, (n - 1) as nat);
        lemma_ack_gt(m, n);
        // WHY: mono_n is strict; when n + 1 == k the goal holds as it stands.
        if n + 1 < k {
            lemma_ack_mono_n(m, n + 1, k);
        }
    }
}

/* SKELETON · lemma_ack_mono_m
  No induction: a strict step, then a non-strict one (the chain of M007's W1).
  1. A strict step from ack(m, n) to a neighbour, from a lemma above.
  2. A non-strict step from that neighbour to ack(m + 1, n), from another lemma above.
  Checkpoints. Without either of the two calls: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_ack_mono_m(m: nat, n: nat)
    ensures ack(m, n) < ack(m + 1, n),
// END SPEC
{
    lemma_ack_succ(m, n);
    lemma_ack_diag(m, n);
}

// MILESTONE (optional: change or delete)
proof fn lemma_ack_one(n: nat)
    ensures ack(1, n) == n + 2,
    decreases n,
{
    if n == 0 {
        assert(ack(0, 1) == 2);
    } else {
        lemma_ack_one((n - 1) as nat);
        assert(ack(0, ack(1, (n - 1) as nat)) == ack(1, (n - 1) as nat) + 1);
    }
}

/* SKELETON · lemma_ack_two
  The milestone above first: M007's closed form ack(1, n) == n + 2 (an induction on n, with an
  assert for each ack(0, _) left after one unfolding).
  1. After END SPEC: decreases n,
  2. n == 0: ack(2, 0) unfolds to ack(1, 1): lemma_ack_one at 1.
  3. n > 0: ack(2, n) unfolds to an ack(1, _) at a nested argument. The induction hypothesis
     gives that argument's value, and lemma_ack_one at the nested argument gives the rest.      W1
  Checkpoints. Without any one of the three calls: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_ack_two(n: nat)
    ensures ack(2, n) == 2 * n + 3,
// END SPEC
    decreases n,
{
    if n == 0 {
        lemma_ack_one(1);
    } else {
        lemma_ack_two((n - 1) as nat);
        lemma_ack_one(ack(2, (n - 1) as nat));
    }
}

/* SKELETON · lemma_ack_three
  1. After END SPEC: decreases n,
  2. n == 0: ack(3, 0) unfolds to ack(2, 1): lemma_ack_two at 1 gives 5. The right side
     pow2(3) is 8, but each pow2 term unfolds one level only: assert pow2(0), pow2(1) and
     pow2(2) in that order (each is 2 * the one before); pow2(3) then follows by itself.        R5
  3. n > 0: lemma_ack_two's step one level up: the induction hypothesis, and lemma_ack_two at
     the nested argument. pow2(n + 3) == 2 * pow2(n + 2) unfolds by itself.                     W1
  Checkpoints. Without the lemma_ack_two call of step 2, or a call of step 3: "postcondition not
  satisfied" on the ensures. Without the pow2(0) assert: "assertion failed" on the pow2(1)
  assert; without the pow2(1) assert: "assertion failed" on the pow2(2) assert; without the
  pow2(2) assert: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn lemma_ack_three(n: nat)
    ensures ack(3, n) + 3 == pow2(n + 3),
// END SPEC
    decreases n,
{
    if n == 0 {
        lemma_ack_two(1);
        // WHY: each pow2 term unfolds one level; pow2(3) == 8 needs the levels below it first.
        assert(pow2(0) == 1);
        assert(pow2(1) == 2);
        assert(pow2(2) == 4);
    } else {
        lemma_ack_three((n - 1) as nat);
        lemma_ack_two(ack(3, (n - 1) as nat));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the lemmas bottom-up: gt, succ, mono_n, diag, mono_m, one, two, three; each calls only
    lemmas before it (R4). A strict lemma with `requires a < b` is called under `if a < b` (R1,
    R2). Each closed form calls the level below it at the nested argument (W1).
H2. succ: lemma_ack_gt at (m - 1, ack(m, n)). mono_n: decreases n2; lemma_ack_succ at n2 - 1,
    then the recursive call at (m, n1, n2 - 1) when n1 < n2 - 1 (R1). diag: decreases n; for
    n > 0, k = ack(m + 1, n - 1); the hypothesis at n - 1 gives ack(m, n) <= k and lemma_ack_gt
    at (m, n) gives ack(m, n) > n (R3, W1). mono_m: succ, then diag. two and three: the
    hypothesis, then the level below at ack(_, n - 1) (W1); three, n == 0: the chain of R5.
H3. diag, n > 0:   let k = ack(m + 1, (n - 1) as nat); lemma_ack_diag(m, (n - 1) as nat);
                   lemma_ack_gt(m, n); if n + 1 < k { lemma_ack_mono_n(m, n + 1, k); }
    three, n > 0:  lemma_ack_three((n - 1) as nat); lemma_ack_two(ack(3, (n - 1) as nat));
*/
