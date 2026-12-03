// M016 | Digit sum | 10-15 min | recursion on n / 10, loop invariant, overflow bound by lemma
// GOAL
//   Compute the decimal digit sum of n with a loop. The accumulator must never overflow, which
//   you justify with a small lemma of your own.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · digit_sum_loop
  1. Outside the spec, a lemma of your own: a proof fn that bounds digit_sum(n) by n, proved by
     induction on n / 10 (it calls itself on n / 10 when n > 0).                               R1
  2. At the start of digit_sum_loop, call the lemma on n inside a proof block.                 R2
  3. Two variables, m: u64 = n (the digits still to add) and s: u64 = 0 (their sum so far), and
     one loop `while m > 0` with `decreases m`. The body adds the last digit m % 10 to s, then
     divides m by 10. (% 10 and / 10 by a literal are linear: the verifier handles them.)
  4. Invariants:
       done + todo == total: s plus the digit sum of m is the digit sum of n                   R3
       the lemma's fact, restated: facts proved before the loop are not known inside it        R4
         (enough for overflow: s + m % 10 <= s + digit_sum(m) == digit_sum(n) <= n < 2^64)
  5. After the loop m == 0 and digit_sum(0) == 0, so s is the answer: return it.
  Checkpoints. Without the R2 call: "invariant not satisfied before loop" on the restated fact.
  Without the R4 invariant: "possible arithmetic underflow/overflow" on the addition. Without the
  R3 invariant: "postcondition not satisfied" and the same overflow. Without the recursive call
  in the lemma: "postcondition not satisfied" on the lemma's ensures.
*/
// BEGIN SPEC
spec fn digit_sum(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n % 10 + digit_sum(n / 10) }
}

fn digit_sum_loop(n: u64) -> (r: u64)
    ensures r == digit_sum(n as nat),
// END SPEC
{
    proof { lemma_digit_sum_le(n as nat); }
    let mut m: u64 = n;
    let mut s: u64 = 0;
    while m > 0
        invariant
            s + digit_sum(m as nat) == digit_sum(n as nat),
            digit_sum(n as nat) <= n,
        decreases m,
    {
        s = s + m % 10;
        m = m / 10;
    }
    s
}

proof fn lemma_digit_sum_le(n: nat)
    ensures digit_sum(n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_digit_sum_le(n / 10);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Peel the last digit each round: s += m % 10; m /= 10. The invariant says the digits already
    added plus the digit sum of what is left equal the answer (R3; W1 is the same shape with / 2).
H2. For overflow, s + m % 10 <= s + digit_sum(m) == digit_sum(n), so digit_sum(n) must fit: prove
    digit_sum(n) <= n by induction on n / 10 (R1; n % 10 + n / 10 <= n is linear), call it before
    the loop (R2), and restate its fact in the invariant (R4).
H3. proof fn lemma_digit_sum_le(n: nat) ensures digit_sum(n) <= n decreases n
        { if n > 0 { lemma_digit_sum_le(n / 10); } }
    invariant  s + digit_sum(m as nat) == digit_sum(n as nat),  digit_sum(n as nat) <= n
*/
