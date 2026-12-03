// H021 | Sieve of Eratosthenes | 1-2 h | nested loops, divides via exists, choose, nonlinear_arith, ghost counter
// GOAL
//   Return r with r.len() == n + 1 and r[m] <==> m is prime, by the sieve: start with
//   "every m >= 2 is a candidate", and for each i still marked, clear 2i, 3i, ... <= n.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn divides(d: int, m: int) -> bool {
    exists|k: int| #[trigger] (k * d) == m
}

spec fn is_prime(m: int) -> bool {
    m >= 2 && forall|d: int| 2 <= d < m ==> !#[trigger] divides(d, m)
}
// END SPEC

// MILESTONE (optional: change or delete)
// The outer-loop invariant: r[m] == no_div_below(m, i).
spec fn no_div_below(m: int, i: int) -> bool {
    m >= 2 && forall|d: int| 2 <= d < i && d < m ==> !#[trigger] divides(d, m)
}

// MILESTONE (optional: change or delete)
proof fn lemma_divides_trans(a: int, b: int, c: int)
    requires divides(a, b), divides(b, c),
    ensures divides(a, c),
{
    let k1 = choose|k: int| #[trigger] (k * a) == b;
    let k2 = choose|k: int| #[trigger] (k * b) == c;
    assert((k2 * k1) * a == c) by (nonlinear_arith)
        requires k1 * a == b, k2 * b == c;
}

// MILESTONE (optional: change or delete)
proof fn lemma_no_multiple_between(i: int, kj: int, m: int)
    requires i > 0, kj * i < m < (kj + 1) * i,
    ensures !divides(i, m),
{
    assert forall|k: int| #[trigger] (k * i) != m by {
        if k <= kj {
            assert(k * i <= kj * i) by (nonlinear_arith) requires k <= kj, i > 0;
        } else {
            assert(k * i >= (kj + 1) * i) by (nonlinear_arith) requires k >= kj + 1, i > 0;
        }
    }
}

// MILESTONE (optional: change or delete)
// Clear every multiple 2i, 3i, ... <= n.
fn mark_multiples(r: &mut Vec<bool>, i: usize, n: usize)
    requires old(r).len() == n + 1, 2 <= i <= n, n < 1_000_000,
    ensures
        final(r).len() == n + 1,
        forall|m: int| 0 <= m <= n ==>
            #[trigger] final(r)[m] == (old(r)[m] && !(i < m && divides(i as int, m))),
{
    let mut j: usize = i + i;
    let ghost mut kj: int = 2;
    assert forall|m: int| i < m < i + i implies !divides(i as int, m) by {
        lemma_no_multiple_between(i as int, 1, m);
    }
    while j <= n
        invariant
            r.len() == n + 1, 2 <= i <= n, n < 1_000_000,
            j == kj * i, i + i <= j <= n + i,
            forall|m: int| 0 <= m <= n ==> #[trigger] r[m] == (old(r)[m] && !(i < m < j && divides(i as int, m))),
        decreases n + i - j,
    {
        r.set(j, false);
        proof {
            assert((kj + 1) * i == kj * i + i) by (nonlinear_arith);
            assert forall|m: int| j < m < j + i implies !divides(i as int, m) by {
                lemma_no_multiple_between(i as int, kj, m);
            }
            kj = kj + 1;
        }
        j = j + i;
    }
}

/* SKELETON · sieve
  The milestones above are the plan. Prove the two lemmas first, then mark_multiples, then sieve.
  1. lemma_divides_trans. Name the two witnesses with choose, k1 with k1 * a == b and k2 with
     k2 * b == c (R1). One nonlinear_arith step, with the two choose facts as its requires,
     proves the product equation (R2); the product term it mentions is the witness that
     divides(a, c) needs (R3). W1 is the same shape on squares.
  2. lemma_no_multiple_between. !divides(i, m) is a forall over k: prove k * i != m for one k
     at a time (R4), splitting k <= kj / k >= kj + 1, one nonlinear_arith step each (R2). W2.
  3. mark_multiples. j: usize starts at i + i, and a ghost counter kj: int at 2 (R5). Before the
     loop, nothing strictly between i and i + i is a multiple of i: assert forall, calling
     lemma_no_multiple_between with kj = 1. Then one loop `while j <= n`. Invariants (inside the
     loop the requires are not known, so restate them: ANNOTATION_EFFECTS.md, loop isolation):
       r.len(), 2 <= i <= n, n < 1_000_000    restated: n < 1_000_000 so `j + i` cannot overflow,
                                                2 <= i so `decreases` goes down
       j == kj * i                              j is the kj-th multiple of i                      R5
       i + i <= j <= n + i                      so `decreases n + i - j` stays >= 0
       cleared so far: forall|m: int| 0 <= m <= n ==> #[trigger] r[m] == (old(r)[m] && …)        R7
         (the second ensures, with the multiples restricted to those below j)
     Body: r.set(j, false) (R6); (kj + 1) * i == kj * i + i by nonlinear_arith (R2); nothing
     strictly between j and j + i is a multiple of i (assert forall, lemma_no_multiple_between at
     kj); then kj = kj + 1 in a proof block (R5) and j = j + i. W3 is this loop on squares.
  4. sieve. Fill r with r[m] == (m >= 2) for m <= n: a for loop with push.
  5. Outer loop i = 2, 3, … while i <= n. Invariant: r[m] == no_div_below(m, i) for every m <= n,
     triggered on r[m] (R7), with 2 <= i (step 6 needs it), r.len() and the bound on n restated.
     An upper bound on i is optional; if you give one, i <= n + 2 (i <= n + 1 is false before the
     loop when n == 0). At i == 2 the invariant says m >= 2; when the loop ends it says is_prime(m).
  6. Body. If r[i]: mark_multiples(&mut r, i, n); afterwards r is what its ensures say (R6).
     Otherwise r[i] == false says !no_div_below(i, i), the negation of a forall: choose a divisor
     d of i with 2 <= d < i (R1), and show by assert forall that no multiple m of i (i < m <= n)
     satisfies no_div_below(m, i), calling lemma_divides_trans(d, i, m). The invariant at i + 1,
     and the ensures after the loop, then follow without further steps.
  Checkpoints. Without the nonlinear_arith step of lemma_divides_trans: "postcondition not
  satisfied" on `ensures divides(a, c)`. Without one case of lemma_no_multiple_between: "assertion
  failed" on its assert forall. In mark_multiples: without the assert forall before the loop,
  "invariant not satisfied before loop" on the cleared-so-far invariant; without the
  (kj + 1) * i step or without kj = kj + 1, "invariant not satisfied at end of loop body" on
  `j == kj * i` (the first also gives "precondition not satisfied" on the
  lemma_no_multiple_between call); without the restated n < 1_000_000, "possible arithmetic
  underflow/overflow" on `j = j + i`; without the restated 2 <= i <= n, "decreases not satisfied
  at end of loop" and "invariant not satisfied at end of loop body" on the cleared-so-far
  invariant (without both: the overflow and that invariant error); without the #[trigger] on
  r[m], "postcondition not satisfied" on the second ensures and "invariant not satisfied at end
  of loop body" on the cleared-so-far invariant. In sieve: without 2 <= i in the outer
  invariant, "assertion failed" on the else branch's assert forall and "precondition not
  satisfied" on the lemma_divides_trans call (✘ divides(d, i)); without the #[trigger] on r[m],
  "postcondition not satisfied" on the second ensures, "invariant not satisfied at end of loop
  body" on the outer invariant and "precondition not satisfied" on the lemma_divides_trans call
  (✘ divides(d, i)); without the else branch's proof, "invariant not satisfied at end of loop
  body" on the outer invariant.
*/
// BEGIN SPEC
fn sieve(n: usize) -> (r: Vec<bool>)
    requires n < 1_000_000,
    ensures
        r.len() == n + 1,
        forall|m: int| 0 <= m <= n ==> #[trigger] r[m] == is_prime(m),
// END SPEC
{
    let mut r: Vec<bool> = Vec::new();
    for m in 0..n + 1
        invariant r.len() == m, forall|x: int| 0 <= x < m ==> r[x] == (x >= 2),
    {
        r.push(m >= 2);
    }
    let mut i: usize = 2;
    while i <= n
        invariant
            n < 1_000_000, 2 <= i <= n + 2, r.len() == n + 1,
            forall|m: int| 0 <= m <= n ==> #[trigger] r[m] == no_div_below(m, i as int),
        decreases n + 1 - i,
    {
        if r[i] {
            mark_multiples(&mut r, i, n);
        } else {
            proof {
                let d = choose|d: int| 2 <= d < i && #[trigger] divides(d, i as int);
                assert forall|m: int| 0 <= m <= n && i < m && divides(i as int, m) implies !no_div_below(m, i as int) by {
                    lemma_divides_trans(d, i as int, m);
                }
            }
        }
        i = i + 1;
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Outer loop over i = 2..=n with invariant  r[m] == no_div_below(m, i)  for all m <= n, triggered
    on r[m] (R7). Initially (i == 2) that is just m >= 2; at the end (i == n + 1) it is is_prime(m).
    mark_multiples is W3's loop with the multiples of i in place of the squares.
H2. If r[i] is true, i is prime: mark_multiples. If r[i] is false, i has a divisor d < i: choose it
    (R1); every multiple m of i is a multiple of d (lemma_divides_trans, W1's shape), so r[m] is
    already false. mark_multiples: a ghost kj with j == kj * i (R5), r.set (R6), the invariant
    "cleared so far" (R7), and lemma_no_multiple_between (W2's shape) for the gap after each j.
H3. mark_multiples: j = i + i, ghost kj = 2, invariant
      j == kj * i, i + i <= j <= n + i, 2 <= i <= n, n < 1_000_000, r.len() == n + 1,
      forall|m: int| 0 <= m <= n ==> #[trigger] r[m] == (old(r)[m] && !(i < m < j && divides(i as int, m)))
    Each step: assert((kj + 1) * i == kj * i + i) by (nonlinear_arith), and
    lemma_no_multiple_between(i, kj, m) for j < m < j + i (also before the loop with kj = 1).
    sieve: outer invariant 2 <= i <= n + 2, n < 1_000_000, r.len() == n + 1 and H1's forall;
    else branch: let d = choose|d: int| 2 <= d < i && #[trigger] divides(d, i as int);
    lemma_no_multiple_between: assert forall|k: int| #[trigger] (k * i) != m, splitting k <= kj /
    k >= kj + 1 with nonlinear_arith.
*/
