// M017 | Fibonacci, iterative | 15-20 min | recursive spec, monotonicity lemma, overflow [R10]
// GOAL
//   Compute fib(n) with a loop. The precondition says only that the FINAL answer fits in u64,
//   so you must prove every intermediate value also fits (fib is monotone).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fib_iter
  1. A helper lemma outside the spec: fib(i) <= fib(j) whenever i <= j, by induction on j - i
     (a proof fn with `decreases j - i` that calls itself on (i, j - 1)). The last step,
     fib(j - 1) <= fib(j), comes from unfolding fib(j) once, which Verus does by itself; a
     one-step lemma fib(k) <= fib(k + 1) may state it explicitly.                              R1
  2. Answer n == 0 first. Then two u64 variables hold two CONSECUTIVE values, a = fib(i - 1)
     and b = fib(i), starting at i = 1.
  3. One loop: while i < n, decreases n - i. Invariants:
       1 <= i <= n                         the range (so i - 1 is a nat, and i == n at exit)
       fib(n as nat) <= u64::MAX           restated from `requires` (loop isolation)          W1
       a == fib(…), b == fib(…)            the pair of consecutive values
  4. In the body, before the exec `a + b`: a lemma call in a proof block that bounds the value
     you are about to compute by fib(n) (R2). Then shift the pair: a = b, b = the sum; i += 1.
  5. After the loop i == n, so b is the answer. The loop never computes a value past fib(n).
  Checkpoints. Without the lemma call, or calling it at i instead of i + 1: "possible arithmetic
  underflow/overflow" on `a + b`. Without the restated `requires`: the same error. Without the
  n == 0 case: "invariant not satisfied before loop" on `1 <= i <= n`. Without the recursive
  call inside the lemma: "postcondition not satisfied" on the lemma's ensures.
*/
// BEGIN SPEC
spec fn fib(n: nat) -> nat
    decreases n,
{
    if n < 2 { n } else { fib((n - 1) as nat) + fib((n - 2) as nat) }
}

fn fib_iter(n: u64) -> (r: u64)
    requires fib(n as nat) <= u64::MAX,
    ensures r == fib(n as nat),
// END SPEC
{
    if n == 0 {
        return 0;
    }
    let mut a: u64 = 0;  // fib(i - 1)
    let mut b: u64 = 1;  // fib(i)
    let mut i: u64 = 1;
    while i < n
        invariant
            1 <= i <= n,
            fib(n as nat) <= u64::MAX,
            a == fib((i - 1) as nat),
            b == fib(i as nat),
        decreases n - i,
    {
        proof { lemma_fib_mono((i + 1) as nat, n as nat); }
        let c = a + b;
        a = b;
        b = c;
        i = i + 1;
    }
    b
}

proof fn lemma_fib_step(k: nat)
    ensures fib(k) <= fib(k + 1),
{
    if k >= 1 {
        assert(fib(k + 1) == fib(k) + fib((k - 1) as nat));
    }
}

proof fn lemma_fib_mono(i: nat, j: nat)
    requires i <= j,
    ensures fib(i) <= fib(j),
    decreases j - i,
{
    if i < j {
        lemma_fib_mono(i, (j - 1) as nat);
        lemma_fib_step((j - 1) as nat);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep two consecutive values (a, b) = (fib(i-1), fib(i)) and stop when i == n, so you never
    compute past fib(n) (W1's loop stops the same way). The requires bounds only fib(n): each
    `a + b` needs its own bound, and fib is monotone.
H2. Prove fib(i) <= fib(j) for i <= j by induction on j - i (R1: call it on (i, j - 1); the step
    fib(j-1) <= fib(j) unfolds by itself). Call it in a proof block before `a + b` (R2), and
    restate fib(n) <= u64::MAX in the invariant, since a loop forgets the requires (W1).
H3. proof fn lemma_fib_mono(i: nat, j: nat) requires i <= j ensures fib(i) <= fib(j) decreases j - i
    loop invariant 1 <= i <= n, fib(n as nat) <= u64::MAX, a == fib((i - 1) as nat), b == fib(i as nat),
    body: proof { lemma_fib_mono((i + 1) as nat, n as nat); }
*/
