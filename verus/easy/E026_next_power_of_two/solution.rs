// E026 | Next power of two | 2-3 min | let ghost, ghost updates
// GOAL
//   Return the smallest power of two that is >= n. The exponent exists only in the proof.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · next_pow2
  1. The answer so far, p: u64 = 1, and a ghost exponent k: nat = 0, so that p == pow2(k).     R1
  2. One loop: while p < n, double p.
  3. Invariants. Inside the loop the `requires` are not known (loop isolation, see
     ANNOTATION_EFFECTS.md), so restate what you need:
       1 <= n <= 0x4000_0000_0000_0000     restated from `requires`: p * 2 cannot overflow
       p == pow2(k)                        p is a power of two, with the ghost k as exponent    R1
       1 <= p < 2 * n                      p >= 1, so doubling grows it; p stays below 2 * n
  4. decreases: a measure that shrinks with every doubling and is still >= 0 after the last
     one, when p may already be past n (but not past 2 * n).                                   R3
  5. In the body: double p, then add one to k inside a proof block.                            R1
  6. After the loop, !(p < n) and the invariants are the first two postconditions, and
     p == pow2(k) is the witness for the `exists` (R2): nothing more to add.
  Checkpoints. Without the ghost update: "invariant not satisfied at end of loop body" on
  p == pow2(k). Without p == pow2(k): "postcondition not satisfied" on the `exists`. Without the
  restated `requires`: "possible arithmetic underflow/overflow" on p * 2. Without 1 <= p, or
  with `decreases n - p`: "decreases not satisfied at end of loop". Without p < 2 * n:
  "postcondition not satisfied" on r < 2 * n.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

fn next_pow2(n: u64) -> (r: u64)
    requires 1 <= n <= 0x4000_0000_0000_0000,
    ensures
        r >= n,
        r < 2 * n,
        exists|k: nat| r == pow2(k),
// END SPEC
{
    let mut p: u64 = 1;
    let ghost mut k: nat = 0;
    while p < n
        invariant
            1 <= n <= 0x4000_0000_0000_0000,
            p == pow2(k),
            1 <= p < 2 * n,
        decreases 2 * n - p,  // WHY: n - p can go negative on the last iteration
    {
        p = p * 2;
        proof {
            k = k + 1;
        }
    }
    p
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Double p starting from 1 until it reaches n; a ghost k counts the doublings (R1).
H2. Invariant: p == pow2(k) (R1), which after the loop is the witness for the `exists` (R2);
    1 <= p < 2 * n; and the `requires` restated (loop isolation). The measure must stay >= 0
    after the last doubling, when p may already be past n, so measure the distance to 2 * n (R3).
H3. invariant 1 <= n <= 0x4000_0000_0000_0000, p == pow2(k), 1 <= p < 2 * n, decreases 2 * n - p,
*/
