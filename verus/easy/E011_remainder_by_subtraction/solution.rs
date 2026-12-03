// E011 | Remainder by subtraction | 2-3 min | while, invariant, decreases
// GOAL
//   Compute rem(n, d) with a while loop that repeatedly subtracts d.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · rem_loop
  1. A mutable r: u64 that starts at n, and one loop: while r >= d, subtract d from r.          R1
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R3):
       d > 0                                restated from `requires`, so the loop can end      R3
       the answer has not changed           rem of r equals rem of n (both cast to nat)        R1
  3. The measure: decreases r. Each pass subtracts d > 0, and r, a u64, stays >= 0.             R2
  4. After the loop the invariant and the negated guard r < d give the postcondition: return r.
  Checkpoints. Without the restated `d > 0`: "decreases not satisfied at end of loop" on the
  `while`. Without the answer invariant: "postcondition not satisfied" on the ensures. Without
  `decreases r`: "loop must have a decreases clause", before any verification.
*/
// BEGIN SPEC
spec fn rem(n: nat, d: nat) -> nat
    decreases n,
{
    if d == 0 || n < d { n } else { rem((n - d) as nat, d) }
}

fn rem_loop(n: u64, d: u64) -> (r: u64)
    requires d > 0,
    ensures r == rem(n as nat, d as nat),
// END SPEC
{
    let mut r = n;
    while r >= d
        invariant
            d > 0,  // WHY: without it, `decreases r` cannot be proved inside the loop
            rem(r as nat, d as nat) == rem(n as nat, d as nat),
        decreases r,
    {
        r = r - d;
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep a mutable r, starting at n, and subtract d while r >= d (R1). The loop needs an
    invariant and a measure (R2).
H2. The invariant says the answer has not changed: rem(r, d) == rem(n, d), the shape of W1's
    invariant (R1). Restate d > 0 (R3), or `decreases r` cannot be proved (R2).
H3. invariant d > 0, rem(r as nat, d as nat) == rem(n as nat, d as nat), decreases r,
*/
