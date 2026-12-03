// E016 | Square of a u32 | 2-3 min | by (nonlinear_arith), overflow
// GOAL
//   Square a u32 into a u64. You must convince Verus the product cannot overflow.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · square
  1. Widen x to u64 first, `let y = x as u64;`: a u32 product could overflow, and casting the
     product afterwards is too late.                                                            R1
  2. Before the multiplication, one `assert(...) by (nonlinear_arith) requires ...;` that the
     product of the widened values is at most u64::MAX. Its `requires` restates the u32 bound
     of y, because that prover sees only its own `requires`.                                    R2
  3. Return the u64 product.
  Checkpoints. Without step 1, as `(x * x) as u64`: "possible arithmetic underflow/overflow",
  with `x * x < 4294967296` marked ✘. Without step 2: the same error on the u64 multiplication,
  with `y * y < 18446744073709551616` marked ✘. With the assert but no `requires`: "assertion
  failed" on the assert. With a plain `assert(...)` (no `by (nonlinear_arith)`): "assertion failed".
*/
// BEGIN SPEC
fn square(x: u32) -> (r: u64)
    ensures r == x * x,
// END SPEC
{
    let y = x as u64;
    assert(y * y <= u64::MAX) by (nonlinear_arith)
        requires y <= u32::MAX;
    y * y
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Writing (x as u64) * (x as u64) alone fails with "possible arithmetic underflow/overflow": the
    default solver does not multiply the bound x <= u32::MAX by itself (R2's first probe).
H2. Widen first (R1), then bound the product before computing it with by (nonlinear_arith) (R2).
    That prover sees only its own `requires`: restate y <= u32::MAX there.
H3. assert(y * y <= u64::MAX) by (nonlinear_arith) requires y <= u32::MAX;
*/
