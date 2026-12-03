/* Guide for E017 (Triangular closed form).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E017_triangular_closed_form/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (exec fn, requires/ensures, u16/u32/u64, spec fn, proof fn, assert), and E016
(an `assert(F) by (nonlinear_arith) requires A;` bounds a product before it is computed).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dbl(n) = 2 + 2 + ... + 2 (n times), defined by recursion. lemma_dbl proves the closed form
// dbl(n) == 2 * n by induction (it calls itself on n - 1); the verifier cannot see that by itself.
pub open spec fn dbl(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { dbl((n - 1) as nat) + 2 }
}

proof fn lemma_dbl(n: nat)
    ensures
        dbl(n) == 2 * n,
    decreases n,
{
    if n > 0 {
        lemma_dbl((n - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · `proof { lemma(x); }` inside an exec fn changes the CONTEXT: a proof block is ghost code,
// so it may call a proof fn (exec code itself may not). The call makes lemma's `requires` at x a
// goal and its `ensures` at x known, for the rest of the function. Here the closed form of dbl
// is what links the exec result 2 * n to the recursive spec.
fn r1_dbl_fast(n: u32) -> (r: u64)
    ensures
        r == dbl(n as nat),
{
    // ? assert(dbl(n as nat) == 2 * n);
    proof {
        lemma_dbl(n as nat);  // ◀ R1
    }
    2 * (n as u64)
}

// R2 · a widened product and `assert(F) by (nonlinear_arith) requires A;` change the GOAL: the
// exec `*` must stay in range, and the solver does not multiply bounds by itself. The nonlinear
// prover proves F from its own `requires` and the TYPES of F's variables only. After
// `let y = x as u32;` the type of y says only y < 2^32, so the u16 bound is restated in
// `requires`. Here (2^16 - 1) * (2^16 + 1) = 2^32 - 1: the product fits u32 exactly.
fn r2_near_square(x: u16) -> (r: u32)
    ensures
        r == x * (x + 2),
{
    // ? let bad: u16 = x * (x + 2);
    let y = x as u32;
    // ? assert(y * (y + 2) <= u32::MAX) by (nonlinear_arith);
    assert(y * (y + 2) <= u32::MAX) by (nonlinear_arith) requires y <= u16::MAX;  // ◀ R2
    y * (y + 2)
}

} // verus!
