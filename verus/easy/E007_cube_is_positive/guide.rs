/* Guide for E007 (Cube is positive).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E007_cube_is_positive/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E007` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no positivity, no cube).
Assumed: Verus basics (proof fn, requires/ensures, assert, int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// lemma_mul_le: multiplying both sides of a <= b by the same c >= 0 keeps the order.
// The verifier does not prove inequalities like this one about a product of variables by itself
// (nonlinear arithmetic), so it comes as a lemma. Its proof is given; that proof style is the
// subject of a later exercise (E016).
proof fn lemma_mul_le(a: int, b: int, c: int)
    requires
        a <= b,
        0 <= c,
    ensures
        a * c <= b * c,
{
    assert(a * c <= b * c) by (nonlinear_arith)
        requires
            a <= b,
            0 <= c,
    ;
}

// ==== Part R ==================================================================================

// R1 · a lemma call `lemma_mul_le(x, 5, z);` changes the CONTEXT and adds a GOAL. The lemma's
// parameters are replaced by the arguments (a := x, b := 5, c := z). Its `requires` at those
// arguments become a goal at the call (here x <= 5 and 0 <= z), and its `ensures` at those
// arguments become known after the call (here x * z <= 5 * z). A lemma is ghost code: the call
// runs nothing, it only adds the fact.
proof fn r1_call(x: int, z: int)
    requires
        x <= 5,
        0 <= z,
    ensures
        x * z <= 5 * z,
{
    // ? assert(x * z <= 5 * z);
    lemma_mul_le(x, 5, z);  // ◀ R1
    // ? lemma_mul_le(x, 4, z);
}

// R2 · `p * q * r` means `(p * q) * r`, which decides the CONTEXT a call adds: `*` groups to the
// left, so a lemma about a product `a * c` gives a fact about `p * q * r` when called with
// a := p * q, c := r (an argument may be any expression). The verifier knows that `*` is
// commutative (swapping two factors is fine: (p * q) * r is r * (p * q)), but not that it is
// associative: it does not regroup (p * q) * r as p * (q * r), so the call must follow the
// grouping. (Inside %, or with a quotient such as x / d as a factor, even a swap can need a lemma:
// M229.)
proof fn r2_group(p: int, q: int, r: int)
    requires
        p * q <= 10,
        0 <= r,
    ensures
        p * q * r <= 10 * r,
{
    // ? assert(p * q * r == r * (p * q));
    // ? assert(p * q * r == p * (q * r));
    lemma_mul_le(p * q, 10, r);  // ◀ R2
    // ? lemma_mul_le(p, 10, q * r);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: two calls in a row. The first call's `ensures` is what the second call's
// `requires` needs: from x <= y, the first call gives x * z <= y * z, and the second call, on
// the products x * z and y * z (R2), multiplies that by w.
proof fn w1_chain(x: int, y: int, z: int, w: int)
    requires
        x <= y,
        0 <= z,
        0 <= w,
    ensures
        x * z * w <= y * z * w,
{
    lemma_mul_le(x, y, z);  // ◀ W1
    // ? assert(x * z <= y * z);
    lemma_mul_le(x * z, y * z, w);  // ◀ W1
}

} // verus!
