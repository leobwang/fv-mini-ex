/* Guide for M008 (Digits: termination by a lemma).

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
  - From a terminal: `tools/check-file verus/medium/01_specs_and_proof_engineering/M008_termination_via_lemma/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M008` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no digits, no pow).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
and a recursive proof fn with `decreases n` as an induction (M006, M007).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// rise(a, k) = (a + 1) * (a + 2) * ... * (a + k), the rising product; rise(a, 0) == 1. It peels
// off the LAST factor, and that factor (a + k) is a variable times a recursive value.
pub open spec fn rise(a: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { (a + k) * rise(a, (k - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved with
// nonlinear reasoning (products and divisions of variables), which Verus does not do otherwise,
// but ONLY from A, B: the block does not see the function's requires or any earlier fact. Each
// listed fact becomes a goal at that point; F is known afterwards.
proof fn r1_nonlinear(x: nat, y: nat, z: nat)
    requires
        x <= y,
    ensures
        x * z <= y * z,
{
    // ? assert(x * z <= y * z);
    // ? assert(x * z <= y * z) by (nonlinear_arith);
    assert(x * z <= y * z) by (nonlinear_arith) requires x <= y;  // ◀ R1
}

// R2 · `decreases n when C via f` on a spec fn, with `#[via_fn] proof fn f` (same parameters, no
// requires or ensures), changes the GOAL LIST: the termination goal of each recursive call
// ("the argument is smaller") is not proved in the spec fn but at the END of f's body, under that
// call's branch condition. f's body knows C (`when`), but not the branch condition, so it opens
// the same branch with an `if`. For arguments where C is false the spec fn's value is unspecified.
// rounds(n, k): rounds of an elimination where each round keeps floor(n * k / (k + 1)) of the n
// players, until none are left. n * k / (k + 1) < n is nonlinear: Verus needs the via fn.
pub open spec fn rounds(n: nat, k: nat) -> nat
    decreases n
    when k >= 1
    via rounds_dec
{
    if n == 0 { 0 } else { 1 + rounds(n * k / (k + 1), k) }
}

#[via_fn]
proof fn rounds_dec(n: nat, k: nat) {
    // ? assert(k >= 1);
    // ? assert(n >= 1);
    if n > 0 {
        assert(n * k / (k + 1) < n) by (nonlinear_arith) requires n >= 1, k >= 1;  // ◀ R2
    }
}

// R3 · a recursive proof fn that follows a via-terminated spec fn has its OWN termination goal:
// with `decreases n`, every recursive call adds the GOAL "argument < n", which the via fn does not
// supply (a via fn serves one spec fn only). Assert the decrease before the call. The call is the
// induction hypothesis: it changes the CONTEXT with the lemma's ensures at the smaller argument.
// Where the `when` condition is known, the spec fn unfolds as usual.
proof fn r3_rounds_le(n: nat, k: nat)
    requires
        k >= 1,
    ensures
        rounds(n, k) <= n,
    decreases n,
{
    if n > 0 {
        let m = n * k / (k + 1);
        // ? assert(rounds(n, k) == 1 + rounds(m, k));
        assert(m < n) by (nonlinear_arith) requires n >= 1, k >= 1, m == n * k / (k + 1);  // ◀ R3
        r3_rounds_le(m, k);  // ◀ R3
    }
}

// R4 · `assert(f(x, 1) == <f's body at 1, with the inner call replaced by its value>);` changes
// the CONTEXT. The verifier unfolds a recursive spec fn one level at the terms a goal mentions, but
// at k == 1 that leaves a product of a variable with the inner call, and the plain value is not
// proved. Asserting the body with the inner value written in, (a + 1) * 1, is proved, and after it
// the value is known.
proof fn r4_unfold(a: nat)
    ensures
        a < rise(a, 1),
{
    // ? assert(rise(a, 1) == a + 1);
    assert(rise(a, 0) == 1);  // ◀ R4
    assert(rise(a, 1) == (a + 1) * 1);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R4 + R3 + R1: a lower bound by induction, base case at 1. The base case unfolds rise at 1
// (R4). The step calls the lemma at k - 1 (the induction hypothesis, R3), then one nonlinear_arith
// step whose requires list the unfolding of rise(a, k) and the hypothesis (R1).
proof fn w1_rise_gt(a: nat, k: nat)
    requires
        k >= 1,
    ensures
        a < rise(a, k),
    decreases k,
{
    if k == 1 {
        assert(rise(a, 1) == (a + 1) * 1);  // ◀ W1
    } else {
        w1_rise_gt(a, (k - 1) as nat);
        // ? assert(a < rise(a, k));
        assert(a < rise(a, k)) by (nonlinear_arith) requires rise(a, k) == (a + k) * rise(a, (k - 1) as nat), a < rise(a, (k - 1) as nat), k >= 1;  // ◀ W1
    }
}

} // verus!
