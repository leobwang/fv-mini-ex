/* Guide for H007 (Collatz below 1000 by reflection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). A probe `assert(F) by (compute_only);` asks
    "can the interpreter evaluate F to true?". When it cannot, Verus stops with one error and no
    `verification results` line: that is its answer.
  - When a postcondition fails, the note under the error (--expand-errors) repeats the clause.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/01_specs_and_proof_engineering/H007_collatz_by_reflection/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H007` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Collatz steps).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
induction with a proof fn that calls itself (M005), and E070 (`assert(F) by (compute_only);`
evaluates a closed term with Verus's interpreter).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// halves(n, k): halving n (rounding down) reaches 0 within k steps, i.e. n < 2^k.
pub open spec fn halves(n: nat, k: nat) -> bool
    decreases k,
{
    if n == 0 { true } else if k == 0 { false } else { halves(n / 2, (k - 1) as nat) }
}

// all_lin(lo, hi, k): halves(n, k) for every n with lo <= n < hi, one value per call.
pub open spec fn all_lin(lo: nat, hi: nat, k: nat) -> bool
    decreases hi - lo,
{
    if hi <= lo { true } else { halves(lo, k) && all_lin(lo + 1, hi, k) }
}

// all_split(lo, hi, k): the same property, checked by splitting the range in two halves.
pub open spec fn all_split(lo: nat, hi: nat, k: nat) -> bool
    decreases hi - lo,
{
    if hi <= lo {
        true
    } else if hi - lo == 1 {
        halves(lo, k)
    } else {
        all_split(lo, (lo + hi) / 2, k) && all_split((lo + hi) / 2, hi, k)
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (compute_only);` on a CLOSED term changes the GOAL: Verus's interpreter
// evaluates all_lin(0, 100, 7) call by call down to `true`. The SMT solver alone unfolds the
// definition one level and cannot finish. A forall is not a closed term: the interpreter never
// tries its values one by one; it unrolls the body symbolically and stops with "failed to
// simplify down to true" (here at once; with a deep recursion it runs past 90 s with no answer).
proof fn r1_evaluate()
    ensures
        all_lin(0, 100, 7),
{
    // ? assert(all_lin(0, 100, 7));
    // ? assert(forall|n: nat| n < 4 ==> #[trigger] halves(n, 3)) by (compute_only);
    assert(all_lin(0, 100, 7)) by (compute_only);  // ◀ R1
}

// R2 · a checker that SPLITS its range changes how deep the interpreter recurses: all_split
// nests about log2(hi - lo) calls, all_lin one call per value. all_lin(0, 3000, 12) stops Verus
// with "assert_by_compute exceeded maximum recursion depth"; the split checker evaluates the
// same range. Its definition needs the one-element case: without it [lo, lo + 1) splits into
// [lo, lo) and itself, the recursion never ends, and Verus reports "could not prove
// termination" on the definition (or, evaluated, the same depth error). The experiment shows
// only that the split checker evaluates; all_lin on the same range is not a probe, because a
// depth abort stops Verus before any results line.
proof fn r2_split()
    ensures
        all_split(0, 3000, 12),
{
    assert(all_split(0, 3000, 12)) by (compute_only);  // ◀ R2
}

// R3 · a soundness lemma by induction that follows the checker's recursion changes the CONTEXT:
// from "the checker is true on [lo, hi)" it gives the property at one n in the range. It has the
// checker's own measure, `decreases hi - lo`, and one recursive call where the checker recurses
// on a part of the range that contains n. Unfolding all_lin(lo, hi, k) once gives the first
// value and the rest; n == lo needs nothing more.
proof fn r3_sound(lo: nat, hi: nat, k: nat, n: nat)
    requires
        all_lin(lo, hi, k),
        lo <= n < hi,
    ensures
        halves(n, k),
    decreases hi - lo,
{
    // ? assert(halves(lo, k) && all_lin(lo + 1, hi, k));
    if n > lo {
        r3_sound(lo + 1, hi, k, n);  // ◀ R3
    }
}

// R4 · `assert forall|n| R(n) implies #[trigger] P(n) by { … }` changes the CONTEXT: the block
// proves P(n) for one arbitrary n with R(n), here by the soundness lemma at that n, and afterwards
// the forall is known. The trigger P(n) is the term a later use must mention: halves(42, 7)
// matches it.
proof fn r4_bridge()
    requires
        all_lin(0, 100, 7),
    ensures
        forall|n: nat| n < 100 ==> #[trigger] halves(n, 7),
{
    assert forall|n: nat| n < 100 implies #[trigger] halves(n, 7) by {
        // ? assert(halves(n, 7));
        r3_sound(0, 100, 7, n);  // ◀ R4
    }
    // ? assert(halves(42, 7));
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4, the whole reflection pipeline: evaluate the checker on the closed range,
// then bridge it to the forall through the soundness lemma. A closed negated fact (64 needs 7
// halvings, so not 6) is one compute_only assert.
proof fn w1_pipeline()
    ensures
        forall|n: nat| 50 <= n < 100 ==> #[trigger] halves(n, 7),
{
    assert(all_lin(50, 100, 7)) by (compute_only);  // ◀ W1
    assert forall|n: nat| 50 <= n < 100 implies #[trigger] halves(n, 7) by {
        r3_sound(50, 100, 7, n);  // ◀ W1
    }
    // ? assert(!halves(64, 6)) by (compute_only);
}

} // verus!
