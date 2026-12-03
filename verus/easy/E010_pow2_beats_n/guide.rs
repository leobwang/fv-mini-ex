/* Guide for E010 (pow2 beats n).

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
  - From a terminal: `tools/check-file verus/easy/E010_pow2_beats_n/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E010` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, if, assert), and that
a recursive spec fn unfolds one level by itself.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, defined from pow3(n - 1). Each fact below holds for every n, but only one level
// of the definition unfolds by itself, so proving it for all n takes induction.
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · a recursive call `r1_odd((n - 1) as nat);` inside `if n > 0` changes the CONTEXT: the
// lemma's own ensures at n - 1 become known, which is the induction hypothesis. With it and one
// unfolding of pow3, the verifier proves the ensures at n. The base case n == 0 needs no call:
// one unfolding gives pow3(0) == 1.
proof fn r1_odd(n: nat)
    ensures
        pow3(n) % 2 == 1,
    decreases n,
{
    if n > 0 {
        // ? assert(pow3(n) == 3 * pow3((n - 1) as nat));
        // ? assert(pow3((n - 1) as nat) % 2 == 1);
        r1_odd((n - 1) as nat);  // ◀ R1
        // ? assert(pow3(n) % 2 == 1);
    }
}

// R2 · `decreases n` on a proof fn changes the GOAL LIST, exactly as on a spec fn: every recursive
// call must be shown to make the measure smaller (and it stays >= 0, which a nat always does).
// Without the clause Verus rejects the recursion outright; a lemma that called itself on the same
// argument would "prove" anything. It goes after `ensures`, just before the body. The guard
// `if n > 0` is what makes `(n - 1) as nat` smaller than n: at n == 0 no nat is smaller.
proof fn r2_positive(n: nat)
    ensures
        pow3(n) >= 1,
    decreases n,  // ◀ R2
{
    // ? r2_positive((n - 1) as nat);
    if n > 0 {
        r2_positive((n - 1) as nat);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with a `requires`: pow3 grows, pow3(m) <= pow3(n) for m <= n. Induction on n; the
// recursive call must meet the requires too, so the guard is `n > m`, not `n > 0` (at n == m
// the claim is trivially true and no call is needed).
proof fn w1_mono(m: nat, n: nat)
    requires
        m <= n,
    ensures
        pow3(m) <= pow3(n),
    decreases n,
{
    // ? if n > 0 { w1_mono(m, (n - 1) as nat); }
    if n > m {
        w1_mono(m, (n - 1) as nat);  // ◀ W1
    }
}

} // verus!
