/* Guide for E018 (A power of two above n).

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
  - From a terminal: `tools/check-file verus/easy/E018_a_power_of_two_above_n/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E018` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, calling a lemma).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, defined from pow3(n - 1).
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// pow3(n) > 2 * n for every n. Proved by induction (the lemma calls itself on n - 1): the verifier
// cannot see it from the definition alone, which unfolds only one level.
proof fn lemma_pow3_gt(n: nat)
    ensures
        pow3(n) > 2 * n,
    decreases n,
{
    if n > 0 {
        lemma_pow3_gt((n - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(P) by { lemma(x); }` changes the GOAL: P is proved using what the block adds (here
// the lemma's ensures at x), and afterwards only P is known. The block's own facts stay inside it:
// here the lemma gives pow3(m) > 2 * m, the assert keeps the weaker pow3(m) > m, and the stronger
// fact is gone after the block.
proof fn r1_assert_by(m: nat)
    ensures
        pow3(m) > m,
{
    // ? assert(pow3(m) > m);
    assert(pow3(m) > m) by { lemma_pow3_gt(m); }  // ◀ R1
    // ? assert(pow3(m) > 2 * m);
}

// R2 · `exists|k: nat| Q(k)` as a goal: the verifier must find a WITNESS w with Q(w) known. It does
// not search the numbers; it tries only terms that already appear in what it knows and that match
// the quantifier's trigger, the function call in Q (here pow3(k), so it tries every pow3(t) it has
// seen). So the step states Q(w) for a concrete w, which puts the term pow3(w) in view. Here
// w = n + 1, and Q(n + 1) is one unfolding of pow3, which the verifier proves by itself; without
// the step it never looks at pow3(n + 1).
proof fn r2_exists(n: nat)
    ensures
        exists|k: nat| k > n && pow3(k) == 3 * pow3(n),
{
    // ? assert(exists|k: nat| k > n && pow3(k) == 3 * pow3(n));
    assert(pow3(n + 1) == 3 * pow3(n));  // ◀ R2
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: an exists whose witness needs a lemma. pow3(k) > 2 * n + 2 holds at k = n + 1 by
// lemma_pow3_gt(n + 1). The assert-by makes that a known fact (R1), and it mentions pow3(n + 1),
// the witness's term (R2), so the exists follows.
proof fn w1_witness(n: nat)
    ensures
        exists|k: nat| pow3(k) > 2 * n + 2,
{
    assert(pow3(n + 1) > 2 * n + 2) by { lemma_pow3_gt(n + 1); }  // ◀ W1
}

} // verus!
