/* Guide for E079 (A calc chain).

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
  - From a terminal: `tools/check-file verus/easy/E079_calc_chain/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E079` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, calling a
lemma), and a calc! chain of (==) steps, each proved in its own block (E052, Calc chain).
*/
use vstd::prelude::*;
use vstd::calc_macro::calc;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// trip(n) = 3 * n, written as a recursion so that the verifier does not see it as arithmetic:
// it unfolds trip(n + 1) to trip(n) + 3 by itself, but trip(x + y) or trip(x) <= trip(y) for
// symbolic x, y needs a lemma.
pub open spec fn trip(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { trip((n - 1) as nat) + 3 }
}

// trip turns + into +: trip(m + n) == trip(m) + trip(n), by induction on n.
proof fn lemma_trip_adds(m: nat, n: nat)
    ensures
        trip(m + n) == trip(m) + trip(n),
    decreases n,
{
    if n > 0 {
        lemma_trip_adds(m, (n - 1) as nat);
    }
}

// trip is monotone: m <= n ==> trip(m) <= trip(n), by induction on n.
proof fn lemma_trip_mono(m: nat, n: nat)
    requires
        m <= n,
    ensures
        trip(m) <= trip(n),
    decreases n,
{
    if m < n {
        lemma_trip_mono(m, (n - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · a step's own relation, `e1; (==) { … } e2; (<=) { … } e3;`, changes the GOAL of that step:
// the step proves its own relation (here e1 == e2, then e2 <= e3), and the chain concludes its
// top relation, (<=), from first term to last. (==) and (<=) steps fit a (<=) chain; a step with
// no relation of its own uses the top one. The second step needs nothing: trip(x + y + 1)
// unfolds to trip(x + y) + 3 by itself.
proof fn r1_mixed(x: nat, y: nat)
    ensures
        trip(x) + trip(y) <= trip(x + y + 1),
{
    calc! {
        (<=)
        trip(x) + trip(y); (==) {
            lemma_trip_adds(x, y);  // ◀ R1
        }
        trip(x + y); (<=) { }
        trip(x + y + 1);
    }
    // ? assert(trip(x) + trip(y) == trip(x + y));
}

// R2 · a lemma with `requires`, called in a step's block, adds a GOAL: its requires at those
// arguments, proved where the call stands. Inside a block the verifier knows the function's
// requires and every fact from before the chain, but nothing from the other steps' blocks.
// Here the function's x <= y is the lemma's m <= n.
proof fn r2_requires(x: nat, y: nat)
    requires
        x <= y,
    ensures
        trip(x) <= trip(y + 1),
{
    calc! {
        (<=)
        trip(x); (<=) {
            lemma_trip_mono(x, y);  // ◀ R2
            // ? lemma_trip_mono(y, x);
        }
        trip(y); (<=) { }
        trip(y + 1);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a (<=) step first, then an (==) step. The first block's lemma needs the
// function's requires; the second block splits 2 * y as y + y.
proof fn w1_bound(x: nat, y: nat)
    requires
        x <= y,
    ensures
        trip(x) + trip(y) <= trip(2 * y),
{
    calc! {
        (<=)
        trip(x) + trip(y); (<=) {
            lemma_trip_mono(x, y);  // ◀ W1
        }
        trip(y) + trip(y); (==) {
            lemma_trip_adds(y, y);  // ◀ W1
        }
        trip(2 * y);
    }
    // ? assert(trip(x) <= trip(y));
}

} // verus!
