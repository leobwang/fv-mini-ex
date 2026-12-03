/* Guide for E052 (Calc chain).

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
  - From a terminal: `tools/check-file verus/easy/E052_calc_chain/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), and calling
a lemma: its ensures become known at the call.
*/
use vstd::prelude::*;
use vstd::calc_macro::calc;
use vstd::arithmetic::power2::{pow2, lemma_pow2_adds};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dbl(n) = 2 * n, written as a recursion so that the verifier does not see it as arithmetic:
// it unfolds dbl(n + 1) to dbl(n) + 2 by itself, but dbl(x + y) for symbolic x, y needs a lemma.
pub open spec fn dbl(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { dbl((n - 1) as nat) + 2 }
}

// dbl turns + into +: dbl(m + n) == dbl(m) + dbl(n), by induction on n.
proof fn lemma_dbl_adds(m: nat, n: nat)
    ensures
        dbl(m + n) == dbl(m) + dbl(n),
    decreases n,
{
    if n > 0 {
        lemma_dbl_adds(m, (n - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · `calc! { (R) e1; { … } e2; { … } e3; }` changes the GOAL: instead of one goal e1 R e3,
// the verifier proves one goal per step, e1 R e2 and then e2 R e3. Each step is proved with the
// facts already known plus what its own block { … } adds (here a lemma call); those facts stay
// inside the block. After the chain, e1 R e3 is known, and none of the steps. A failed step is
// reported as "assertion failed" on the whole calc!; the note under it shows which step.
proof fn r1_calc(x: nat, y: nat, z: nat)
    ensures
        dbl(x + y + z) == dbl(x) + dbl(y) + dbl(z),
{
    // ? assert(dbl(x + y + z) == dbl(x) + dbl(y) + dbl(z));
    calc! {
        (==)
        dbl(x + y + z); {
            lemma_dbl_adds(x, y + z);  // ◀ R1
        }
        dbl(x) + dbl(y + z); {
            lemma_dbl_adds(y, z);  // ◀ R1
        }
        dbl(x) + dbl(y) + dbl(z);
    }
    // ? assert(dbl(y + z) == dbl(y) + dbl(z));
}

// ==== Part W ==================================================================================

// W1 · R1 with other relations: the top relation, here (<), is what the chain concludes. A step
// may state its own relation before its block, `(==) { … }`, if it fits the top one: (==) and
// (<=) steps are allowed in a (<) chain. A step without one uses the top relation.
proof fn w1_mixed(x: nat, y: nat)
    requires
        x < y,
    ensures
        dbl(x) < dbl(y),
{
    calc! {
        (<)
        dbl(x); (<) { }
        dbl(x) + 2; (==) { }
        dbl(x + 1); (<=) {
            lemma_dbl_adds(x + 1, (y - x - 1) as nat);  // ◀ W1
        }
        dbl(y);
    }
    // ? assert(dbl(x + 1) <= dbl(y));
}

} // verus!
