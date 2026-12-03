/* Guide for E077 (Fuel).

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
  - From a terminal: `tools/check-file verus/easy/E077_fuel/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E077` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2, no fib).
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert), and E009
(unfolding a recursive spec fn by hand with a chain of asserts).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, with ONE recursive call: pow3(n) is defined from pow3(n - 1).
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// lucas(n): the Lucas numbers 2, 1, 3, 4, 7, 11, 18, ... with TWO recursive calls: each value is
// the sum of the previous two.
pub open spec fn lucas(n: nat) -> nat
    decreases n,
{
    if n == 0 { 2 } else if n == 1 { 1 } else { lucas((n - 1) as nat) + lucas((n - 2) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `reveal_with_fuel(f, k);` changes the CONTEXT: from this line on, the definition of the
// recursive spec fn f may be unfolded up to k levels deep, instead of the default 1. With fuel 1,
// pow3(n + 2) unfolds to 3 * pow3(n + 1) and stops there; fuel 2 also unfolds that pow3(n + 1).
proof fn r1_fuel(n: nat)
    ensures
        pow3(n + 2) == 9 * pow3(n),
{
    // ? assert(pow3(n + 2) == 3 * pow3(n + 1));
    // ? assert(pow3(n + 2) == 9 * pow3(n));
    reveal_with_fuel(pow3, 2);  // ◀ R1
}

// R2 · how much fuel: count the unfoldings. For a concrete value, pow3(4) -> pow3(3) -> ... ->
// pow3(0) is 4 levels, and pow3(0) itself must be unfolded once more to see it is 1: fuel 5.
// One less does not reach the base. The fuel counts from the reveal_with_fuel line on: an
// assert above that line runs with fuel 1 (a `by` block below the line inherits the fuel), and
// fuel revealed inside a `by { ... }` block does not carry past the end of that block.
proof fn r2_count()
    ensures
        pow3(4) == 81,
{
    // ? assert(pow3(4) == 81) by { reveal_with_fuel(pow3, 4); }
    // ? assert(pow3(4) == 81);
    reveal_with_fuel(pow3, 5);  // ◀ R2
    // ? assert(pow3(30) == 205891132094649) by { reveal_with_fuel(pow3, 31); }
}

// R3 · fuel with TWO recursive calls: every level unfolds both calls. lucas(n + 3) unfolds (level
// 1) to lucas(n + 2) + lucas(n + 1), and lucas(n + 2) unfolds (level 2) to lucas(n + 1) + lucas(n).
// Every term the goal needs is reached by level 2, so fuel 2 is enough: count the shortest path to
// each needed term, not the longest. Fuel is not free here: k levels of two calls can mean many
// unfoldings, and lucas(30) with fuel 31 runs out of resources while pow3(30) (R2) is instant.
proof fn r3_two_calls(n: nat)
    ensures
        lucas(n + 3) == 2 * lucas(n + 1) + lucas(n),
{
    reveal_with_fuel(lucas, 2);  // ◀ R3
    // ? assert(lucas(10) == 123) by { reveal_with_fuel(lucas, 11); }
    // ? assert(lucas(30) == 1860498) by { reveal_with_fuel(lucas, 31); }
}

// ==== Part W ==================================================================================

// W1 · R1 + a lemma call: instead of one large fuel, reuse a small fuel lemma. r1_fuel(m) gives
// pow3(m + 2) == 9 * pow3(m); calling it at m = n + 2 and at m = n chains pow3(n + 4) down to
// pow3(n). This is the way out when fuel gets expensive (R3).
proof fn w1_chain(n: nat)
    ensures
        pow3(n + 4) == 81 * pow3(n),
{
    r1_fuel(n + 2);  // ◀ W1
    r1_fuel(n);  // ◀ W1
}

} // verus!
