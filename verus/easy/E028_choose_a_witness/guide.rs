/* Guide for E028 (Choose a witness).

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
  - From a terminal: `tools/check-file verus/easy/E028_choose_a_witness/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E028` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (square roots,
not sequences).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, forall/exists, Seq and s[i]).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// sq(x) = x * x. Wrapping it in a spec fn gives the quantifiers below a trigger term: sq(r).
pub open spec fn sq(x: int) -> int {
    x * x
}

// some_root(n) = some r with sq(r) == n, if there is one (otherwise an arbitrary int).
pub open spec fn some_root(n: int) -> int {
    choose|r: int| sq(r) == n
}

// ==== Part R ==================================================================================

// R1 · `choose|x: T| P(x)` (spec code only) is some x with P(x) if one exists, and an arbitrary T
// otherwise. It changes the CONTEXT only once `exists|x: T| P(x)` is known: from then on
// P(choose|x: T| P(x)) is known. Here the `exists` comes from the `requires`, so the body is empty.
// Like forall/exists, `choose` needs a trigger term in P (here sq(r)).
proof fn r1_choose(n: int)
    requires
        exists|r: int| sq(r) == n,  // ◀ R1
    ensures
        sq(some_root(n)) == n,
{
    // ? assert(some_root(n) >= 0);
}

// R2 · choose promises P(c) for its result c and NOTHING else. Every fact you need about the chosen
// value (a sign, a range) must be a conjunct of the condition. nonneg_root keeps `0 <= r` in it;
// some_root above does not, and R1's probe shows that some_root(n) >= 0 is then unknown.
pub open spec fn nonneg_root(n: int) -> int {
    choose|r: int|
        0 <= r &&  // ◀ R2
        sq(r) == n
}

proof fn r2_condition(n: int)
    requires
        exists|r: int| 0 <= r && sq(r) == n,
    ensures
        nonneg_root(n) >= 0,
        sq(nonneg_root(n)) == n,
{
    // ? assert(nonneg_root(n) == some_root(n));
}

} // verus!
