/* Guide for E110 (Full adder from gates).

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
  - From a terminal: `tools/check-file verus/easy/E110_full_adder_gates/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E110` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a half subtractor instead of
an adder, the guide's own bit value `bit` instead of the exercise's).
Assumed: Verus basics (fn, requires/ensures, let, bool, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit(x) is the number a wire carries: 1 when x is true, 0 when it is false. It returns int, so
// differences such as bit(x) - bit(y) may be negative.
spec fn bit(x: bool) -> int {
    if x { 1 } else { 0 }
}

// ==== Part R ==================================================================================

// R1 · a call of a non-recursive spec fn changes the CONTEXT: bit(x) is known to be
// `if x { 1 } else { 0 }` wherever it appears, and the solver splits on the value of every bool
// by itself. So an equation over bit values is checked for every combination of its inputs, and a
// fact about the bools (here x != y) becomes a fact about the numbers.
proof fn r1_bit_value(x: bool, y: bool)
    requires
        x != y,  // ◀ R1
    ensures
        bit(x) + bit(y) == 1,
{
    // ? assert(0 <= bit(x) <= 1);
    // ? assert(bit(x) == 1);
}

// R2 · the exec gates on bool change the GOAL: `x ^ y` (XOR, true when the inputs differ),
// `x && y` (AND), `x || y` (OR) and `!x` (NOT) each have their exact meaning, so the goal about a
// gate expression is a fact about bools that the solver decides. Here XOR is built from OR, AND
// and NOT: "at least one, but not both".
fn r2_gates(x: bool, y: bool) -> (r: bool)
    ensures
        r == (x ^ y),
{
    let mut p = x || y;
    p = p && !(x && y);  // ◀ R2
    // ? assert((x ^ y) == (x != y));
    p
}

// R3 · a tuple result `-> (r: (A, B))` changes the GOAL LIST: each `ensures` clause about r.0 or
// r.1 is a goal at the return, and the body returns the pair `(e0, e1)`. The order is fixed by the
// spec: swapping the two components breaks both clauses.
fn r3_pair(x: bool, y: bool) -> (r: (bool, bool))
    ensures
        r.0 == (x && y),
        r.1 == (x || y),
{
    // ? return (x || y, x && y);
    (x && y, x || y)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a half subtractor computes x - y on two bits. It returns the difference bit
// d (r.0) and the borrow (r.1): bit(x) - bit(y) == bit(d) - 2 * bit(borrow). The difference is
// the XOR, and the borrow is taken when x is 0 and y is 1.
fn w1_half_subtractor(x: bool, y: bool) -> (r: (bool, bool))
    ensures
        bit(x) - bit(y) == bit(r.0) - 2 * bit(r.1),
{
    let d = x ^ y;
    let mut borrow = false;
    borrow = !x && y;  // ◀ W1
    // ? borrow = x && !y;
    (d, borrow)
}

} // verus!
