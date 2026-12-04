/* Guide for E120 (End-around carry).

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
  - From a terminal: `tools/check-file verus/easy/E120_end_around_carry_add/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E120` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (addition modulo the prime 251 on
bytes, instead of one's-complement addition on 16-bit words).
Assumed: Verus basics (fn, requires/ensures, let, if, u8/u16/u32, spec fn, `x as int`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// mod_add(x, y) = (x + y) mod 251 for residues 0 <= x, y < 251, written without %: the sum is at
// most 500, so subtracting 251 once is enough when it reaches 251. A spec fn over int: no overflow.
spec fn mod_add(x: int, y: int) -> int {
    if x + y >= 251 { x + y - 251 } else { x + y }
}

// ==== Part R ==================================================================================

// R1 · widening `x as u16` (from u8) changes the GOAL: exec `x + y` on u8 adds the overflow goal
// x + y < 256, which nothing guarantees. Widen BOTH operands first: `x as u16 + y as u16` is at
// most 510, so its overflow goal (below 2^16) holds. A cast applies to its own operand only:
// `(x + y) as u16` still adds in u8 and keeps the u8 overflow goal.
fn r1_widen(x: u8, y: u8) -> (z: u16)
    ensures
        z == x + y,
{
    // ? let bad: u8 = x + y;
    // ? let bad: u16 = (x + y) as u16;
    x as u16 + y as u16
}

// R2 · a narrowing cast `s as u8` (from u16) changes the CONTEXT: the result is some u8, and it
// equals s only when s is known to fit (s < 256). Otherwise its value is unknown: there is no
// overflow error, the ensures that needs it fails instead, with the note "value may be out of
// range of the target type".
fn r2_narrow(s: u16) -> (r: u8)
    requires
        s < 256,  // ◀ R2
    ensures
        r == s,
{
    s as u8
}

// R3 · `if c { … } else { … }` changes the CONTEXT: c is known in the then-branch and !c in the
// else-branch. So `x - y` on unsigned integers, whose underflow goal is y <= x, is safe under
// `if x >= y`. An `if` in the ensures (or in a spec fn it calls) is split the same way, so each
// branch of the code meets the matching branch of the spec.
fn r3_branch(x: u16, y: u16) -> (d: u16)
    ensures
        d == if x >= y { x - y } else { y - x },
{
    // ? let bad: u16 = x - y;
    if x >= y {
        // ? assert(x >= y);
        x - y
    } else {
        // ? assert(x < y);
        y - x
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R2: mod_add on bytes. Widen to u16 so the sum cannot overflow (R1); subtract the
// modulus only in the branch where the sum has reached it (R3); then the value is below 251 and
// the cast back to u8 is exact (R2). The spec fn mod_add is not recursive, so the verifier
// unfolds it by itself: the ensures is its if-then-else.
fn w1_mod_add(a: u8, b: u8) -> (r: u8)
    requires
        a < 251,
        b < 251,
    ensures
        r as int == mod_add(a as int, b as int),
{
    let s: u16 = a as u16 + b as u16;
    // ? return (s - 251) as u8;
    // ? assert(mod_add(250, 250) == 249);
    let mut t: u16 = s;
    if s >= 251 {
        t = s - 251;  // ◀ W1
    }
    // ? assert(t < 251);
    t as u8
}

} // verus!
