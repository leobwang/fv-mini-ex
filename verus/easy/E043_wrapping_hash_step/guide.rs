/* Guide for E043 (Wrapping hash step).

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
  - From a terminal: `tools/check-file verus/easy/E043_wrapping_hash_step/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E043` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, u8/u16/u32, spec arithmetic on int), E005 (an exec
`+` or `-` adds an overflow goal).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on 16-bit words (u16, whose range is 0 .. 0x1_0000; the wrapping
// methods reduce modulo 0x1_0000) and bytes (u8).

// ==== Part R ==================================================================================

// R1 · `x.wrapping_mul(y)` changes the CONTEXT: its result r is known to be the exact product
// (as an int) reduced modulo the type's range, 0x1_0000 for u16. Unlike an exec `x * y`, it
// adds no overflow goal. In spec code `x as int * 3` is the exact mathematical product; it never
// wraps.
fn r1_wrap_mul(x: u16) -> (r: u16)
    ensures
        r == (x as int * 3) % 0x1_0000,
{
    let mut r: u16 = 0;
    // ? let bad: u16 = x * 3;
    r = x.wrapping_mul(3);  // ◀ R1
    // ? assert(r == x * 3);
    // ? assert(x as int * 3 <= 0x2_FFFD);
    r
}

// R2 · a widening cast `b as u16` (from the smaller u8) changes the CONTEXT: w == b exactly,
// since every u8 fits in a u16, so w <= 255 is known too. Rust's wrapping methods take an
// argument of their own type, so a byte must be widened before it is combined with a u16.
fn r2_widen(b: u8) -> (w: u16)
    ensures
        w == b,
{
    let mut w: u16 = 0;
    w = b as u16;  // ◀ R2
    // ? assert(w <= 255);
    w
}

// R3 · `x.wrapping_add(y)` changes the CONTEXT like R1: r is x + y when that fits, and
// x + y - 0x1_0000 when it does not; that is (x + y) % 0x1_0000, and the verifier sees the two
// agree. It adds no overflow goal.
fn r3_wrap_add(x: u16, y: u16) -> (r: u16)
    ensures
        r == (x as int + y as int) % 0x1_0000,
{
    let mut r: u16 = 0;
    // ? let bad: u16 = x + y;
    r = x.wrapping_add(y);  // ◀ R3
    // ? assert(x + y <= 0xFFFF ==> r == x + y);
    // ? assert(r == x + y);
    // ? assert(x == 0xFFFF && y == 1 ==> r == 0);
    r
}

} // verus!
