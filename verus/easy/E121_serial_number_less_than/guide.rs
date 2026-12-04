/* Guide for E121 (Serial-number comparison).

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
  - From a terminal: `tools/check-file verus/easy/E121_serial_number_less_than/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E121` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit words, no sequence
numbers).
Assumed: Verus basics (fn, requires/ensures, if/else, u16/u32/i16/i32/i64, `as` casts, spec code
on int), E084 (wrapping_sub, hex literals for powers of two).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on 16-bit words. A u16 lies in 0 .. 0x1_0000 (2^16) and wraps modulo
// 0x1_0000; an i16 lies in -0x8000 .. 0x8000 (2^15 = 0x8000 is half of the u16 range).

// ==== Part R ==================================================================================

// R1 · `x.wrapping_sub(y)` changes the CONTEXT: its result is (x - y) % 0x1_0000 for u16, the
// exact difference as an int reduced into 0 .. 0x1_0000. So it is x - y when x >= y, and
// x - y + 0x1_0000 when x < y. It adds no overflow goal, unlike an exec `x - y`.
// (`r` starts at 0 so that the function still compiles with the step commented out.)
fn r1_wrap_sub(x: u16, y: u16) -> (r: u16)
    ensures
        r == (x as int - y as int) % 0x1_0000,
{
    let mut r: u16 = 0;
    // ? let bad: u16 = x - y;
    r = x.wrapping_sub(y);  // ◀ R1
    // ? assert(x < y ==> r == x as int - y + 0x1_0000);
    r
}

// R2 · a cast to a signed type, `d as i16` from a u16, changes the CONTEXT only when d fits in
// i16: then s == d is known. When d might not fit, only s's range is known, not its value (it
// is NOT known to be d - 0x1_0000, the two's-complement reading of the same bits). The cast
// itself raises no error; at most a note "value may be out of range of the target type".
fn r2_cast_fits(d: u16) -> (s: i16)
    requires
        d < 0x8000,  // ◀ R2
    ensures
        s == d,
{
    let s = d as i16;
    // ? assert(-0x8000 <= s < 0x8000);
    s
}

// R3 · for a value that does not fit as it is, change it first in a WIDER signed type, then cast:
// `(d as i32 - 0x1_0000) as i16`. In i32 the subtraction cannot overflow, and its result lies in
// -0x8000 .. 0, which fits in i16, so by R2 the cast's value is known. This changes the CONTEXT:
// s == d - 0x1_0000 becomes known.
fn r3_detour(d: u16) -> (s: i16)
    requires
        d >= 0x8000,
    ensures
        s == d - 0x1_0000,
{
    let mut s: i16 = 0;
    s = (d as i32 - 0x1_0000) as i16;  // ◀ R3
    // ? s = d as i16;
    s
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: a 16-bit field that holds a two's-complement number, decoded into an i16 v with
// the same value modulo 2^16. The lower half 0 .. 0x8000 fits as it is (R2); the upper half
// stands for negative numbers and goes through the wider type (R3). The i16 range makes v
// unique: no other i16 is congruent to raw.
fn w1_decode(raw: u16) -> (v: i16)
    ensures
        (v - raw) % 0x1_0000 == 0,
{
    let mut v: i16 = 0;
    if raw < 0x8000 {
        v = raw as i16;  // ◀ W1
    } else {
        v = (raw as i32 - 0x1_0000) as i16;  // ◀ W1
    }
    // ? v = raw as i16;
    v
}

} // verus!
