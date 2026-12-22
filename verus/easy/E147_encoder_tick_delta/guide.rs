/* Guide for E147 (Signed tick delta of a wrapping encoder).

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
  - From a terminal: `tools/check-file verus/easy/E147_encoder_tick_delta/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E147` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (8-bit counters
and an 8-bit sensor register).
Assumed: Verus basics (fn, proof fn, requires/ensures, if/else, u8/u16/i16/i32, `as` casts, spec
arithmetic on int), E040 (ghost parameters `Ghost(k): Ghost<T>`), E084 (a counter reading as the
true value mod 2^w).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on 8-bit words. A u8 lies in 0 .. 0x100 (2^8 = 256) and wraps modulo
// 0x100; 0x80 = 128 is half of that range.

// ==== Part R ==================================================================================

// R1 · the counter model `c == t % 0x100` in `requires` changes the CONTEXT: a reading c of an
// 8-bit counter is the true count t (a ghost int that never wraps) reduced modulo 2^8. It is the
// only link between c and t. Spec `%` is never negative, so it also covers a wheel that turned
// backward past its start: here t lies in the lap below zero, and the reading is t + 0x100.
fn r1_reading(c: u8, Ghost(t): Ghost<int>) -> (r: u8)
    requires
        c == t % 0x100,  // ◀ R1
        -0x100 <= t < 0,
    ensures
        r == t + 0x100,
{
    // ? assert(c == t);
    c
}

// R2 · `x.wrapping_sub(y)` changes the CONTEXT: its result is (x - y) % 0x100 for u8, with no
// overflow goal. For two readings it is the true move tb - ta modulo 2^8, whether or not the
// counter wrapped in between. The plain difference b - a (what exec code gets by widening first,
// `b as i32 - a as i32`) is off by 0x100 whenever the counter wrapped.
fn r2_wrap_sub(a: u8, b: u8, Ghost(ta): Ghost<int>, Ghost(tb): Ghost<int>) -> (m: u8)
    requires
        a == ta % 0x100,
        b == tb % 0x100,
    ensures
        m == (tb - ta) % 0x100,
{
    let mut m: u8 = 0;
    // ? let bad: u8 = b - a;
    m = b.wrapping_sub(a);  // ◀ R2
    // ? assert(b - a == tb - ta);
    m
}

// R3 · a half-range window `-0x80 < e < 0x80` in `requires` changes the CONTEXT: the residue
// e % 0x100 then determines e itself, not only its sign. A residue in the lower half is e; one in
// the upper half is e + 0x100. Without the window, e and e + 0x100 have the same residue.
proof fn r3_signed(e: int)
    requires
        -0x80 < e < 0x80,  // ◀ R3
    ensures
        e % 0x100 < 0x80 ==> e == e % 0x100,
        e % 0x100 >= 0x80 ==> e == e % 0x100 - 0x100,
{
    // ? assert(e == e % 0x100);
    // ? assert(0x80int % 0x100 == (-0x80int) % 0x100);
}

// R4 · widening to a signed type, `raw as i16` from a u8, changes the CONTEXT: every u8 fits in
// i16, so the value is exact, and `raw as i16 - 0x100` cannot overflow. An unsigned type is not
// enough, however wide: the result is negative. The same-width cast `raw as i8` is known only for
// raw < 0x80; above that Verus does not know the two's-complement value. (raw is a sensor's
// signed temperature, stored as a byte.)
fn r4_widen(raw: u8) -> (v: i16)
    requires
        raw >= 0x80,
    ensures
        v == raw - 0x100,
{
    let mut v: i16 = 0;
    // ? let bad: u16 = raw as u16 - 0x100;
    // ? return raw as i8 as i16;
    v = raw as i16 - 0x100;  // ◀ R4
    v
}

} // verus!
