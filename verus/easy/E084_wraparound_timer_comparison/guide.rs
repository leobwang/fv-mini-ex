/* Guide for E084 (Wraparound-safe timer comparison).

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
  - From a terminal: `tools/check-file verus/easy/E084_wraparound_timer_comparison/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E084` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, proof fn, requires/ensures, u16/u32, spec arithmetic on int), E040
(ghost parameters `Ghost(k): Ghost<T>`), E043 (wrapping methods).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on a 16-bit counter (u16, whose range is 0 .. 0x1_0000; it wraps
// modulo 0x1_0000 = 2^16, and 0x8000 = 2^15 is half of that range).

// ==== Part R ==================================================================================

// R1 · the counter model `c == t % 0x1_0000` in `requires` changes the CONTEXT: a reading c of
// a 16-bit counter is the true time t (a ghost int that never wraps) reduced modulo 2^16. It is
// the only link between the runtime value c and the ghost t. Here t is known to lie in the
// counter's second lap, so the reading is t minus one full lap.
fn r1_reading(c: u16, Ghost(t): Ghost<int>) -> (r: u16)
    requires
        c == t % 0x1_0000,  // ◀ R1
        0x1_0000 <= t < 0x2_0000,
    ensures
        r == t - 0x1_0000,
{
    // ? assert(c == t);
    c
}

// R2 · `x.wrapping_sub(y)` changes the CONTEXT: its result is (x - y) % 0x1_0000 for u16, the
// exact difference as an int reduced into 0 .. 0x1_0000. So it is x - y when x >= y, and
// x - y + 0x1_0000 when x < y. It adds no overflow goal, unlike an exec `x - y`.
fn r2_wrap_sub(x: u16, y: u16) -> (r: u16)
    ensures
        r == (x as int - y as int) % 0x1_0000,
{
    let mut r: u16 = 0;
    // ? let bad: u16 = x - y;
    r = x.wrapping_sub(y);  // ◀ R2
    // ? assert(x < y ==> r == x as int - y + 0x1_0000);
    r
}

// R3 · a window `0 <= tb - ta < 0x1_0000` in `requires` changes the CONTEXT. Without it the
// verifier still knows that the wrapped difference of two readings is the true difference
// modulo 2^16, b.wrapping_sub(a) == (tb - ta) % 0x1_0000 (R1 + R2). With it, that reduction
// does nothing: the wrapped difference IS the number of ticks elapsed, even if the counter
// wrapped in between.
fn r3_elapsed(a: u16, b: u16, Ghost(ta): Ghost<int>, Ghost(tb): Ghost<int>) -> (d: u16)
    requires
        a == ta % 0x1_0000,
        b == tb % 0x1_0000,
        0 <= tb - ta < 0x1_0000,  // ◀ R3
    ensures
        d == tb - ta,
{
    let mut d: u16 = 0;
    d = b.wrapping_sub(a);
    // ? assert(d == (tb - ta) % 0x1_0000);
    // ? assert(b >= a);
    d
}

// R4 · a half-range window `-0x8000 < e < 0x8000` in `requires` changes the CONTEXT: e % 0x1_0000
// then determines the sign of e. A negative e lands in the upper half 0x8000 .. 0x1_0000, a
// nonnegative e in the lower half. Without the window, e and e - 0x1_0000 reduce to the same
// value, so no test on e % 0x1_0000 can tell them apart.
proof fn r4_sign(e: int)
    requires -0x8000 < e < 0x8000,  // ◀ R4
    ensures
        e < 0 <==> e % 0x1_0000 >= 0x8000,
{
    // ? assert(0x8000int % 0x1_0000 == (-0x8000int) % 0x1_0000);
}

} // verus!
