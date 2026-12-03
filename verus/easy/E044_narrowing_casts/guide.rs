/* Guide for E044 (Narrowing casts).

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
  - From a terminal: `tools/check-file verus/easy/E044_narrowing_casts/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E044` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no u32 to u8, no bytes).
Assumed: Verus basics (fn, requires/ensures, if/else, u8/u16/u32/u64, % and / on integers) and E020
(Option results: Some(v), None, r is Some, r->0).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec fns: the objects are a u64 count of seconds t, and a u64 x narrowed to u16.

// ==== Part R ==================================================================================

// R1 · an exec narrowing cast `e as T` (here u64 to u16) changes the CONTEXT only a little: the
// result is some T, and it equals e WHEN e fits in T. For a larger e the verifier knows only
// that it is some T, not which one (that it keeps the low bits, i.e. is e % 65536, is unknown). So the cast is
// useful only where the context already says e fits: here a `requires`. A widening cast
// (`x as u128`) is always exact.
fn r1_fits(x: u64) -> (r: u16)
    requires
        x < 1000,  // ◀ R1
    ensures
        r == x,
{
    // ? assert(x as u16 == x);
    // ? assert(x as u128 == x);
    x as u16
}

// R2 · reduce into range, then cast. `t % 60` is below 60, so the verifier knows the reduced value
// fits in u8, and the cast of it is exact (R1). Without the reduction it knows only that `t as u8`
// is some u8, not that it is t % 256.
fn r2_seconds(t: u64) -> (s: u8)
    ensures
        s == t % 60,
{
    let mut y: u64 = t;
    // ? assert(t as u8 == t % 256);
    y = t % 60;  // ◀ R2
    // ? assert(y < 60);
    y as u8
}

// R3 · a test before the cast changes the CONTEXT of the code it guards: past
// `if x > 0xFFFF { return …; }` the verifier knows x <= 0xFFFF, so `x as u16` is exact there (R1).
// Here: x saturated to the largest u16.
fn r3_saturate(x: u64) -> (r: u16)
    ensures
        x <= 0xFFFF ==> r == x,
        x > 0xFFFF ==> r == 0xFFFF,
{
    if x > 0xFFFF { return 0xFFFF; }  // ◀ R3
    // ? assert(x <= 0xFFFF);
    x as u16
}

// ==== Part W ==================================================================================

// W1 · R3 + R1 (division keeps it small) with an Option result (E020): the hour of a time t given
// in seconds, only while t is within one day. The test (R3) gives t < 86400, so t / 3600 is below
// 24 and its cast to u8 is exact (R1). No % is needed: the division already makes the value small.
fn w1_hour(t: u64) -> (r: Option<u8>)
    ensures
        r is Some <==> t < 86400,
        r is Some ==> r->0 == t / 3600,
{
    if t >= 86400 { return None; }  // ◀ W1
    Some((t / 3600) as u8)
}

} // verus!
