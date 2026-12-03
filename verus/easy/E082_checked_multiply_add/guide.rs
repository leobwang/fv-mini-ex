/* Guide for E082 (Checked multiply-add).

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
  - From a terminal: `tools/check-file verus/easy/E082_checked_multiply_add/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E082` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Verus basics (fn, requires/ensures, Option with `is` and `->`), unsigned checked_mul /
checked_add (E047), `?` on Option (E048), narrowing casts (E044), i128 (E046).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on plain i32 and i64 parameters.

// ==== Part R ==================================================================================

// R1 · `x.checked_add(y)` on a SIGNED type changes the CONTEXT: vstd's spec says the result r
// satisfies `r is Some <==> i32::MIN <= x + y <= i32::MAX` and `r is Some ==> r->0 == x + y`, with
// x + y an int. The range has two ends, so a None branch knows only that the sum is outside it:
// above i32::MAX OR below i32::MIN. checked_mul is the same for x * y; i64 and i128 likewise.
// Here: a saturating add, the sum clamped to the range.
fn r1_saturate(x: i32, y: i32) -> (r: i32)
    ensures
        i32::MIN <= (x as int) + (y as int) <= i32::MAX ==> r == (x as int) + (y as int),
        (x as int) + (y as int) > i32::MAX ==> r == i32::MAX,
        (x as int) + (y as int) < i32::MIN ==> r == i32::MIN,
{
    if let Some(s) = x.checked_add(y) { return s; }  // ◀ R1
    // ? assert((x as int) + (y as int) > i32::MAX);
    // ? assert((x as int) + (y as int) > i32::MAX || (x as int) + (y as int) < i32::MIN);
    if x > 0 { i32::MAX } else { i32::MIN }
}

// R2 · a chain of checked steps with `?` changes the GOAL LIST: each `?` is an exit that returns
// None, and at that exit the ensures must hold, so "this step overflowed" must imply "the final
// value does not fit". That holds only when the later steps cannot bring an out-of-range value
// back. Here x + y + z: with y >= 0 the first sum can only overflow upward, and with z >= 0 adding
// z keeps it there. Without either requires, a sum that overflowed can come back into range.
fn r2_chain(x: i32, y: i32, z: i32) -> (r: Option<i32>)
    requires
        y >= 0,  // ◀ R2
        z >= 0,  // ◀ R2
    ensures
        r is Some <==> i32::MIN <= (x as int) + (y as int) + (z as int) <= i32::MAX,
        r is Some ==> r->0 == (x as int) + (y as int) + (z as int),
{
    let s = x.checked_add(y)?;
    // ? assert(s == (x as int) + (y as int));
    s.checked_add(z)
}

// R3 · a range test before a narrowing cast changes the CONTEXT: after `if t is outside i32's
// range { return None; }`, the verifier knows i32::MIN <= t <= i32::MAX, and there `t as i32`
// keeps the value. Without the test the cast's value is unknown (E044).
fn r3_narrow(t: i64) -> (r: Option<i32>)
    ensures
        r is Some <==> i32::MIN <= t <= i32::MAX,
        r is Some ==> r->0 == t,
{
    if t < i32::MIN as i64 || t > i32::MAX as i64 {
        return None;  // ◀ R3
    }
    // ? assert(i32::MIN <= t <= i32::MAX);
    Some(t as i32)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: (x + y) * z for i32 values, None exactly when the result does not fit.
// The i32 chain is wrong: with z == 0 the result 0 fits even when x + y overflows (R2). So the
// work is done in i64: the sum cannot overflow there, and the product, which can reach 2^63,
// goes through checked_mul. Its None exit is right without proof: a product outside i64's range
// is far outside i32's. Then R3's range test and the cast back.
fn w1_sum_times(x: i32, y: i32, z: i32) -> (r: Option<i32>)
    ensures
        r is Some <==> i32::MIN <= ((x as int) + (y as int)) * (z as int) <= i32::MAX,
        r is Some ==> r->0 == ((x as int) + (y as int)) * (z as int),
{
    // ? return x.checked_add(y)?.checked_mul(z);
    // ? let bad = (x as i64 + y as i64) * (z as i64);
    let t = (x as i64 + y as i64).checked_mul(z as i64)?;
    // ? assert(t == ((x as int) + (y as int)) * (z as int));
    if t < i32::MIN as i64 || t > i32::MAX as i64 { return None; }  // ◀ W1
    Some(t as i32)
}

} // verus!
