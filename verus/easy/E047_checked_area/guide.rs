/* Guide for E047 (Checked area).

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
  - From a terminal: `tools/check-file verus/easy/E047_checked_area/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E047` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no area, no margin).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec arithmetic on int), and E020
(Option: Some/None, `r is Some`, `r->0`, match).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None: the entries work on plain u32 parameters (a price, a quantity, two summands, a factor).

// ==== Part R ==================================================================================

// R1 · `x.checked_mul(y)` changes the CONTEXT: vstd's spec for it says the result r satisfies
// `r is Some <==> x * y <= u32::MAX` and `r is Some ==> r->0 == x * y`, with x * y an int (no
// overflow in spec code). So the Some branch knows the value, and the None branch knows the int
// product does not fit. checked_add (and checked_sub) have the same shape, for every unsigned
// width; for signed types the condition is i64::MIN <= x * y <= i64::MAX. Here: the cost
// price * qty, or u32::MAX when it does not fit.
fn r1_cost_or_cap(price: u32, qty: u32) -> (r: u32)
    ensures
        price * qty <= u32::MAX ==> r == price * qty,
        price * qty > u32::MAX ==> r == u32::MAX,
{
    // ? let bad: u32 = price * qty;
    if let Some(c) = price.checked_mul(qty) { return c; }  // ◀ R1
    // ? assert(price * qty > u32::MAX);
    u32::MAX
}

// ==== Part W ==================================================================================

// W1 · R1 twice, chained with a match: (a + b) * k, the addition FIRST. The None arm returns None,
// so it must show that the FINAL value does not fit either. It knows a + b > u32::MAX (R1), but
// getting (a + b) * k > u32::MAX from that is nonlinear (a product of two unknowns), and it needs
// k >= 1: with k == 0 the final value 0 fits while the sum does not. When the multiplication
// comes first and the second step adds something >= 0, that last fact is linear and free.
fn w1_sum_times(a: u32, b: u32, k: u32) -> (r: Option<u32>)
    requires
        k >= 1,
    ensures
        r is Some <==> (a + b) * k <= u32::MAX,
        r is Some ==> r->0 == (a + b) * k,
{
    match a.checked_add(b) {
        Some(s) => s.checked_mul(k),
        None => {
            // ? assert(a + b > u32::MAX);
            assert((a + b) * k > u32::MAX) by (nonlinear_arith) requires a + b > u32::MAX, k >= 1;  // ◀ W1
            None
        },
    }
}

} // verus!
