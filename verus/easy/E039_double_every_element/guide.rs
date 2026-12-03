/* Guide for E039 (Double every element).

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
  - From a terminal: `tools/check-file verus/easy/E039_double_every_element/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E039` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (fn, requires/ensures, Vec and v@, Vec::new and push, for loops with
invariants, seq![…] and subrange as in E019).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Byte buffers: Vec<u8> values mapped to Vec<u16>. No spec fns are needed: a spec closure
// |x: u8| … written inline says what happens to each element.

// ==== Part R ==================================================================================

// R1 · a spec closure `|x: u8| (x + 1) as u16` and `s.map_values(f)` change the CONTEXT.
// s.map_values(f) is the Seq with f applied to every element: the same length as s, and element
// k is f(s[k]). The verifier knows both facts about any map_values it meets. Type the closure's
// parameter (`|x: u8|`). Its body is spec code, so x + 1 is an int; `as u16` casts it back to the
// element type the Seq must have.
fn r1_map(a: u8, b: u8) -> (w: Vec<u16>)
    ensures
        w@ == seq![a, b].map_values(|x: u8| (x + 1) as u16),
{
    let mut w: Vec<u16> = Vec::new();
    w.push(a as u16 + 1);
    // ? assert(seq![a, b].map_values(|x: u8| (x + 1) as u16).len() == 2);
    // ? assert(seq![a, b].map_values(|x: u8| (x + 1) as u16)[1] == b + 1);
    // ? assert(seq![a, b].map_values(|x: u8| (x + 1) as u16)[1] == b);
    w.push(b as u16 + 1);  // ◀ R1
    w
}

// R2 · `w@ == v@.subrange(k as int, i as int).map_values(f)` as a loop invariant changes the GOAL LIST.
// A loop that maps elements one by one keeps "w holds the part scanned so far, mapped": at the
// first i the part is empty (so is w), each push of f(v[i]) extends both sides by one element,
// and after the loop the part is the whole range asked for. The equality of the two Seqs is
// checked element by element automatically.
fn r2_map_tail(v: &Vec<u8>, k: usize) -> (w: Vec<u16>)
    requires
        k <= v.len(),
    ensures
        w@ == v@.subrange(k as int, v.len() as int).map_values(|x: u8| (3 * x) as u16),
{
    let mut w: Vec<u16> = Vec::new();
    for i in k..v.len()
        invariant
            w@ == v@.subrange(k as int, i as int).map_values(|x: u8| (3 * x) as u16),  // ◀ R2
            // ? w@ == v@.subrange(k as int, v.len() as int).map_values(|x: u8| (3 * x) as u16),
    {
        // ? assert(w.len() == i - k);
        w.push(3 * (v[i] as u16));
    }
    w
}

// R3 · exec arithmetic adds an OVERFLOW obligation to the GOAL LIST: `3 * x` on u8 must stay
// below 2^8. Widen first: the step replaces x by its u16 copy, so `3 * x` is done on u16 and cannot
// overflow. Without the step the same last line multiplies on u8, and its `as u16` comes too late:
// the cast is applied after the product that may overflow. In spec code (the ensures, a closure's
// body) arithmetic is on int and never overflows.
fn r3_widen(x: u8) -> (y: u16)
    ensures
        y == 3 * x,
{
    // ? let bad: u8 = 3 * x;
    let x = x as u16;  // ◀ R3
    (3 * x) as u16
}

} // verus!
