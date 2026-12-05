/* Guide for M225 (Masked fetch-and-add on 16-bit fields).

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
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M225_masked_fetch_add/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M225` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (RGBA pixels: four 8-bit colour
channels in a u32, instead of four 16-bit fields in a u64).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, u32/u64, spec fn, exists), and
the prelude's spec add with `assert(F) by (bit_vector);` for a fact about & (E029, E134).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A pixel c: u32 holds four 8-bit colour channels (RGBA8888). chan(c, i) is channel i, the bits
// 8i to 8i + 7 of c, for i < 4. 0x100 = 2^8.
pub open spec fn chan(c: u32, i: u32) -> u32 {
    (c >> (8 * i) as u32) & 0xFF
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` with a spec fn built from >> and & inside F changes the GOAL:
// the bit-vector solver unfolds chan and proves F. The ordinary solver unfolds chan too, but >>
// and & mean nothing to it, so it cannot even see that a channel is below 2^8.
proof fn r1_chan_fits(c: u32, i: u32)
    ensures
        chan(c, i) < 0x100,
{
    // ? assert(chan(c, i) < 0x100);
    assert(chan(c, i) < 0x100) by (bit_vector);  // ◀ R1
    // ? assert(chan(c, 0) == c % 0x100);
    // ? assert(chan(c, 0) == c % 0x100) by (bit_vector);
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST: A becomes a goal for the
// ordinary solver, then F is proved from A ALONE. An exec local such as d is just a free variable
// to the bit-vector solver, so its definition goes in A.
fn r2_flip_low(c: u32) -> (d: u32)
    ensures
        chan(d, 0) == 0xFF - chan(c, 0),
{
    let d = c ^ 0xFF;
    // ? assert(chan(d, 0) == 0xFF - chan(c, 0)) by (bit_vector);
    assert(chan(d, 0) == 0xFF - chan(c, 0)) by (bit_vector) requires d == c ^ 0xFF;  // ◀ R2
    d
}

// R3 · exec `x.wrapping_add(y)` changes the CONTEXT: no overflow goal, and the result is the sum
// mod 2^32. In a `requires` write the same call, `d == c.wrapping_add(1)`. A whole-word add is
// one adder: a carry out of channel 0 runs into channel 1.
fn r3_wrapping(c: u32) -> (d: u32)
    ensures
        chan(d, 0) == (chan(c, 0) + 1) % 0x100,
{
    // ? let bad = c + 1;
    let d = c.wrapping_add(1);
    // ? assert(d == add(c, 1));
    // ? assert(chan(d, 1) == chan(c, 1)) by (bit_vector) requires d == c.wrapping_add(1);
    assert(chan(d, 0) == (chan(c, 0) + 1) % 0x100) by (bit_vector) requires d == c.wrapping_add(1);  // ◀ R3
    d
}

// R4 · `forall|i: u32| i < 4 ==> P(i)` in an `ensures` changes the GOAL LIST into four goals,
// P(0) .. P(3): with i < 4 on a u32 the solver splits the cases by itself. One fact per value is
// enough, with no `assert forall`. (`!c` flips every bit of c.)
fn r4_invert(c: u32) -> (d: u32)
    ensures
        forall|i: u32| i < 4 ==> chan(d, i) == 0xFF - chan(c, i),
{
    let d = !c;
    assert(chan(d, 0) == 0xFF - chan(c, 0)) by (bit_vector) requires d == !c;
    assert(chan(d, 1) == 0xFF - chan(c, 1)) by (bit_vector) requires d == !c;
    assert(chan(d, 2) == 0xFF - chan(c, 2)) by (bit_vector) requires d == !c;  // ◀ R4
    assert(chan(d, 3) == 0xFF - chan(c, 3)) by (bit_vector) requires d == !c;
    // ? assert forall|i: u32| i < 4 implies chan(d, i) == 0xFF - chan(c, i) by { assert(chan(d, i) == 0xFF - chan(c, i)) by (bit_vector) requires d == !c, i < 4; }
    d
}

// R5 · a GOAL `exists|c: u32| P(c)`: the verifier does not search for a witness. It proves the
// exists once P(w) is known for some w, every conjunct of P at that w, together with a term
// matching the exists's trigger. Here: a pixel whose channel 2 is full and whose channel 0 is
// empty, witness 0xFF_0000.
proof fn r5_witness()
    ensures
        exists|c: u32| chan(c, 2) == 0xFF && chan(c, 0) == 0,
{
    // ? assert(exists|c: u32| chan(c, 2) == 0xFF && chan(c, 0) == 0);
    // ? assert(chan(0xFF_0000, 0) == 0);
    assert(chan(0xFF_0000, 2) == 0xFF) by (bit_vector);
    assert(chan(0xFF_0000, 0) == 0) by (bit_vector);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R3 + R2 + R4: brighten channel 0 by one, wrapping at 2^8, and keep channels 1-3. Cut the
// carry off: clear channel 0 of c, then put back the low 8 bits of the wrapping sum. One
// bit_vector assert per channel, each carrying d's definition.
fn w1_brighten_low(c: u32) -> (d: u32)
    ensures
        chan(d, 0) == (chan(c, 0) + 1) % 0x100,
        forall|i: u32| 1 <= i < 4 ==> chan(d, i) == chan(c, i),
{
    let d = (c & !0xFFu32) | (c.wrapping_add(1) & 0xFF);
    assert(chan(d, 0) == (chan(c, 0) + 1) % 0x100) by (bit_vector) requires d == (c & !0xFFu32) | (c.wrapping_add(1) & 0xFF);  // ◀ W1
    assert(chan(d, 1) == chan(c, 1)) by (bit_vector) requires d == (c & !0xFFu32) | (c.wrapping_add(1) & 0xFF);
    assert(chan(d, 2) == chan(c, 2)) by (bit_vector) requires d == (c & !0xFFu32) | (c.wrapping_add(1) & 0xFF);  // ◀ W1
    assert(chan(d, 3) == chan(c, 3)) by (bit_vector) requires d == (c & !0xFFu32) | (c.wrapping_add(1) & 0xFF);
    d
}

// W2 · R1 + R4: if every channel of d is the channel of c plus a full turn 0x100, mod 0x100, then
// channel j of d is channel j of c. The solver instantiates the forall at j by itself; what it
// lacks is R1's bound, for the variable j.
proof fn w2_full_turn(c: u32, d: u32, j: u32)
    requires
        j < 4,
        forall|i: u32| i < 4 ==> chan(d, i) == (chan(c, i) + 0x100) % 0x100,
    ensures
        chan(d, j) == chan(c, j),
{
    // ? assert(chan(d, j) == (chan(c, j) + 0x100) % 0x100);
    assert(chan(c, j) < 0x100) by (bit_vector);  // ◀ W2
}

} // verus!
