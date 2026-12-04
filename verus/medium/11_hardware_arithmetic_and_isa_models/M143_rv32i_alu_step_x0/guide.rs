/* Guide for M143 (RV32I ALU step with x0 hardwired).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M143_rv32i_alu_step_x0/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M143` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (16-bit halfwords instead of
32-bit words, and a three-way Pick instead of an ALU). R3 and R4 use an 8-slot byte ring whose
last slot is a fixed sentinel, instead of a register file.
Assumed: Verus basics (fn, requires/ensures, spec fn, enum and match, u16/i16), E111's
`assert(F) by (bit_vector);`, and E089's type invariants (`#[verifier::type_invariant]`,
`use_type_invariant`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Ring: 8 byte slots. Slot 7 is a sentinel: the type invariant says it always holds 0xFF.
struct Ring {
    slots: [u8; 8],
}

impl Ring {
    #[verifier::type_invariant]
    spec fn sentinel(self) -> bool {
        self.slots[7] == 0xFF
    }
}

// slot(s, k): what reading slot k gives: the sentinel value for slot 7, s[k] otherwise.
pub open spec fn slot(s: Seq<u8>, k: usize) -> u8 {
    if k == 7 { 0xFF } else { s[k as int] }
}

// stored(s, k, x): s after storing x in slot k. A store to the sentinel slot is ignored.
pub open spec fn stored(s: Seq<u8>, k: usize, x: u8) -> Seq<u8> {
    if k == 7 { s } else { s.update(k as int, x) }
}

// s16(h): the two's-complement value of the 16-bit halfword h (h - 2^16 when bit 15 is 1).
pub open spec fn s16(h: u16) -> int {
    if h >= 0x8000 { h - 0x1_0000 } else { h as int }
}

// Pick: three ways of combining two halfwords x and y; pick(o, x, y) is the result.
pub enum Pick { Shl, Min, MinU }

pub open spec fn pick(o: Pick, x: u16, y: u16) -> u16 {
    match o {
        Pick::Shl => x << (y & 15u16),
        Pick::Min => if s16(x) <= s16(y) { x } else { y },
        Pick::MinU => if x <= y { x } else { y },
    }
}

// ==== Part R ==================================================================================

// R1 · exec `x << k` and `x >> k` add the GOAL "k is below the width" (16 for u16, E107). A
// masked amount `k & 15` is below 16, but outside bit_vector `&` has no arithmetic meaning, so
// the ordinary solver does not know that. One bit-vector fact changes the CONTEXT: afterwards
// `k & 15u16 < 16u16` is known, and every shift by `k & 15` after it is safe.
fn r1_masked_shift(h: u16, k: u16) -> (r: u16)
    ensures
        r == h << (k & 15u16),
{
    // ? assert(k & 15u16 < 16u16);
    assert(k & 15u16 < 16u16) by (bit_vector);  // ◀ R1
    h << (k & 15)
}

// R2 · `x as i16` with x >= 2^15 does not fit, so outside bit_vector its value is unknown
// (E112). Exec code that compares halfwords as i16 needs a bridge per operand: one bit-vector
// fact `(x as i16) as int == s16(x)` changes the CONTEXT, and then the i16 comparison is the
// comparison of the s16 values. `#[verifier::truncate]` on an exec cast only silences the note
// "value may be out of range of the target type", which Verus prints only next to another error
// in the same function; it proves nothing.
fn r2_signed_less(x: u16, y: u16) -> (r: bool)
    ensures
        r == (s16(x) < s16(y)),
{
    // ? assert((x as i16) as int == s16(x));
    assert((x as i16) as int == s16(x)) by (bit_vector);  // ◀ R2
    assert((y as i16) as int == s16(y)) by (bit_vector);  // ◀ R2
    (#[verifier::truncate] (x as i16)) < (#[verifier::truncate] (y as i16))
}

impl Ring {

// R3 · `proof { use_type_invariant(self); }` changes the CONTEXT: the type invariant of self is
// known from here on. Without it, a value you are handed is just its fields: slot 7 could hold
// anything, so reading the array does not give what slot() says for k == 7.
fn r3_read(&self, k: usize) -> (r: u8)
    requires
        k < 8,
    ensures
        r == slot(self.slots@, k),
{
    // ? assert(self.slots[7] == 0xFF);
    proof { use_type_invariant(self); }  // ◀ R3
    self.slots[k]
}

// R4 · an element assignment `self.slots[k] = x;` on an ARRAY field of a struct with a type
// invariant is allowed. It changes the CONTEXT: afterwards self.slots@ is the old one with entry
// k replaced by x. It also adds a GOAL right there: the invariant of the new value, which for
// k != 7 follows from the old invariant (asked for with `use_type_invariant(&*self)`, E089). A
// write that would break it fails with "value may fail to meet its declared type invariant after
// assignment"; an `if` that skips it on that path (here: k == 7) removes the goal. (On a Vec
// field, `v[k] = x` fails however you prove it: M052.)
fn r4_store(&mut self, k: usize, x: u8)
    requires
        k < 8,
    ensures
        final(self).slots@ == stored(old(self).slots@, k, x),
{
    proof { use_type_invariant(&*self); }
    // ? self.slots[7] = x;
    if k == 7 { return; }
    self.slots[k] = x;  // ◀ R4
}

} // impl Ring

// ==== Part W ==================================================================================

// W1 · R1 + R2: an exec match over Pick against the spec match in pick. Each arm proves pick's
// arm for its variant. The shift fact goes before the match (R1); the signed arm needs both
// bridges (R2); the unsigned arm needs nothing.
fn w1_pick(o: &Pick, x: u16, y: u16) -> (r: u16)
    ensures
        r == pick(*o, x, y),
{
    assert(y & 15u16 < 16u16) by (bit_vector);  // ◀ W1
    match o {
        Pick::Shl => x << (y & 15),
        Pick::Min => {
            assert((x as i16) as int == s16(x)) by (bit_vector);  // ◀ W1
            assert((y as i16) as int == s16(y)) by (bit_vector);  // ◀ W1
            if (#[verifier::truncate] (x as i16)) <= (#[verifier::truncate] (y as i16)) { x } else { y }
        },
        Pick::MinU => if x <= y { x } else { y },
    }
}

} // verus!
