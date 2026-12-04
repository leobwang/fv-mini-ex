/* Guide for M140 (NZCV flags and condition codes).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M140_nzcv_flags_and_conditions/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M140` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (8-bit bytes instead of 32-bit
words; a range check and a parity/sign classifier, no carries and no flags).
Assumed: Verus basics (fn, proof fn, requires/ensures, spec fn, structs and enums, u8/u32),
E111's `assert(F) by (bit_vector) requires A;`, and E040's ghost parameters `Ghost(x): Ghost<T>`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// s8(x): the two's-complement value of the byte x (x - 256 when bit 7 is 1).
pub open spec fn s8(x: u8) -> int {
    if x < 0x80 { x as int } else { x as int - 0x100 }
}

// wrap8(x): x modulo 2^8, as a byte.
pub open spec fn wrap8(x: int) -> u8 {
    (x % 0x100) as u8
}

// Seen: two facts about a byte, kept by a scanner; seen(x) says what they mean for the byte x.
pub struct Seen {
    pub top: bool,
    pub odd: bool,
}

pub open spec fn seen(x: u8) -> Seen {
    Seen { top: s8(x) < 0, odd: x % 2 == 1 }
}

// Kind: four questions about a byte; is_kind(k, x) answers question k for x.
pub enum Kind { Neg, NonNeg, Odd, EvenNeg }

pub open spec fn is_kind(k: Kind, x: u8) -> bool {
    match k {
        Kind::Neg => s8(x) < 0,
        Kind::NonNeg => s8(x) >= 0,
        Kind::Odd => x % 2 == 1,
        Kind::EvenNeg => x % 2 == 0 && s8(x) < 0,
    }
}

// ==== Part R ==================================================================================

// R1 · `assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);` changes the CONTEXT: it turns
// a bit test, which only the bit-vector solver can read, into a comparison, which the ordinary
// solver can use. With it, the ordinary solver unfolds s8(x) and proves the rest. The bit-vector
// solver could also prove the whole ensures (second probe: it sees s8's body). The comparison is
// the shorter fact, and it holds for every x, so it may keep a name whose value only the
// ordinary solver knows, such as a wrapped result (W1).
proof fn r1_top_bit(x: u8)
    ensures
        (x >> 7u8 == 1) == (s8(x) < 0),
{
    // ? assert((x >> 7u8 == 1u8) == (x >= 0x80u8));
    // ? assert((x >> 7u8 == 1u8) == (s8(x) < 0)) by (bit_vector);
    assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);  // ◀ R1
}

// R2 · a bit-vector fact that turns a formula over SEVERAL words into a combination of comparisons
// changes the CONTEXT the same way. One fact per word (R1) is not enough: the ordinary solver
// cannot read `x & y` at all. Names in such a fact are opaque to the bit-vector solver (E111). A
// fact that depends on how a name was computed must spell the name out (`x & y`, not `t`); a fact
// that holds for EVERY value of a name may keep the name as it is.
fn r2_both_neg(x: u8, y: u8) -> (b: bool)
    ensures
        b == (s8(x) < 0 && s8(y) < 0),
{
    let t = x & y;
    proof {
        // ? assert((t >> 7u8 == 1u8) == (x >= 0x80u8 && y >= 0x80u8)) by (bit_vector);
        // ? assert(((x & t) >> 7u8 == 1u8) == (x >= 0x80u8 && t >= 0x80u8)) by (bit_vector);
        assert(((x & y) >> 7u8 == 1u8) == (x >= 0x80u8 && y >= 0x80u8)) by (bit_vector);  // ◀ R2
    }
    t >> 7u8 == 1
}

// R3 · `x.wrapping_add(y)` (and `wrapping_sub`) changes the CONTEXT: there is no overflow goal,
// and the result is known as a number, (x + y) mod 2^8, which equals wrap8(x + y). The ordinary
// solver then splits on whether x + y reached 2^8 by itself, and compares r with anything.
fn r3_wrapping(x: u8, y: u8) -> (r: u8)
    ensures
        r == wrap8(x + y),
{
    // ? let bad: u8 = x + y;
    let r = x.wrapping_add(y);
    // ? assert(r == x + y);
    // ? assert(x + y >= 0x100 ==> r == x + y - 0x100);
    r
}

// R4 · `match k { Kind::Neg => e1, … }` against a spec fn that matches the same enum changes the
// CONTEXT of each arm: the arm knows its variant, so the ensures is checked against that variant's
// case only. The body reads only the exec summary *s; x is ghost (E040). The `requires` is what
// says what *s means for x: without it every arm fails.
fn r4_kind(k: &Kind, s: &Seen, Ghost(x): Ghost<u8>) -> (r: bool)
    requires
        *s == seen(x),  // ◀ R4
    ensures
        r == is_kind(*k, x),
{
    match k {
        Kind::Neg => s.top,
        Kind::NonNeg => !s.top,
        Kind::Odd => {
            // ? assert(is_kind(*k, x) == (x % 2 == 1));
            s.odd
        },
        Kind::EvenNeg => !s.odd && s.top,
    }
}

// ==== Part W ==================================================================================

// W1 · R3 + R1: a byte x fits in 7 signed bits (-64 <= s8(x) < 64) exactly when x + 64, wrapped,
// has bit 7 clear. The wrapping add gives r's value (R3); one bit-vector fact about r, true for
// every r, turns the bit test into a comparison (R1); the ordinary solver does the case split.
fn w1_fits7(x: u8) -> (b: bool)
    ensures
        b == (-64 <= s8(x) < 64),
{
    let r = x.wrapping_add(0x40u8);
    assert((r >> 7u8 == 0u8) == (r < 0x80u8)) by (bit_vector);  // ◀ W1
    r >> 7u8 == 0
}

// W2 · R1 + R4: build the summary with gates, then let r4_kind answer from it. Each field's gate
// needs a bit-vector fact that turns it into what seen(x) says, or the call's `requires` fails.
fn w2_check(x: u8, k: &Kind) -> (b: bool)
    ensures
        b == is_kind(*k, x),
{
    let s = Seen { top: x >> 7u8 == 1, odd: x & 1u8 == 1 };
    proof {
        assert((x >> 7u8 == 1u8) == (x >= 0x80u8)) by (bit_vector);  // ◀ W2
        assert((x & 1u8 == 1u8) == (x % 2u8 == 1u8)) by (bit_vector);  // ◀ W2
    }
    r4_kind(k, &s, Ghost(x))
}

} // verus!
