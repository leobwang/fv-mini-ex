/* Guide for E109 (UTF-8 encode one scalar).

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
  - From a terminal: `tools/check-file verus/easy/E109_utf8_encode_scalar/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E109` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (UTF-16, not UTF-8).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn), E015 (`Vec::new`,
`push`), E029 (`by (bit_vector)`), E044 (a narrowing cast is known only when the value fits).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// utf16(c) = the UTF-16 encoding (RFC 2781) of a code point c <= 0x10FFFF, in 16-bit units: one
// unit below 0x1_0000; otherwise v = c - 0x1_0000 has 20 bits, and the two units are the high
// surrogate 0xD800 + (top 10 bits of v) and the low surrogate 0xDC00 + (low 10 bits of v).
spec fn utf16(c: u32) -> Seq<u16> {
    if c < 0x1_0000 {
        seq![c as u16]
    } else {
        seq![(0xD800 + (c - 0x1_0000) / 1024) as u16, (0xDC00 + (c - 0x1_0000) % 1024) as u16]
    }
}

// ==== Part R ==================================================================================

// R1 · a narrowing cast `e as u8` changes the CONTEXT: when e < 256 is known, `e as u8 == e` is
// known; otherwise its value is unknown (it is not known to be e % 256). Two casts of values that
// are known to be equal are equal, with no bound at all: that is all a spec like `(… ) as u8`
// needs from the code.
fn r1_cast(x: u32) -> (b: u8)
    requires
        x < 0x1_0000,  // ◀ R1
    ensures
        b == x / 256,
{
    // ? assert((x % 256) as u8 == x % 256);
    (x / 256) as u8
}

// R2 · `assert(e1 == e2) by (bit_vector);` changes the GOAL: exec `>>`, `&` and `|` have no
// arithmetic meaning by themselves, so `x >> 8 == x / 256` is not known. The bit-vector solver
// proves the equation at the fixed width (u32 here); afterwards it is known. The ensures casts
// `x / 256` and the code casts `x >> 8`: once they are equal, so are the casts (R1).
fn r2_shift(x: u32) -> (b: u8)
    ensures
        b == (x / 256) as u8,
{
    // ? assert(x >> 8 == x / 256);
    assert(x >> 8 == x / 256) by (bit_vector);  // ◀ R2
    (x >> 8) as u8
}

// R3 · `requires A` on a bit_vector assert changes the GOAL LIST: A becomes a goal at that point,
// proved from the context as usual, and the bit-vector solver then proves F from A alone. It does
// not see the function's `requires` or the branch it is in. OR-ing a prefix onto x equals adding
// it only when their bits do not overlap, which takes a bound on x.
fn r3_prefix(x: u32) -> (y: u32)
    requires
        x < 0x400,
    ensures
        y == 0xDC00 + x,
{
    // ? assert((0xDC00 | x) == 0xDC00 + x) by (bit_vector);
    assert((0xDC00 | x) == 0xDC00 + x) by (bit_vector) requires x < 0x400;  // ◀ R3
    0xDC00 | x
}

// R4 · an `if` / `else` in the code against a spec fn with the same `if` changes the CONTEXT:
// each branch knows its condition (and that earlier conditions failed), so the spec fn is the arm
// with the same condition there. That arm is a `seq![…]`, and `r@ == …` in the ensures is checked
// element by element and on the length: push exactly that arm's values, in order.
fn r4_utf16(c: u32) -> (r: Vec<u16>)
    requires
        c <= 0x10FFFF,
    ensures
        r@ == utf16(c),
{
    let mut r: Vec<u16> = Vec::new();
    // ? assert(utf16(c).len() == 1);
    if c < 0x1_0000 {
        // ? assert(utf16(c) == seq![c as u16]);
        r.push(c as u16);  // ◀ R4
    } else {
        let v = c - 0x1_0000;
        r.push((0xD800 + v / 1024) as u16);
        r.push((0xDC00 + v % 1024) as u16);  // ◀ R4
    }
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: UTF-16 with shifts and masks, as real encoders write it. The branches
//   and pushes are R4's. The units are casts of `0xD800 | (v >> 10)` and `0xDC00 | (v & 0x3FF)`,
//   so one bit_vector assert in the surrogate branch equates them with utf16's `/` and `%` values
//   (R2), the casts then agree (R1), and its `requires` carries the bound v < 2^20, which comes
//   from c <= 0x10FFFF (R3).
fn w1_utf16_bits(c: u32) -> (r: Vec<u16>)
    requires
        c <= 0x10FFFF,
    ensures
        r@ == utf16(c),
{
    let mut r: Vec<u16> = Vec::new();
    if c < 0x1_0000 {
        r.push(c as u16);
    } else {
        let v = c - 0x1_0000;
        // ? assert(v < 0x10_0000);
        assert((0xD800 | (v >> 10)) == 0xD800 + v / 1024 && (0xDC00 | (v & 0x3FF)) == 0xDC00 + v % 1024) by (bit_vector) requires v < 0x10_0000;  // ◀ W1
        r.push((0xD800 | (v >> 10)) as u16);
        r.push((0xDC00 | (v & 0x3FF)) as u16);
    }
    r
}

} // verus!
