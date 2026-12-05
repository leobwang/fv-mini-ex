/* Guide for M212 (SECDED Hamming(8,4)).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M212_secded_8_4/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M212` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Hamming code, no syndrome).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, proof { } blocks in exec code),
u8 and its operators >> << & | ^, enums and their constructors.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A parity byte: bits 0-6 carry a 7-bit value x (x < 128) and bit 7 is an even-parity bit, chosen so
// that the XOR of all 8 bits is 0. One flipped bit is detected (the XOR becomes 1), but not located.
// par7(x) is the XOR of bits 0-6 of x, as 0 or 1.
pub open spec fn par7(x: u8) -> u8 {
    ((x >> 0u8) ^ (x >> 1u8) ^ (x >> 2u8) ^ (x >> 3u8) ^ (x >> 4u8) ^ (x >> 5u8) ^ (x >> 6u8)) & 1
}

// with_par(x): x with its parity bit placed at bit 7.
pub open spec fn with_par(x: u8) -> u8 {
    x | (par7(x) << 7u8)
}

// par8(c): the XOR of all 8 bits of c; 0 on a good parity byte.
pub open spec fn par8(c: u8) -> u8 {
    par7(c) ^ ((c >> 7u8) & 1)
}

// low7(c): the value carried in bits 0-6.
pub open spec fn low7(c: u8) -> u8 {
    c & 0x7F
}

// The checker's verdict, and the checker.
pub enum Check {
    Good(u8),
    Bad,
}

pub open spec fn check(c: u8) -> Check {
    if par8(c) == 0 { Check::Good(low7(c)) } else { Check::Bad }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector);` changes the GOAL: F is handed to the bit-vector solver, which
// knows what >> << & | ^ compute and unfolds open, non-recursive spec fns (par7 inside with_par).
// The ordinary solver treats those operators as unknown functions, even on literals. Use it to
// test a bit-level spec fn on a few values before proving anything about it.
proof fn r1_literal()
    ensures
        with_par(0x03u8) == 0x03u8,
        with_par(0x07u8) == 0x87u8,
{
    // ? assert(with_par(0x07u8) == 0x87u8);
    assert(with_par(0x03u8) == 0x03u8 && with_par(0x07u8) == 0x87u8) by (bit_vector);  // ◀ R1
}

// R2 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST: each A is first a goal at that
// point, then the bit-vector solver proves F from A alone, for every value of F's variables at once.
// It does not see the function's `requires`: a fact F needs (here x < 128, so bit 7 of x is free)
// is restated in the assert's own `requires`.
proof fn r2_requires(x: u8)
    requires
        x < 128,
    ensures
        low7(with_par(x)) == x,
        par8(with_par(x)) == 0,
{
    // ? assert(low7(with_par(x)) == x && par8(with_par(x)) == 0) by (bit_vector);
    assert(low7(with_par(x)) == x && par8(with_par(x)) == 0) by (bit_vector) requires x < 128;  // ◀ R2
}

// R3 · `c ^ (1u8 << i)` is c with bit i flipped (an error at position i), for i < 8. In the
// bit-vector solver a shift by 8 or more gives 0, which flips nothing, so `i < 8` goes in the
// assert's `requires`: one flipped bit always changes par8.
proof fn r3_flip(c: u8, i: u8)
    requires
        i < 8,
    ensures
        par8(c ^ (1u8 << i)) != par8(c),
{
    // ? assert(par8(c ^ (1u8 << i)) != par8(c)) by (bit_vector);
    assert(par8(c ^ (1u8 << i)) != par8(c)) by (bit_vector) requires i < 8;  // ◀ R3
}

// R4 · an enum result changes the GOAL in two parts. The bit-vector solver handles only integers
// and bools: an assert that mentions Check::Good(..) is rejected before verification ("unsupported
// for bit-vector"). So assert, by (bit_vector), the u8 facts the if-chain tests and returns (par8
// is 0, the payload low7 is x); the ordinary solver then unfolds check and picks the branch.
proof fn r4_enum(x: u8)
    requires
        x < 128,
    ensures
        check(with_par(x)) == Check::Good(x),
{
    // ? assert(par8(with_par(x)) == 0);
    assert(par8(with_par(x)) == 0 && low7(with_par(x)) == x) by (bit_vector) requires x < 128;  // ◀ R4
}

// R5 · two errors at i and j: `c ^ (1u8 << i) ^ (1u8 << j)`. They are two errors only when
// i != j; at i == j the flips cancel and c comes back. That fact goes in the `requires` too.
proof fn r5_two(c: u8, i: u8, j: u8)
    requires
        i < 8,
        j < 8,
        i != j,
    ensures
        c ^ (1u8 << i) ^ (1u8 << j) != c,
{
    // ? assert(c ^ (1u8 << i) ^ (1u8 << j) != c) by (bit_vector) requires i < 8, j < 8;
    assert(c ^ (1u8 << i) ^ (1u8 << j) != c) by (bit_vector) requires i < 8, j < 8, i != j;  // ◀ R5
}

// R6 · an exec shift `1u8 << s` adds an OVERFLOW goal: s < 8 ("possible bit shift underflow/
// overflow"). When s is computed with bit operators the ordinary solver cannot bound it: prove the
// bound by (bit_vector) in a proof block. The bit-vector solver does not see `let`s, so state the
// bound about the parameters: here about slot(cmd), the spec fn whose body s copies (R7 makes the
// two known equal, so the bound carries over to s).
pub open spec fn slot(cmd: u8) -> u8 {
    cmd >> 5u8  // the top 3 bits of a command byte: a bit position 0-7
}

fn r6_toggle(c: u8, cmd: u8) -> (r: u8)
    ensures
        r == c ^ (1u8 << slot(cmd)),
{
    let s = cmd >> 5u8;
    proof {
        // ? assert(s < 8) by (bit_vector);
        assert(slot(cmd) < 8) by (bit_vector);  // ◀ R6
    }
    c ^ (1u8 << s)
}

// R7 · exec code cannot call a spec fn, but exec >> & ^ are the same operators as in spec code.
// An exec expression written exactly as the spec fn's body is known equal to it by unfolding, with
// no step. One written differently (here par8 computed by folding: 3 XORs instead of 8) is linked
// to the spec fn with a bit_vector assert about the parameters, as in R6.
fn r7_mirror(c: u8) -> (r: Check)
    ensures
        r == check(c),
{
    let t = c ^ (c >> 4u8);
    let t = t ^ (t >> 2u8);
    let p = (t ^ (t >> 1u8)) & 1;
    proof {
        // ? assert(p == par8(c)) by (bit_vector);
        assert(((c ^ (c >> 4u8)) ^ ((c ^ (c >> 4u8)) >> 2u8) ^ (((c ^ (c >> 4u8)) ^ ((c ^ (c >> 4u8)) >> 2u8)) >> 1u8)) & 1 == par8(c)) by (bit_vector);  // ◀ R7
    }
    if p == 0 { Check::Good(c & 0x7F) } else { Check::Bad }
}

// ==== Part W ==================================================================================

// W1 · R3 + R4: the checker catches every single error. The bit-vector assert states the u8 fact
// the if-chain tests (par8 is 1, so the else branch) with both `requires` restated (R2, R3); the
// ordinary solver then unfolds check (R4).
proof fn w1_detects_one(x: u8, i: u8)
    requires
        x < 128,
        i < 8,
    ensures
        check(with_par(x) ^ (1u8 << i)) == Check::Bad,
{
    assert(par8(with_par(x) ^ (1u8 << i)) == 1) by (bit_vector) requires x < 128, i < 8;  // ◀ W1
}

} // verus!
