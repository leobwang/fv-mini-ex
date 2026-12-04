/* Guide for E129 (Same cache line by XOR).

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
  - From a terminal: `tools/check-file verus/easy/E129_same_cache_line_by_xor/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E129` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u32 addresses and 256-byte
blocks instead of u64 addresses and 64-byte lines).
Assumed: Verus basics (fn, requires/ensures, let, u32/u64, spec fn), and E113's
`assert(F) by (bit_vector) requires A;` with a spec fn inside F.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Addresses are u32. Memory is cut into aligned 256-byte blocks. The mask 0xFFFF_FF00 clears the
// low 8 bits of an address, which gives the first address of its block, so x and y lie in the
// same block exactly when the masked values agree.
spec fn same_block(x: u32, y: u32) -> bool { x & 0xFFFF_FF00 == y & 0xFFFF_FF00 }

// ==== Part R ==================================================================================

// R1 · `x ^ y` (bitwise XOR) changes the CONTEXT only through the bit-vector solver: bit i of
// x ^ y is 1 exactly where x and y differ, so x ^ y == 0 exactly when x == y. The ordinary solver
// does not know what ^ computes. The fact is an equality between two bools (each side true or
// false), which reads "if and only if"; `by (bit_vector)` proves it for every x and y.
fn r1_equal(x: u32, y: u32) -> (r: bool)
    ensures
        r == (x == y),
{
    // ? assert(((x ^ y) == 0) == (x == y));
    assert(((x ^ y) == 0) == (x == y)) by (bit_vector);  // ◀ R1
    (x ^ y) == 0
}

// R2 · `(x ^ y) < 0x100` compares only the high bits, and the bit-vector solver links it to a spec
// fn, which changes the CONTEXT. x ^ y is below 0x100 = 2^8 exactly when its bits 31..8 are all 0,
// that is, when x and y agree on bits 31..8. The solver unfolds same_block inside the fact, and it
// also handles / by a power of two (see the probes).
fn r2_same_block(x: u32, y: u32) -> (r: bool)
    ensures
        r == same_block(x, y),
{
    // ? assert(((x ^ y) < 0x100) == same_block(x, y));
    assert(((x ^ y) < 0x100) == same_block(x, y)) by (bit_vector);  // ◀ R2
    // ? assert(((x ^ y) < 0x100) == (x as nat / 0x100 == y as nat / 0x100)) by (bit_vector);
    // ? assert(((x ^ y) <= 0x100) == same_block(x, y)) by (bit_vector);
    (x ^ y) < 0x100
}

// R3 · a `let`-bound name inside a bit_vector fact changes the GOAL LIST: the solver sees only the
// fact and the assert's own `requires`, so to it `d` and `r` are arbitrary values. Each `requires`
// line, such as `d == x ^ y`, is first a goal where the assert stands (the `let` proves it), then
// a fact for the solver. A fact written about x and y themselves needs no `requires` at all.
fn r3_named(x: u32, y: u32) -> (r: bool)
    ensures
        r == same_block(x, y),
{
    let d = x ^ y;
    let r = d < 0x100;
    // ? assert(r == same_block(x, y)) by (bit_vector);
    assert(r == same_block(x, y)) by (bit_vector)
        requires
            d == x ^ y,  // ◀ R3
            r == (d < 0x100),  // ◀ R3
    ;
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: x and y lie in the same 256-byte block but are different bytes. One XOR,
// d = x ^ y, answers both: below 0x100 (same block, R2) and not 0 (different bytes, R1). The
// assert names d and r, so its `requires` says what each one is (R3).
fn w1_same_block_other_byte(x: u32, y: u32) -> (r: bool)
    ensures
        r == (same_block(x, y) && x != y),
{
    let d = x ^ y;
    let r = d < 0x100 && d != 0;
    // ? assert(r == (same_block(x, y) && x != y));
    assert(r == (same_block(x, y) && x != y)) by (bit_vector)
        requires
            d == x ^ y,  // ◀ W1
            r == (d < 0x100 && d != 0),  // ◀ W1
    ;
    r
}

} // verus!
