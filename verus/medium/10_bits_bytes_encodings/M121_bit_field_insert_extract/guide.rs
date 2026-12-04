/* Guide for M121 (Register bit fields).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M121_bit_field_insert_extract/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M121` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (32-bit words; a small value
placed into a zero word, then a mask of the low w bits).
Assumed: Verus basics (fn, requires/ensures, assert, spec fn, proof fn), u32/u64, that spec
arithmetic is on int, and `assert(F) by (bit_vector);` with no requires (E029).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bit32(x, i) is bit i of the 32-bit word x, where bit 0 is the least significant bit. The
// exercise's `bit` is the same definition on u64.
pub open spec fn bit32(x: u32, i: u32) -> bool {
    (x >> i) & 1 == 1
}

// ==== Part R ==================================================================================

// R1 · exec `x << k` (and `x >> k`) adds a SHIFT-AMOUNT goal to the GOAL LIST: on a u32 it needs
// k < 32 ("possible bit shift underflow/overflow"). The shifted VALUE has no overflow goal: bits
// pushed out at the top are dropped, so 0xFFFF_FFFF << 4 is fine.
fn r1_shift(x: u32, k: u32) -> u32
    requires
        k < 32,  // ◀ R1
{
    // ? let bad: u32 = x << (k + 1);
    // ? let top: u32 = 0xFFFF_FFFFu32 << 4u32;
    x << k
}

// R2 · exec `(1u32 << k) - 1` adds an UNDERFLOW goal to the GOAL LIST: 1u32 << k >= 1. The ordinary
// solver knows nothing about `<<`, so it cannot prove it; one bit_vector assert can, given k < 32
// (for k >= 32 the bit-vector value of 1u32 << k is 0). Afterwards the fact is known.
fn r2_low_mask(k: u32) -> u32
    requires
        k < 32,
{
    // ? assert(1u32 << k >= 1);
    assert(1u32 << k >= 1) by (bit_vector) requires k < 32;  // ◀ R2
    (1u32 << k) - 1
}

// R3 · `assert(F) by (bit_vector) requires A1, A2, …;` changes the GOAL LIST, then the GOAL. Each
// A is first proved where the assert stands; then the bit-vector solver proves F from the A's
// ALONE. It does not see the function's requires, and it does not see what a `let` computed: to
// it, r is just some u32. So restate both: the definition of r, and the requires it needs. A
// trailing comma and a `;` on its own line keep every requires line easy to toggle.
fn r3_set_bit(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        bit32(r, k),
{
    let r = x | (1u32 << k);
    // ? assert(bit32(r, k));
    assert(bit32(r, k)) by (bit_vector)
        requires
            r == x | (1u32 << k),  // ◀ R3
            k < 32,  // ◀ R3
            ;
    r
}

// R4 · `sub(a, b)` changes the GOAL: it is a - b computed in the machine type, so sub(1u32 << k, 1)
// is a u32, the value that exec `(1u32 << k) - 1` computes. In spec code (requires, ensures,
// assert) plain `(1u32 << k) - 1` is an int, and `&` does not accept an int: the file is rejected
// before verification ("mismatched types … expected `u32`, found `int`"). So the definition of r
// that the bit-vector solver needs (R3) must be written in u32, with sub. sub wraps around
// (sub(0u32, 1) is 0xFFFF_FFFF), which is why the exec code still needs R2's fact. Only -, +, *
// become int in spec code; <<, >>, &, |, ! on a u32 stay u32, so only the `- 1` is rewritten.
fn r4_keep_low(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        r < (1u32 << k),
{
    assert(1u32 << k >= 1) by (bit_vector) requires k < 32;
    let r = x & ((1u32 << k) - 1);
    // ? assert(sub(0u32, 1) == 0xFFFF_FFFFu32) by (bit_vector);
    assert(r < (1u32 << k)) by (bit_vector)
        requires
            // ? r == x & ((1u32 << k) - 1),
            r == x & sub(1u32 << k, 1),  // ◀ R4
            k < 32,
            ;
    r
}

// R5 · a `forall` over the bit index INSIDE a bit_vector assert changes the CONTEXT: one assert
// proves a fact about every bit, and afterwards the ordinary solver knows the whole forall and
// matches it against a per-bit postcondition. Spec fns like bit32 may appear inside. `j - k` is an
// int: passed to bit32, whose index is a u32, the file is rejected before verification
// ("mismatched types … expected `u32`, found `int`"), so write `(j - k) as u32`.
fn r5_shift_bits(x: u32, k: u32) -> (r: u32)
    requires
        k < 32,
    ensures
        forall|j: u32| j < 32 ==> bit32(r, j) == (k <= j && bit32(x, (j - k) as u32)),
{
    let r = x << k;
    // ? assert(bit32(r, k) == bit32(x, 0));
    // ? assert(forall|j: u32| j < 32 ==> bit32(r, j) == (k <= j && bit32(x, j - k))) by (bit_vector) requires r == x << k, k < 32;
    assert(forall|j: u32| j < 32 ==> bit32(r, j) == (k <= j && bit32(x, (j - k) as u32))) by (bit_vector) requires r == x << k, k < 32;  // ◀ R5
    // ? assert(bit32(r, 31) == bit32(x, (31 - k) as u32));
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R5: place a value v of at most w bits at offset off in a zero word. Bit j of the
// result is bit j - off of v inside the window off..off+w-1, and 0 elsewhere. The bound
// v < 1 << w is what keeps v's bits inside the window, so the bit_vector assert needs it.
fn w1_place(v: u32, off: u32, w: u32) -> (r: u32)
    requires
        off < 32,
        v < (1u32 << w),
    ensures
        forall|j: u32| j < 32 ==> bit32(r, j) == (off <= j && j < off + w && bit32(v, (j - off) as u32)),
{
    // ? let bad: u32 = v << w;
    let r = v << off;
    assert(forall|j: u32| j < 32 ==> bit32(r, j) == (off <= j && j < off + w && bit32(v, (j - off) as u32))) by (bit_vector)
        requires
            r == v << off,  // ◀ W1
            v < (1u32 << w),  // ◀ W1
            ;
    r
}

// W2 · R2 + R4 + R5: keep only the low w bits of x. The mask (1 << w) - 1 has ones in bits 0..w-1;
// R2 makes its `- 1` safe, R4 writes it in spec code, R5 states the result bit by bit. The result
// is also below 2^w, which the same bit_vector assert proves.
fn w2_low_bits(x: u32, w: u32) -> (r: u32)
    requires
        w < 32,
    ensures
        r < (1u32 << w),
        forall|j: u32| j < 32 ==> bit32(r, j) == (j < w && bit32(x, j)),
{
    assert(1u32 << w >= 1) by (bit_vector) requires w < 32;  // ◀ W2
    let r = x & ((1u32 << w) - 1);
    assert(r < (1u32 << w) && forall|j: u32| j < 32 ==> bit32(r, j) == (j < w && bit32(x, j))) by (bit_vector)
        requires
            r == x & sub(1u32 << w, 1),  // ◀ W2
            w < 32,  // ◀ W2
            ;
    r
}

} // verus!
