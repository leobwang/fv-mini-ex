/* Guide for M237 (XOR-swizzled shared-memory tile).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M237_xor_swizzled_smem_offsets/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M237` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a skewed cache, not a tile).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, u32, int), spec `/` and `%` by a
literal, and `assert(F) by (bit_vector);` with `>>` and `&` bridged to `/` and `%` (E137).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A skewed cache with 16 sets. Line a (0 <= a < 16) of page p goes to set
// skew(p, a) = a ^ (p % 16): the low 4 bits of the page number scramble the line index
// (^ is bitwise XOR on u32). slot(p, a) = p * 16 + skew(p, a) numbers the slots page by page.
pub open spec fn skew(p: u32, a: u32) -> u32 {
    a ^ (p % 16)
}

pub open spec fn slot(p: u32, a: u32) -> int {
    p * 16 + skew(p, a)
}

// ==== Part R ==================================================================================

// R1 · `assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;` adds its requires to the
// GOAL LIST, then changes the CONTEXT: afterwards the XOR result is known to be below 16. The
// ordinary solver knows nothing about ^, not even a bound. The bit-vector solver knows ^ exactly,
// but it sees only the assert's own requires: a < 16 in the function's requires is not enough
// (first two probes). BOTH operands must be below 16: the key p % 16 is, by itself (a remainder
// by a literal); a key with no bound is not (third probe: a = 0, p = 16 gives 16), so `a ^ m < 16`
// needs m < 16 in the requires as well.
proof fn r1_small(p: u32, a: u32)
    requires
        a < 16,
    ensures
        skew(p, a) < 16,
{
    // ? assert(a ^ (p % 16) < 16);
    // ? assert(a ^ (p % 16) < 16) by (bit_vector);
    // ? assert(a ^ p < 16) by (bit_vector) requires a < 16;
    assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;  // ◀ R1
}

// R2 · `assert(a1 == a2) by (bit_vector) requires a1 ^ m == a2 ^ m;` changes the CONTEXT: XOR
// with a fixed key m is one-to-one (XOR with m again undoes it), so equal results mean equal
// inputs. Each requires is first a goal for the ordinary solver where the assert stands
// ("requires not satisfied" when it is not known there: the third probe, a1 < 16 is not known
// here). The bit-vector solver unfolds a u32-valued open spec fn such as skew, so the requires
// may also be written with it.
proof fn r2_cancel(p: u32, a1: u32, a2: u32)
    requires
        skew(p, a1) == skew(p, a2),
    ensures
        a1 == a2,
{
    // ? assert(a1 == a2) by (bit_vector);
    // ? assert(a1 == a2) by (bit_vector) requires skew(p, a1) == skew(p, a2);
    // ? assert(a1 == a2) by (bit_vector) requires a1 ^ (p % 16) == a2 ^ (p % 16), a1 < 16;
    assert(a1 == a2) by (bit_vector) requires a1 ^ (p % 16) == a2 ^ (p % 16);  // ◀ R2
}

// R2, the same fact as a round trip: XOR with a key taken from bits that the XOR does not change
// undoes itself. On a byte address x of the skewed cache (16-byte lines, 256-byte pages),
// skew_addr XORs the page bits 8..11 into the line bits 4..7: CuTe's Swizzle<4,4,4>. Applying it
// twice gives x back, one bit-vector fact with no requires (any Swizzle<B,M,S> is like this).
pub open spec fn skew_addr(x: u32) -> u32 {
    x ^ ((x & 0xf00) >> 4)
}

proof fn r2_round_trip(x: u32)
    ensures
        skew_addr(skew_addr(x)) == x,
{
    // ? assert(skew_addr(skew_addr(x)) == x);
    assert(skew_addr(skew_addr(x)) == x) by (bit_vector);  // ◀ R2
}

// R3 · `assert(a ^ m1 != a ^ m2) by (bit_vector) requires m1 != m2;` changes the CONTEXT: one
// input XORed with two different keys gives two different results. Its requires is a goal for
// the ordinary solver, which knows / and % by a literal: two different pages with the same
// p / 16 differ in p % 16 (a probe).
proof fn r3_spread(p1: u32, p2: u32, a: u32)
    requires
        p1 != p2,
        p1 / 16 == p2 / 16,
    ensures
        skew(p1, a) != skew(p2, a),
{
    // ? assert(p1 % 16 != p2 % 16);
    assert(a ^ (p1 % 16) != a ^ (p2 % 16)) by (bit_vector) requires p1 % 16 != p2 % 16;  // ◀ R3
}

// R4 · `assert(p & 15 == p % 16) by (bit_vector);` changes the CONTEXT: in exec code the kernel
// writes the mask p & 15, the spec writes p % 16. To the ordinary solver they are unrelated, so
// a result computed with & does not match a spec written with % until this bridge is known.
fn r4_mask(p: u32, a: u32) -> (s: u32)
    ensures
        s == skew(p, a),
{
    assert(p & 15 == p % 16) by (bit_vector);  // ◀ R4
    a ^ (p & 15)
}

// R5 · a bound on an XOR result before an exec `*`: exec arithmetic checks overflow, and the
// ordinary solver has no bound on a ^ b, so (a ^ m) * 64 may overflow as far as it knows. The R1
// fact (here with the exec mask p & 15) adds the bound, and the overflow goal goes away.
fn r5_scaled(p: u32, a: u32) -> (o: u32)
    requires
        a < 16,
    ensures
        o < 1024,
{
    assert(a ^ (p & 15) < 16) by (bit_vector) requires a < 16;  // ◀ R5
    (a ^ (p & 15)) * 64
}

// ==== Part W ==================================================================================

// W1 · R1 + digits: read slot(p, a) = p * 16 + skew(p, a) back by its digits. With a digit
// 0 <= s < 16 the ordinary solver splits p * 16 + s into p and s by itself (/ and % by a
// literal), but here the digit is an XOR, so its bound comes from R1.
proof fn w1_digits(p: u32, a: u32)
    requires
        a < 16,
    ensures
        slot(p, a) / 16 == p,
        slot(p, a) % 16 == skew(p, a),
{
    // ? assert((p * 16 + 5) / 16 == p);
    assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;  // ◀ W1
}

// W2 · W1 + R3: line a of two different pages in one 16-page group lands in different sets.
// The set of each is a digit (W1, once per page), and the two keys differ (R3).
proof fn w2_sets_differ(p1: u32, p2: u32, a: u32)
    requires
        a < 16,
        p1 != p2,
        p1 / 16 == p2 / 16,
    ensures
        slot(p1, a) % 16 != slot(p2, a) % 16,
{
    w1_digits(p1, a);  // ◀ W2
    w1_digits(p2, a);  // ◀ W2
    assert(a ^ (p1 % 16) != a ^ (p2 % 16)) by (bit_vector) requires p1 % 16 != p2 % 16;  // ◀ W2
}

// W3 · R4 + R5: the exec slot number, computed with the mask as a kernel would. The bound keeps
// the multiply and the add in range (R5), and the bridge makes the result match slot (R4).
fn w3_slot_exec(p: u32, a: u32) -> (o: u32)
    requires
        p < 1000,
        a < 16,
    ensures
        o as int == slot(p, a),
{
    assert(p & 15 == p % 16) by (bit_vector);  // ◀ W3
    assert(a ^ (p & 15) < 16) by (bit_vector) requires a < 16;  // ◀ W3
    p * 16 + (a ^ (p & 15))
}

} // verus!
