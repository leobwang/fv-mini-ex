/* Guide for M182 (Field subtraction with bias and weak reduction).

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
  - From a terminal: `tools/check-file verus/medium/15_security_sandboxing_crypto_arithmetic/M182_fe_sub_reduce/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M182` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an addition, not a subtraction,
in a 2-limb toy field).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, proof fn, proof blocks, fixed-size
arrays and a[i] in specs), by (bit_vector) on & and >> (E125).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy field: integers mod q = 2^24 - 3, stored as two u32 limbs of radix 2^12, so
// val2(l) = l[0] + l[1] * 2^12. Since 2^24 = q + 3, a carry c out of the top limb (worth
// c * 2^24) equals c * q + 3 * c: drop c * q, put 3 * c back into limb 0. #[verifier::inline]
// makes each constant the literal itself, so `l[1] * pow2_12()` and `k * q()` are linear.
#[verifier::inline]
pub open spec fn pow2_12() -> int { 0x1000int }

#[verifier::inline]
pub open spec fn q() -> int { 0xFF_FFFDint }  // 2^24 - 3

pub open spec fn val2(l: [u32; 2]) -> int {
    l[0] + l[1] * pow2_12()
}

// ==== Part R ==================================================================================

// R1 · a bias before a subtraction changes the GOAL: exec `x - y` on u32 must not go below 0, an
// underflow goal that nothing proves for arbitrary limbs. Adding a constant K first, x + K - y,
// is safe when K is at least the bound on y (and x + K fits). Choosing K's limbs as the limbs of
// a multiple of q (here 4q: 4(2^12 - 3) and 4(2^12 - 1)) adds exactly 4q to the value, so the
// class mod q is unchanged. The order matters: x - y + K underflows before K is added. Below,
// each limb gets its K first, then loses y; the `requires` on y is what makes K big enough.
fn r1_sub_biased(x: [u32; 2], y: [u32; 2]) -> (r: [u32; 2])
    requires
        x[0] < 0x2000,
        x[1] < 0x2000,
        y[0] < 0x2000,  // ◀ R1
        y[1] < 0x2000,
    ensures
        val2(r) == val2(x) - val2(y) + 4 * q(),
{
    // ? let bad: u32 = x[0] - y[0];
    // ? let bad: u32 = x[0] - y[0] + 0x3FF4;
    // ? assert(0x3FF4 + 0x3FFC * pow2_12() == 4 * q());
    let mut d0 = x[0];
    let mut d1 = x[1];
    d0 = d0 + 0x3FF4;  // ◀ R1
    d1 = d1 + 0x3FFC;
    d0 = d0 - y[0];
    d1 = d1 - y[1];
    [d0, d1]
}

// R2 · a split lemma, a proof fn on ONE plain word proved by bit_vector, changes the GOAL: the
// default solver knows nothing about & and >>, so it cannot prove `x & 0xFFF < 2^12` or
// `x == (x & 0xFFF) + (x >> 12) * 2^12`. by (bit_vector) proves each on the 32-bit word itself.
// No `requires` is needed: the split holds for every u32. The carry's bound, x >> 12 < 2^20, is
// left out on purpose: from the equation and x < 2^32 the ordinary solver derives it.
proof fn r2_split12(x: u32)
    ensures
        x & 0xFFF < pow2_12(),
        x == (x & 0xFFF) + (x >> 12) * pow2_12(),
{
    // ? assert(x & 0xFFF < pow2_12());
    assert(x & 0xFFF < pow2_12()) by (bit_vector);  // ◀ R2
    assert(x == (x & 0xFFF) + (x >> 12) * pow2_12()) by (bit_vector);  // ◀ R2
}

// R3 · `proof { r2_split12(x[0]); }` in an exec fn changes the CONTEXT: the split's two facts
// about x[0] & 0xFFF and x[0] >> 12 become known. That is what bounds the carry, so the exec
// `+` that adds it to the next limb cannot overflow, and what makes the value relation linear
// arithmetic. Carrying from limb 0 into limb 1 keeps the value exactly.
fn r3_carry(x: [u32; 2]) -> (r: [u32; 2])
    requires
        x[1] < 0x1000,
    ensures
        r[0] < pow2_12(),
        val2(r) == val2(x),
{
    proof { r2_split12(x[0]); }  // ◀ R3
    // ? assert(x[0] >> 12 < 0x10_0000);
    [x[0] & 0xFFF, x[1] + (x[0] >> 12)]
}

// R4 · folding the top carry changes the CONTEXT the same way, with a factor: the carry c out of
// limb 1 is worth c * 2^24 = c * q + 3 * c, so 3 * c goes into limb 0 and the value drops by
// exactly c * q. The relation is linear (q() is a literal), so after the split the verifier
// proves it by itself; a congruence mod the literal q then needs no lemma either. A fold
// without the factor 3 loses 2 * c and the relation fails.
fn r4_fold(x: [u32; 2]) -> (r: [u32; 2])
    requires
        x[0] < 0x1000,
    ensures
        r[1] < pow2_12(),
        val2(r) == val2(x) - (x[1] >> 12) * q(),
{
    proof { r2_split12(x[1]); }  // ◀ R4
    let c = x[1] >> 12;
    let r = [x[0] + 3 * c, x[1] & 0xFFF];
    // ? let r = [x[0] + c, x[1] & 0xFFF];
    r
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: weak-reduced addition in the toy field. Add limb by limb (no bias needed:
// nothing goes below 0), split both sums, carry limb 0 into limb 1 (R3), fold the top carry into
// limb 0 times 3 (R4). The result's limbs are just above 12 bits, and r.1, the top carry, says
// how many q were dropped.
fn w1_add(x: &[u32; 2], y: &[u32; 2]) -> (r: ([u32; 2], u32))
    requires
        x[0] < 0x2000,
        x[1] < 0x2000,
        y[0] < 0x2000,
        y[1] < 0x2000,
    ensures
        r.0[0] < pow2_12() + 3 * 4,
        r.0[1] < pow2_12() + 4,
        val2(r.0) == val2(*x) + val2(*y) - r.1 * q(),
{
    let t0 = x[0] + y[0];
    let t1 = x[1] + y[1];
    proof { r2_split12(t0); }  // ◀ W1
    proof { r2_split12(t1); }  // ◀ W1
    let c0 = t0 >> 12;
    let c1 = t1 >> 12;
    ([(t0 & 0xFFF) + 3 * c1, (t1 & 0xFFF) + c0], c1)
}

} // verus!
