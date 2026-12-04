/* Guide for H102 (Canonical field representative).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H102_fe_freeze_canonical/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H102` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a canonical SUM of two
elements, not the freeze of one, in a 2-limb toy field).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, proof fn, proof blocks, fixed-size
arrays and a[i] in specs), by (bit_vector) on & and >> (E125), the split lemma and carry chain of
M182.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy field: integers mod m = 2^24 - 3, stored as two u32 limbs of radix 2^12, so
// val2(l) = l[0] + l[1] * 2^12. 2^24 = m + 3, so m and 2^24 differ by 3, the way p and 2^255
// differ by 19. #[verifier::inline] makes each constant the literal itself, so `k * m()` and
// `l[1] * pow2_12()` are linear.
#[verifier::inline]
pub open spec fn pow2_12() -> int { 0x1000int }

#[verifier::inline]
pub open spec fn pow2_24() -> int { 0x100_0000int }

#[verifier::inline]
pub open spec fn m() -> int { 0xFF_FFFDint }  // 2^24 - 3

pub open spec fn val2(l: [u32; 2]) -> int {
    l[0] + l[1] * pow2_12()
}

// ==== Part R ==================================================================================

// R1 · a split lemma on one plain word (M182's, at bit 12) changes the GOAL: the default solver
// knows nothing about & and >>, so it cannot prove `x & 0xFFF < 2^12` or
// `x == (x & 0xFFF) + (x >> 12) * 2^12`. by (bit_vector) proves each on the word itself.
proof fn r1_split12(x: u32)
    ensures
        x & 0xFFF < pow2_12(),
        x == (x & 0xFFF) + (x >> 12) * pow2_12(),
{
    // ? assert(x & 0xFFF < pow2_12());
    assert(x & 0xFFF < pow2_12()) by (bit_vector);  // ◀ R1
    assert(x == (x & 0xFFF) + (x >> 12) * pow2_12()) by (bit_vector);  // ◀ R1
}

// R2 · a carry chain computes a QUOTIENT, and its contract is a two-sided bound. Carry limb 0
// into limb 1 and keep only the carry k out of the top: then val2(x) = (the two kept 12-bit
// parts) + k * 2^24, and the kept parts lie in [0, 2^24). So k * 2^24 <= val2(x) <
// k * 2^24 + 2^24: k is val2(x) divided by 2^24, rounded down, stated without `/`. One split per
// carried word makes this linear arithmetic, which the verifier finishes alone.
fn r2_top_carry(x: [u32; 2]) -> (k: u32)
    requires
        x[1] < 0x2000,
    ensures
        k * pow2_24() <= val2(x),
        val2(x) < k * pow2_24() + pow2_24(),
{
    proof { r1_split12(x[0]); }  // ◀ R2
    let t = x[1] + (x[0] >> 12);
    proof { r1_split12(t); }  // ◀ R2
    // ? assert(val2(x) == (x[0] & 0xFFF) + (t & 0xFFF) * pow2_12() + (t >> 12) * pow2_24());
    t >> 12
}

// R3 · an OFFSET turns the quotient into a comparison. Carry v + 3 instead of v (3 = 2^24 - m):
// the quotient k of v + 3 by 2^24 is 1 exactly when v >= m. Together with v < 2m (so k is 0 or
// 1), the two-sided bound by 2^24 becomes a two-sided bound by m: k * m <= v < k * m + m. The
// verifier derives it by itself, but only from both bounds on k and the bound v < 2m.
proof fn r3_offset(v: int, k: int)
    requires
        0 <= v,
        v < 2 * m(),  // ◀ R3
        k * pow2_24() <= v + 3,  // ◀ R3
        v + 3 < k * pow2_24() + pow2_24(),  // ◀ R3
    ensures
        k <= 1,
        k * m() <= v,
        v < k * m() + m(),
{
    // ? assert(k == 1 ==> v >= m());
}

// R4 · a call of an exec helper changes the CONTEXT by its ensures ONLY: the caller learns
// nothing from the helper's body, not even the value it returns. So the facts proved inside the
// helper (its splits, its intermediate words) do not crowd the caller's proof; the ensures is a
// summary. Without the ensures the caller knows nothing about the result.
fn r4_low_part(x: u32) -> (lo: u32)
    ensures
        lo < pow2_12(),  // ◀ R4
{
    proof { r1_split12(x); }
    x & 0xFFF
}

fn r4_caller(x: u32) -> (s: u32)
    ensures
        s < 2 * pow2_12(),
{
    let a = r4_low_part(x);
    // ? assert(a == x & 0xFFF);
    a + a
}

// R5 · a branch-free conditional subtraction: add 3k to limb 0, carry, and mask the top limb to
// 12 bits. Masking drops the carry c out of the top, so val2(r) = val2(x) + 3k - c * 2^24. When
// k is the right quotient (k * m <= val2(x) < k * m + m), val2(x) - k * m and val2(r) both lie in
// [0, 2^24) and differ by (c - k) * 2^24, so c == k and val2(r) = val2(x) - k * m. No `if`: the
// same instructions run for k = 0 and k = 1.
fn r5_cond_sub(x: [u32; 2], k: u32) -> (r: [u32; 2])
    requires
        x[0] < 0x2000,
        x[1] < 0x2000,
        k <= 1,
        k * m() <= val2(x),  // ◀ R5
        val2(x) < k * m() + m(),  // ◀ R5
    ensures
        r[0] < pow2_12(),
        r[1] < pow2_12(),
        val2(r) == val2(x) - k * m(),
{
    let t0 = x[0] + 3 * k;
    proof { r1_split12(t0); }  // ◀ R5
    let t1 = x[1] + (t0 >> 12);
    proof { r1_split12(t1); }  // ◀ R5
    let r = [t0 & 0xFFF, t1 & 0xFFF];
    // ? let r = [t0 & 0xFFF, t1];
    r
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: the canonical sum of two canonical toy elements (limbs < 2^12, value
// < m). Their limb-wise sum s has value < 2m. A helper computes the quotient of s by m: R2's
// carry chain on s + 3 (R3's offset), with the two-sided bound by m as its ensures (R4). Then
// R5's conditional subtraction gives a value below m. The second output r.1 is the quotient.
fn w1_quotient(s: [u32; 2]) -> (k: u32)
    requires
        s[0] < 0x2000,
        s[1] < 0x2000,
        val2(s) < 2 * m(),
    ensures
        k * m() <= val2(s),  // ◀ W1
        val2(s) < k * m() + m(),  // ◀ W1
{
    r2_top_carry([s[0] + 3, s[1]])
}

fn w1_add_canonical(x: &[u32; 2], y: &[u32; 2]) -> (r: ([u32; 2], u32))
    requires
        x[0] < pow2_12(),
        x[1] < pow2_12(),
        val2(*x) < m(),
        y[0] < pow2_12(),
        y[1] < pow2_12(),
        val2(*y) < m(),
    ensures
        r.0[0] < pow2_12(),
        r.0[1] < pow2_12(),
        val2(r.0) < m(),
        val2(r.0) == val2(*x) + val2(*y) - r.1 * m(),
{
    let s = [x[0] + y[0], x[1] + y[1]];
    let k = w1_quotient(s);
    (r5_cond_sub(s, k), k)
}

} // verus!
