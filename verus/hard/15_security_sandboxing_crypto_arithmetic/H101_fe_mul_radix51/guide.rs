/* Guide for H101 (Field multiplication in radix 2^51).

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
  - From a terminal: `tools/check-file verus/hard/15_security_sandboxing_crypto_arithmetic/H101_fe_mul_radix51/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H101` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a toy field with two or three
limbs of radix 2^12).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, proof fn, proof blocks, fixed-size
arrays and a[i] in specs), by (bit_vector) on & and >> (E125), the split lemma called on every
limb of a carry chain (M182), by (nonlinear_arith) with requires (M021, M025).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A toy field: integers mod q = 2^24 - 3, stored as u32 limbs of radix 2^12, so
// val2(l) = l[0] + l[1] * 2^12. Since 2^24 = q + 3, anything of weight 2^24 is worth 3 times as
// much at weight 1 (mod q). #[verifier::inline] makes each constant the literal itself.
#[verifier::inline]
pub open spec fn pow2_12() -> int { 0x1000int }

#[verifier::inline]
pub open spec fn pow2_24() -> int { 0x100_0000int }

#[verifier::inline]
pub open spec fn q() -> int { 0xFF_FFFDint }  // 2^24 - 3

pub open spec fn val2(l: [u32; 2]) -> int {
    l[0] + l[1] * pow2_12()
}

// ==== Part R ==================================================================================

// R1 · `assert(x * (sum) == (expanded)) by (nonlinear_arith);` changes the GOAL: the default
// solver does not distribute a variable over a sum, not even x * (y0 + y1) == x * y0 + x * y1.
// The nonlinear_arith step proves one row of a schoolbook product: a single limb x times a
// whole number in radix 2^12 is the sum of the products x * y_j at the same (literal) weights.
proof fn r1_row(x: int, y0: int, y1: int, y2: int)
    ensures
        x * (y0 + y1 * pow2_12() + y2 * pow2_24()) == x * y0 + (x * y1) * pow2_12() + (x * y2) * pow2_24(),
{
    // ? assert(x * (y0 + y1) == x * y0 + x * y1);
    assert(x * (y0 + y1 * pow2_12() + y2 * pow2_24()) == x * y0 + (x * y1) * pow2_12() + (x * y2) * pow2_24()) by (nonlinear_arith);  // ◀ R1
}

// R2 · a row lemma called once per limb, after one step that distributes the second factor v
// (named with `let`) over the first sum, changes the CONTEXT: the product becomes a sum of
// plain products x_i * y_j at literal weights. Each product is then one unknown to the linear
// solver, so regrouping the products by weight (the columns) needs no further step.
// Inside the nonlinear_arith step v is only a name: the `let` value is not visible there (second
// probe). The step holds for any v, and that keeps it small.
proof fn r2_rows(x0: int, x1: int, y0: int, y1: int, y2: int)
    ensures
        (x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())
            == x0 * y0 + (x0 * y1 + x1 * y0) * pow2_12() + (x0 * y2 + x1 * y1) * pow2_24()
                + (x1 * y2) * 0x10_0000_0000int,
{
    let v = y0 + y1 * pow2_12() + y2 * pow2_24();
    // ? assert(v == y0 + y1 * pow2_12() + y2 * pow2_24());
    // ? assert(v == y0 + y1 * pow2_12() + y2 * pow2_24()) by (nonlinear_arith);
    assert((x0 + x1 * pow2_12()) * v == x0 * v + (x1 * v) * pow2_12()) by (nonlinear_arith);  // ◀ R2
    r1_row(x0, y0, y1, y2);  // ◀ R2
    r1_row(x1, y0, y1, y2);  // ◀ R2
}

// R3 · `assert(x * y < B) by (nonlinear_arith) requires …;` before a widened product changes
// the GOAL LIST: the exec `(x as u64) * (y as u64)` has an overflow goal, and the default solver
// does not multiply the bounds x < 2^14 and y < 2^14 to get it. The assert proves the bound,
// but nonlinear_arith sees only its own `requires`: each input bound must be restated there.
fn r3_wide(x: u32, y: u32) -> (r: u64)
    requires
        x < 0x4000,
        y < 0x4000,
    ensures
        r == x * y,
        r < 0x1000_0000,
{
    // ? let bad: u64 = (x as u64) * (y as u64);
    assert(x * y < 0x1000_0000) by (nonlinear_arith)
        requires
            x < 0x4000,  // ◀ R3
            y < 0x4000,  // ◀ R3
    ;
    (x as u64) * (y as u64)
}

// R4 · a split lemma on a WIDE word, before narrowing its parts, changes the CONTEXT: after the
// call `x & 0xFFF < 2^12` and `x == (x & 0xFFF) + (x >> 12) * 2^12` are known for the u64 x.
// The casts to u32 are not what is missing (the probe shows that `(x >> 12) as u32` keeps its
// value here); the equation that ties the two parts back to x is.
proof fn r4_split(x: u64)
    ensures
        x & 0xFFF < pow2_12(),
        x == (x & 0xFFF) + (x >> 12) * pow2_12(),
{
    assert(x & 0xFFF < pow2_12()) by (bit_vector);
    assert(x == (x & 0xFFF) + (x >> 12) * pow2_12()) by (bit_vector);
}

fn r4_narrow(x: u64) -> (r: [u32; 2])
    requires
        x < 0x1_0000_0000,
    ensures
        val2(r) == x,
{
    // ? assert((x >> 12) as u32 == x >> 12);
    proof { r4_split(x); }  // ◀ R4
    [(x & 0xFFF) as u32, (x >> 12) as u32]
}

// R5 · `lemma_mod_multiples_vanish(k, x, m);` changes the CONTEXT: (m * k + x) % m == x % m
// becomes known, for any int k and x and any m > 0. It is written for that exact shape:
// (x + k * m) % m is a different term and stays unknown. With a literal modulus such as q()
// and a small context the default solver manages alone; in a big proof it may not, and the
// lemma call then replaces a search that runs out of resources.
proof fn r5_vanish(x: int, k: int, m: int)
    requires
        m > 0,
    ensures
        (m * k + x) % m == x % m,
{
    lemma_mod_multiples_vanish(k, x, m);  // ◀ R5
    // ? assert((x + k * m) % m == x % m);
    // ? assert((x + k * q()) % q() == x % q());
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: a two-limb times a three-limb number, folded mod q. After R2 the product is
// four columns of weights 2^0 .. 2^36; since 2^24 = q + 3 and 2^36 = 2^12 * q + 3 * 2^12, the
// columns of weight 2^24 and 2^36 fold into the columns of weight 2^0 and 2^12 times 3, plus a
// multiple of q. That fold is linear (all weights are literals), so the one call is enough.
proof fn w1_fold(x0: int, x1: int, y0: int, y1: int, y2: int)
    ensures
        (x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())
            == (x0 * y0 + 3 * (x0 * y2 + x1 * y1)) + (x0 * y1 + x1 * y0 + 3 * (x1 * y2)) * pow2_12()
                + ((x0 * y2 + x1 * y1) + (x1 * y2) * pow2_12()) * q(),
{
    r2_rows(x0, x1, y0, y1, y2);  // ◀ W1
}

// W2 · R4 (+ R3's bounds): weak reduction of two wide accumulators c0, c1 (value
// c0 + c1 * 2^12) into two u32 limbs. Carry c0's high part into c1, take the carry out of the
// top, put it back into limb 0 times 3 (it is worth carry * 2^24 = carry * q + 3 * carry), and
// carry limb 0 once more. A split call on every word before its & or >> is used. The second
// output is the top carry: the number of q's dropped, so the value relation is exact.
fn w2_reduce(c0: u64, c1: u64) -> (r: ([u32; 2], u64))
    requires
        c0 < 0x100_0000_0000,  // 2^40
        c1 < 0x100_0000_0000,
    ensures
        r.0[0] < pow2_12(),
        r.0[1] < 0x8_0000,  // 2^19
        val2(r.0) == c0 + c1 * pow2_12() - r.1 * q(),
{
    proof { r4_split(c0); }  // ◀ W2
    let d1 = c1 + (c0 >> 12);
    proof { r4_split(d1); }  // ◀ W2
    let carry = d1 >> 12;
    let e0 = (c0 & 0xFFF) + 3 * carry;
    proof { r4_split(e0); }  // ◀ W2
    ([(e0 & 0xFFF) as u32, ((d1 & 0xFFF) + (e0 >> 12)) as u32], carry)
}

} // verus!
