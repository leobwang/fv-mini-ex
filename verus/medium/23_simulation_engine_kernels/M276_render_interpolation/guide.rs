/* Guide for M276 (Render interpolation between two physics states).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose. (R3 has a probe but no step.)
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M276_render_interpolation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M276` runs every experiment and
    prints what it says (it needs solution.rs in the folder).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no clock, no interpolation).
Assumed: Verus basics (fn, requires/ensures, if, u32/i32/u64/i64, casts with `as`, arithmetic in spec
code on int, proof fn; to read the exercise's Clock also a struct with a `&self` method and a Ghost field).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A download of SIZE bytes, whose progress is shown in thousandths; and money in cents, of which a
// partner gets the part n / 100 or n / 256.
const SIZE: u64 = 48_000_000;

// ==== Part R ==================================================================================

// R1 · `x * K / N` with literals (or constants) K and N: multiply first, then divide. This changes the
// GOAL LIST: the product must fit, so x needs a bound. The other order, x / N * K, fits easily but is a
// different number: whole-number division throws the fraction away before it is scaled up.
fn r1_progress(done: u64) -> (r: u64)
    requires
        done <= 0xFFFF_FFFF_FFFF,  // ◀ R1
    ensures
        r == (done * 1000) / SIZE as int,
{
    // ? let early = done / SIZE * 1000; assert(early == (done * 1000) / SIZE as int);
    done * 1000 / SIZE
}

// R2 · a narrowing cast `q as u16` changes the CONTEXT: the result equals q only when q is known to fit.
// There is no overflow error for a cast: what fails is a later goal. A quotient by a literal or a
// constant inherits its bound from the number that is divided: t < 1000 * SIZE gives t / SIZE < 1000.
fn r2_narrow(t: u64) -> (r: u16)
    requires
        t < 1000 * SIZE,  // ◀ R2
    ensures
        r == t as int / SIZE as int,
{
    let q = t / SIZE;
    // ? assert(q < 1000);
    q as u16
}

// R3 · widening before the operation changes the GOAL: the difference of two i32 values can need 33
// bits, but both operands fit in an i64 with room to spare, and so does the difference.
fn r3_change(before: i32, now: i32) -> (z: i64)
    ensures
        z == now - before,
{
    // ? let bad: i32 = now - before;
    now as i64 - before as i64
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the CONTEXT: afterwards F is known. The
// verifier does not multiply inequalities by itself: from n <= 100 it does not find w * n <= w * 100.
// The special solver does, but it sees only A and the types of the variables in F (here w >= 0 and
// n >= 0, because they are u32). The function's `requires` must be repeated in A.
fn r4_share(w: u32, n: u32) -> (r: u64)
    requires
        n <= 100,
    ensures
        r <= w * 100,
{
    // ? assert(w * n <= w * 100);
    // ? assert(w * n <= w * 100) by (nonlinear_arith);
    assert(w * n <= w * 100) by (nonlinear_arith) requires n <= 100;  // ◀ R4
    w as u64 * n as u64
}

// R5 · the SIGN of a factor decides the direction: multiplying n <= 100 by w gives w * n <= w * 100 for
// w >= 0, and w * n >= w * 100 for w < 0 (n = 50, w = -2: -100 >= -200). So split on the sign with
// `if`, and repeat the sign in the `requires` of the assert. Each fact there must itself be known where
// the assert stands, so the assert goes inside the branch.
proof fn r5_sign(w: int, n: int)
    requires
        0 <= n <= 100,
    ensures
        w >= 0 ==> w * n <= w * 100,
        w < 0 ==> w * n >= w * 100,
{
    // ? assert(w * n <= w * 100) by (nonlinear_arith) requires 0 <= n <= 100;
    // ? assert(w * n <= w * 100) by (nonlinear_arith) requires 0 <= n <= 100, w >= 0;
    if w >= 0 {
        assert(w * n <= w * 100) by (nonlinear_arith) requires n <= 100, w >= 0;  // ◀ R5
    } else {
        assert(w * n >= w * 100) by (nonlinear_arith) requires n <= 100, w < 0;  // ◀ R5
    }
}

// R6 · `assert((q >> k) == q / 2^k) by (bit_vector);` changes the CONTEXT. Exec `>>` on a signed
// integer rounds down, exactly like `/` in spec code, but the verifier does not connect the two. The
// bit-vector solver proves the link. Exec `/` is no way round: on signed integers it rounds toward
// zero, so -1 / 8 is 0 in exec code and -1 in spec code.
fn r6_eighth(q: i64) -> (r: i64)
    ensures
        r == q as int / 8,
{
    // ? let bad = q / 8; assert(bad == q as int / 8);
    // ? assert((q >> 3) == q / 8);
    assert((q >> 3) == q / 8) by (bit_vector);  // ◀ R6
    q >> 3
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: what is left of w cents after a partner takes the part n / 256, rounded down.
//   Compute in u64 (R3), with the product bounded first (R4). A bound on the product carries over to
//   the quotient by itself, so the difference cannot go below 0, and the last cast keeps it (R2).
fn w1_rest(w: u32, n: u32) -> (r: u32)
    requires
        n <= 256,
    ensures
        r == w - (w * n) / 256,
        r <= w,
{
    assert(w * n <= w * 256) by (nonlinear_arith) requires n <= 256;  // ◀ W1
    let part = w as u64 * n as u64 / 256;
    // ? assert(part <= w);
    // ? let bad: u32 = w * n / 256;
    (w as u64 - part) as u32
}

} // verus!
