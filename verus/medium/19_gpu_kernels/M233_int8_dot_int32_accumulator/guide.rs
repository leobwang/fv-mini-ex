/* Guide for M233 (int8 dot product never overflows int32).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M233_int8_dot_int32_accumulator/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M233` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer rows of u8
pixels, not int8 operands).
Assumed: Verus basics (fn, proof fn, requires/ensures, for loops with invariants, Vec and v@,
spec fn with decreases) and M037 (prefix sums: loop isolation, overflow goals and widening, a
running bound `t <= i * K`, unfolding a last-element spec fn with `=~=`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer row is a Seq<u8> of pixel intensities, 0 to 255. Each spec fn below peels off
// the LAST pixel, like M037's sum.
// glow(s) = s[0] * s[0] + s[1] * s[1] + ...   (the row's energy: a sum of squares)
pub open spec fn glow(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { glow(s.drop_last()) + s.last() as int * s.last() as int }
}

// drift(p, q) = (p[0] - q[0]) + (p[1] - q[1]) + ...   (two rows, peeled together; may be < 0)
pub open spec fn drift(p: Seq<u8>, q: Seq<u8>) -> int
    decreases p.len(),
{
    if p.len() == 0 || q.len() == 0 { 0 } else { drift(p.drop_last(), q.drop_last()) + p.last() - q.last() }
}

// lum(s) = s[0] + s[1] + ...   (the row's brightness)
pub open spec fn lum(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { lum(s.drop_last()) + s.last() }
}

// gray(n) = a row of n pixels, all 200.
pub open spec fn gray(n: nat) -> Seq<u8> {
    Seq::new(n, |k: int| 200u8)
}

// ==== Part R ==================================================================================

// R1 · `assert(x * y <= P) by (nonlinear_arith) requires A, B;` changes the CONTEXT, and it has
// to come BEFORE the exec `x * y`. Verus does not bound a product of two variables by itself,
// so the overflow goal of `x * y` fails even when both factors are small. nonlinear_arith proves
// the bound from its own `requires` only (plus the type range of x and y: here u16, not the
// u8 they came from). The bound then also discharges the multiply's overflow goal.
fn r1_blend(px: u8, alpha: u8) -> (z: u16)
    ensures
        z == px * alpha,
{
    let x = px as u16;
    let y = alpha as u16;
    // ? let early = x * y;
    // ? assert(x * y <= 65025);
    // ? assert(x * y <= 65025) by (nonlinear_arith);
    assert(x * y <= 65025) by (nonlinear_arith) requires x <= 255, y <= 255;  // ◀ R1
    x * y
}

// R2 · a SIGNED running total needs both sides of its bound in the invariant:
// `-(i * P) <= t` and `t <= i * P`. Each side guards one direction of the overflow goal of
// `t + d[i]`: without the lower side the verifier cannot rule out going below the type's MIN.
fn r2_net(d: &Vec<i16>) -> (t: i16)
    requires
        d.len() <= 300,
        forall|k: int| 0 <= k < d.len() ==> -100 <= #[trigger] d[k] <= 100,
    ensures
        -(d.len() * 100) <= t <= d.len() * 100,
{
    let mut t: i16 = 0;
    for i in 0..d.len()
        invariant
            d.len() <= 300,
            forall|k: int| 0 <= k < d.len() ==> -100 <= #[trigger] d[k] <= 100,
            -(i * 100) <= t,  // ◀ R2
            t <= i * 100,  // ◀ R2
    {
        t = t + d[i];
    }
    t
}

// R3 · a spec fn that peels the last element of TWO sequences unfolds on prefixes only after one
// `=~=` per sequence: each says "the longer prefix without its last element is the shorter
// prefix" for that sequence. Either one alone leaves the unfolding stuck.
proof fn r3_unfold(p: Seq<u8>, q: Seq<u8>, k: int)
    requires
        p.len() == q.len(),
        0 <= k < p.len(),
    ensures
        drift(p.subrange(0, k + 1), q.subrange(0, k + 1)) == drift(p.subrange(0, k), q.subrange(0, k)) + p[k] - q[k],
{
    assert(p.subrange(0, k + 1).drop_last() =~= p.subrange(0, k));  // ◀ R3
    assert(q.subrange(0, k + 1).drop_last() =~= q.subrange(0, k));  // ◀ R3
}

// R4 · a fact about a spec fn on a row of ANY length n needs a proof fn by induction on n: in the
// step, the recursive call gives the fact for n - 1, and `=~=` says the row of length n without
// its last element is the row of length n - 1. The verifier unfolds a recursive spec fn one level
// only, so it cannot evaluate lum(gray(1000)) by itself.
proof fn r4_lum_gray(n: nat)
    ensures
        lum(gray(n)) == 200 * n,
    decreases n,
{
    if n > 0 {
        // ? assert(gray(n)[0] == 200);
        r4_lum_gray((n - 1) as nat);  // ◀ R4
        assert(gray(n).drop_last() =~= gray((n - 1) as nat));  // ◀ R4
    }
}

// R5 · `exists|s: Seq<T>| … #[trigger] f(s) …` is proved once the term f(w) appears at a witness
// sequence w and the body holds there. A lemma call whose `ensures` mentions f(w) is enough: it
// puts the term in the CONTEXT together with its value. No extra `assert` is needed.
proof fn r5_bright_row()
    ensures
        exists|s: Seq<u8>| s.len() == 1000 && #[trigger] lum(s) > 199_000,
{
    // ? assert(lum(gray(1000)) == 200_000);
    r4_lum_gray(1000);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + M037: the energy of a row of at most 1000 pixels, accumulated in u32.
//   invariant: t is glow of the scanned prefix, and t <= i * 65025 (one square is <= 65025);
//   body: unfold glow one pixel (=~=), bound the square BEFORE multiplying (R1), add;
//   after the loop: the scanned prefix is all of s.
fn w1_glow(s: &Vec<u8>) -> (t: u32)
    requires
        s.len() <= 1000,
    ensures
        t == glow(s@),
{
    let mut t: u32 = 0;
    for i in 0..s.len()
        invariant
            s.len() <= 1000,
            t == glow(s@.subrange(0, i as int)),  // ◀ W1
            t <= i * 65025,  // ◀ W1
    {
        assert(s@.subrange(0, i + 1).drop_last() =~= s@.subrange(0, i as int));  // ◀ W1
        let x = s[i] as u32;
        assert(x * x <= 65025) by (nonlinear_arith) requires x <= 255;  // ◀ W1
        t = t + x * x;
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);  // ◀ W1
    t
}

// W2 · R2 + R3: the drift between two rows of at most 128 pixels, accumulated in i16.
//   invariant: t is drift of the two scanned prefixes, and -(i * 255) <= t <= i * 255 (signed);
//   body: unfold drift on both rows (R3), add; after the loop: both prefixes are the whole rows.
fn w2_drift(p: &Vec<u8>, q: &Vec<u8>) -> (t: i16)
    requires
        p.len() == q.len(),
        p.len() <= 128,
    ensures
        t == drift(p@, q@),
{
    let mut t: i16 = 0;
    for i in 0..p.len()
        invariant
            p.len() == q.len(),
            p.len() <= 128,
            t == drift(p@.subrange(0, i as int), q@.subrange(0, i as int)),
            -(i * 255) <= t <= i * 255,  // ◀ W2
    {
        assert(p@.subrange(0, i + 1).drop_last() =~= p@.subrange(0, i as int));  // ◀ W2
        assert(q@.subrange(0, i + 1).drop_last() =~= q@.subrange(0, i as int));  // ◀ W2
        t = t + (p[i] as i16 - q[i] as i16);
    }
    assert(p@.subrange(0, p.len() as int) =~= p@);  // ◀ W2
    assert(q@.subrange(0, q.len() as int) =~= q@);  // ◀ W2
    t
}

} // verus!
