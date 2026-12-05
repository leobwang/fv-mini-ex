/* Guide for M232 (Masked 2D tile load stays in bounds).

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
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M232_triton_masked_tile_load/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M232` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffers, not matrix tiles).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, usize,
Vec and v@, Vec::new/push, spec fn), `by (nonlinear_arith)` (E016, M057), and the masked load of
E136.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer of h rows of w pixels, stored row by row in one Vec: pixel (y, x), row y and
// column x, sits at fb[y * w + x], and fb.len() == h * w. A padded framebuffer stores each row in
// `pitch` slots, of which the first w are pixels: pixel (y, x) sits at fb[y * pitch + x].
// A checkerboard colours pixel (y, x) shade(y + x): 255 where y + x is even, 0 where it is odd.
pub open spec fn shade(s: int) -> u8 {
    if s % 2 == 0 { 255 } else { 0 }
}

// ==== Part R ==================================================================================

// R1 · `assert(y * w + x < h * w) by (nonlinear_arith) requires y < h, x < w;` adds the requires
// to the GOAL LIST, then changes the CONTEXT: the flat index of an in-range pixel is below the
// buffer's length. Without it the verifier cannot compare the opaque products y * w and h * w, so
// both the exec `y * w` (overflow) and the read are unproved. nonlinear_arith sees only its own
// requires and the types of the variables in it (usize: >= 0), not the function's requires.
fn r1_pixel(fb: &Vec<u8>, h: usize, w: usize, y: usize, x: usize) -> (p: u8)
    requires
        fb.len() == h * w,
        y < h,
        x < w,
    ensures
        p == fb[y * w + x],
{
    // ? assert(y * w < h * w);
    // ? assert(y * w + x < h * w) by (nonlinear_arith) requires y < h;
    assert(y * w + x < h * w) by (nonlinear_arith) requires y < h, x < w;  // ◀ R1
    fb[y * w + x]
}

// R2 · `if c1 && c2 { … } else { … }` changes the CONTEXT: the then branch knows c1 AND c2; the
// else branch knows only !(c1 && c2), that is, at least one of them fails, but not which. So
// code that needs both facts (here the flat index of a framebuffer 8 pixels wide, y * 8 + x)
// goes inside the then branch. Computed before the if, it may overflow: y is any usize there.
fn r2_clip8(fb: &Vec<u8>, h: usize, y: usize, x: usize) -> (p: u8)
    requires
        fb.len() == h * 8,
    ensures
        p == if y < h && x < 8 { fb[y * 8 + x] } else { 0 },
{
    // ? let bad: usize = y * 8 + x;
    if y < h && x < 8 {
        // ? assert(y < h && x < 8);
        fb[y * 8 + x]
    } else {
        // ? assert(x >= 8);
        0
    }
}

// R3 · in nested loops the INNER loop is isolated too: it does not know the outer loop's range
// fact y < h (nor the function's requires). Whatever its body needs is restated in the inner
// invariant: here y < h, so that c, which counts y * 5 + x pixels, stays small enough for c + 1.
fn r3_nested(h: usize) -> (c: usize)
    requires
        h <= 1000,
    ensures
        c == h * 5,
{
    let mut c: usize = 0;
    for y in 0..h
        invariant
            h <= 1000,
            c == y * 5,
    {
        for x in 0..5usize
            invariant
                h <= 1000,
                y < h,  // ◀ R3
                c == y * 5 + x,
        {
            c = c + 1;
        }
    }
    c
}

// R4 · building a Vec row by row in nested loops: pixel (y, x) is pushed at position y * 5 + x.
// The invariants come in two levels. Outer: img.len() == y * 5 and every pixel of the FULL rows
// yy < y is right. Inner: the same full rows, img.len() == y * 5 + x, and the PARTIAL row y up to
// column x. At the end of the inner loop (x = 5) the partial row is a full row, which is what the
// outer invariant needs for y + 1. Each forall marks `#[trigger] img[yy * 5 + xx]`: every term in
// its body does arithmetic on the bound variables, and Verus then refuses to pick a trigger by
// itself ("Could not automatically infer triggers for this quantifier").
fn r4_checkerboard() -> (img: Vec<u8>)
    ensures
        img.len() == 15,
        forall|yy: int, xx: int| 0 <= yy < 3 && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),
{
    let mut img: Vec<u8> = Vec::new();
    for y in 0..3usize
        invariant
            img.len() == y * 5,
            forall|yy: int, xx: int| 0 <= yy < y && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),  // ◀ R4
    {
        for x in 0..5usize
            invariant
                y < 3,
                img.len() == y * 5 + x,
                forall|yy: int, xx: int| 0 <= yy < y && 0 <= xx < 5 ==> #[trigger] img[yy * 5 + xx] == shade(yy + xx),
                forall|xx: int| 0 <= xx < x ==> #[trigger] img[y * 5 + xx] == shade(y + xx),  // ◀ R4
        {
            if (y + x) % 2 == 0 {
                img.push(255);
            } else {
                img.push(0);
            }
            // ? assert(img[y * 5 + x] == shade(y + x));
        }
    }
    img
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: a clipped read from a PADDED framebuffer (row stride pitch, w <= pitch pixels
// per row), with background colour bg outside the picture. The mask goes in the if (R2); inside
// it, nonlinear_arith bounds the flat index (R1). Its requires must imply x < pitch: x < w and
// w <= pitch give that, linearly, at the assert.
fn w1_clipped(fb: &Vec<u8>, h: usize, pitch: usize, w: usize, y: usize, x: usize, bg: u8) -> (p: u8)
    requires
        fb.len() == h * pitch,
        w <= pitch,
    ensures
        p == if y < h && x < w { fb[y * pitch + x] } else { bg },
{
    if y < h && x < w {
        assert(y * pitch + x < h * pitch) by (nonlinear_arith) requires y < h, x < pitch;  // ◀ W1
        fb[y * pitch + x]
    } else {
        bg
    }
}

} // verus!
