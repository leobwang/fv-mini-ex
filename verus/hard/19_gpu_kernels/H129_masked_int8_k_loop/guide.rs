/* Guide for H129 (Masked int8 K-loop for a 4x4 output tile).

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
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H129_masked_int8_k_loop/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H129` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (u8 pixel rows times i8 weight
rows, int4 values, a small block of counters; no matrices A and B, no 4x4 tile, no K-loop).
Assumed: Verus basics (fn, proof fn, requires/ensures, for and while loops with invariants and
decreases, Vec and v@, &mut parameters with old and final, spec fn with decreases), M037 (loop
isolation: restate the `requires` a loop needs), M230 (nested loops: the inner loop restates
the outer guard), M232 (a masked read, mask tested first with &&), M233 (a product bounded with
nonlinear_arith before the multiply; a two-sided bound on a signed total).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A row of u8 pixels p and a row of i8 weights w, both of length len, read MASKED: a position
// t >= len reads the fill value 0.
pub open spec fn px(p: Seq<u8>, len: int, t: int) -> int {
    if t < len { p[t] as int } else { 0 }
}

pub open spec fn wt(w: Seq<i8>, len: int, t: int) -> int {
    if t < len { w[t] as int } else { 0 }
}

// tally(w, len, j) = wt(w, len, 0) + ... + wt(w, len, j - 1): the first j weights (0 for j <= 0).
// It recurses on the integer j, not on a sequence.
pub open spec fn tally(w: Seq<i8>, len: int, j: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { tally(w, len, j - 1) + wt(w, len, j - 1) }
}

// conv(p, w, len, j) = px(p, len, 0) * wt(w, len, 0) + ... + px(p, len, j - 1) * wt(w, len, j - 1):
// a u8-activation times i8-weight dot over the first j positions.
pub open spec fn conv(p: Seq<u8>, w: Seq<i8>, len: int, j: int) -> int
    decreases j,
{
    if j <= 0 { 0 } else { conv(p, w, len, j - 1) + px(p, len, j - 1) * wt(w, len, j - 1) }
}

// An image of h rows and wd columns of u8 pixels, row-major: pixel (y, x) is img[y * wd + x].
// Outside the image it reads 0.
pub open spec fn pix(img: Seq<u8>, h: int, wd: int, y: int, x: int) -> int {
    if y < h && x < wd { img[y * wd + x] as int } else { 0 }
}

// ==== Part R ==================================================================================

// R1 · `assert(lo <= x * y <= hi) by (nonlinear_arith) requires A, B;` changes the CONTEXT, with
// a product range that is NOT symmetric when the factors are signed. For int4 values (-8 to 7, kept
// in an i8) the largest product is (-8) * (-8) = 64 and the smallest is -8 * 7 = -56. The assert
// sees only its own `requires` and the variables' types: without the requires, nonlinear_arith
// knows only the i8 range of x and y.
fn r1_int4_mul(x: i8, y: i8) -> (z: i8)
    requires
        -8 <= x <= 7,
        -8 <= y <= 7,
    ensures
        -56 <= z <= 64,
{
    // ? assert(-56 <= x * y <= 64) by (nonlinear_arith);
    // ? assert(-64 <= x * y <= 56) by (nonlinear_arith) requires -8 <= x <= 7, -8 <= y <= 7;
    assert(-56 <= x * y <= 64) by (nonlinear_arith) requires -8 <= x <= 7, -8 <= y <= 7;  // ◀ R1
    x * y
}

// R2 · a proof fn by induction on an INTEGER j changes the GOAL LIST: `decreases j` and the call
// at j - 1 (under j > 0) give the fact one position earlier. A spec fn that recurses on j unfolds
// one level where it is mentioned: tally(w, len, j) becomes tally(w, len, j - 1) + the j-th term,
// and the inner tally stays folded. The verifier knows each i8 value lies in [-128, 127].
proof fn r2_tally_bound(w: Seq<i8>, len: int, j: int)
    requires
        0 <= j,
    ensures
        -128 * j <= tally(w, len, j) <= 127 * j,
    decreases j,
{
    // ? assert(tally(w, len, 2) == wt(w, len, 0) + wt(w, len, 1));
    if j > 0 {
        r2_tally_bound(w, len, j - 1);  // ◀ R2
    }
}

// R3 · past the mask, a masked sum stops growing: for j >= len, tally(w, len, j) ==
// tally(w, len, len). The induction runs from j DOWN TO len (not to 0): the call at j - 1 under
// j > len. One step past len is automatic (the term at len reads 0), so the probe verifies; any
// number of steps needs the induction.
proof fn r3_tally_pad(w: Seq<i8>, len: int, j: int)
    requires
        0 <= len <= j,
    ensures
        tally(w, len, j) == tally(w, len, len),
    decreases j,
{
    // ? assert(tally(w, len, len + 1) == tally(w, len, len));
    if j > len {
        r3_tally_pad(w, len, j - 1);  // ◀ R3
    }
}

// R4 · a masked 2D read: test the mask first with &&, then, inside the masked-on branch, bound the
// row-major index with nonlinear_arith before reading. y < h does not give y * wd < h * wd by
// itself (the verifier does not multiply bounds), so without the assert the overflow check of
// y * wd + x fails (Verus checks it for both usize widths). Its `requires` needs both
// coordinates: with only y < h the index could still pass the end of the image.
fn r4_pixel(img: &Vec<u8>, h: usize, wd: usize, y: usize, x: usize) -> (v: u8)
    requires
        img.len() == h * wd,
    ensures
        v == pix(img@, h as int, wd as int, y as int, x as int),
{
    if y < h && x < wd {
        // ? assert(y * wd + x < h * wd) by (nonlinear_arith) requires y < h;
        assert(y * wd + x < h * wd) by (nonlinear_arith) requires y < h, x < wd;  // ◀ R4
        img[y * wd + x]
    } else {
        0
    }
}

// R5 · updating a Vec in place with `v.set(i, e)` keeps a SPLIT invariant over the whole Vec:
// `forall|t: int| 0 <= t < n ==> v[t] == if t < i { new } else { old }`. The first branch carries
// the result to the end; the second says what the next entry still holds, so the body can read
// it (here: 10, so x + 5 cannot overflow and gives 15).
fn r5_bump(v: &mut Vec<u32>)
    requires
        old(v).len() == 8,
        forall|t: int| 0 <= t < 8 ==> old(v)[t] == 10,
    ensures
        final(v).len() == 8,
        forall|t: int| 0 <= t < 8 ==> final(v)[t] == 15,
{
    for i in 0..8usize
        invariant
            v.len() == 8,
            forall|t: int| 0 <= t < 8 ==> v[t] == if t < i { 15u32 } else { 10u32 },  // ◀ R5
    {
        // ? assert(v[i as int] == 10);
        let x = v[i];
        v.set(i, x + 5);
    }
}

// R6 · a loop whose counter steps PAST its bound needs a CLAMPED invariant. Each trip moves p by
// 8 while p < n, so the last trip can leave p > n. A helper reports how far it got as
// `if p + 8 < n { p + 8 } else { n }` (it stops at n). The invariant
// `d == if p < n { p } else { n }` is d == p on every trip (what the helper asks for), and d == n
// after the last one (what the ensures asks for). The probe adds `d == p` as an invariant: it is
// broken by the last, overshooting trip.
fn r6_step8(d: u32, p: u32, n: u32) -> (e: u32)
    requires
        d == p,
        p < n,
        n <= 1000,
    ensures
        e == if p + 8 < n { p + 8 } else { n as int },
{
    if p + 8 < n { d + 8 } else { n }
}

fn r6_chunks(n: u32) -> (d: u32)
    requires
        n <= 1000,
    ensures
        d == n,
{
    let mut d: u32 = 0;
    let mut p: u32 = 0;
    while p < n
        invariant
            n <= 1000,
            // ? d == p,
            d == if p < n { p } else { n },  // ◀ R6
        decreases n + 8 - p,
    {
        d = r6_step8(d, p, n);
        p = p + 8;
    }
    d
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: a bound on conv for every j >= 0. Induction on j (R2); in the step, the hypothesis
// at j - 1 bounds the first j - 1 terms and nonlinear_arith bounds the j-th product (R1): a u8
// times an i8 lies in [255 * -128, 255 * 127] = [-32640, 32385]. Name the two factors with `let`
// so the assert's `requires` can talk about them.
proof fn w1_conv_bound(p: Seq<u8>, w: Seq<i8>, len: int, j: int)
    requires
        0 <= j,
    ensures
        -32640 * j <= conv(p, w, len, j) <= 32385 * j,
    decreases j,
{
    if j > 0 {
        w1_conv_bound(p, w, len, j - 1);  // ◀ W1
        let x = px(p, len, j - 1);
        let y = wt(w, len, j - 1);
        assert(-32640 <= x * y <= 32385) by (nonlinear_arith) requires 0 <= x <= 255, -128 <= y <= 127;  // ◀ W1
    }
}

// W2 · R1 + W1: one position of conv in exec code, with masked reads and an i32 running value s.
// Bound the product before multiplying (R1). The add s + q needs a bound on the sum it produces,
// conv at j + 1: W1 at j + 1, called where j < len, so j + 1 <= len <= 65000 and
// 32640 * 65000 fits an i32. At a masked-off position q is 0 and s is already an i32, so
// s + 0 fits with no call.
fn w2_conv_step(s: i32, p: &Vec<u8>, w: &Vec<i8>, len: usize, j: usize) -> (r: i32)
    requires
        p.len() == len,
        w.len() == len,
        len <= 65000,
        s == conv(p@, w@, len as int, j as int),
    ensures
        r == conv(p@, w@, len as int, j + 1),
{
    let x: i32 = if j < len { p[j] as i32 } else { 0 };
    let y: i32 = if j < len { w[j] as i32 } else { 0 };
    assert(-32640 <= x * y <= 32385) by (nonlinear_arith) requires 0 <= x <= 255, -128 <= y <= 127;  // ◀ W2
    let q = x * y;
    proof {
        if j < len {
            w1_conv_bound(p@, w@, len as int, j + 1);  // ◀ W2
        }
    }
    s + q
}

// W3 · R5 in two dimensions, with a local running value: a block of 2 rows x 3 columns of
// counters, entry (y, x) at v[y * 3 + x], each moved from 10 to 14 by four +1 steps. The rows
// loop splits at row y; the columns loop splits at (y, x) in row-major order:
// `yy < y || (yy == y && xx < x)`. The four steps run on a local copy s, stored back with set.
// The steps loop does not modify v, so what was known about v before it is known after it (the
// probe). The columns loop restates the rows guard y < 2, which keeps y * 3 + x in range. Both
// split invariants mark the v[…] term #[trigger] (two bound variables, one term).
fn w3_block(v: &mut Vec<u32>)
    requires
        old(v).len() == 6,
        forall|t: int| 0 <= t < 6 ==> old(v)[t] == 10,
    ensures
        final(v).len() == 6,
        forall|y: int, x: int| 0 <= y < 2 && 0 <= x < 3 ==> #[trigger] final(v)[y * 3 + x] == 14,
{
    for y in 0..2usize
        invariant
            v.len() == 6,
            forall|yy: int, xx: int| 0 <= yy < 2 && 0 <= xx < 3 ==> #[trigger] v[yy * 3 + xx] == if yy < y { 14u32 } else { 10u32 },  // ◀ W3
    {
        for x in 0..3usize
            invariant
                y < 2,  // ◀ W3
                v.len() == 6,
                forall|yy: int, xx: int| 0 <= yy < 2 && 0 <= xx < 3 ==> #[trigger] v[yy * 3 + xx] == if yy < y || (yy == y && xx < x) { 14u32 } else { 10u32 },  // ◀ W3
        {
            let mut s = v[y * 3 + x];
            for q in 0..4usize
                invariant
                    s == 10 + q,  // ◀ W3
            {
                s = s + 1;
            }
            // ? assert(v[y * 3 + x] == 10);
            v.set(y * 3 + x, s);
        }
    }
}

// W4 · R3 + the clamp, inside a helper: one chunk of 8 masked weights added to a running total t,
// starting at tally(.., p) with p < len, and reporting the CLAMPED end. Eight steps reach
// tally(.., p + 8); when p + 8 overshoots len, R3 at p + 8 brings that to tally(.., len). The
// total stays small by a linear two-sided bound (M233), so no lemma is needed for the add.
fn w4_chunk(s: i32, w: &Vec<i8>, len: usize, p: usize) -> (r: i32)
    requires
        w.len() == len,
        len <= 1000,
        p < len,
        s == tally(w@, len as int, p as int),
        -128 * p <= s <= 127 * p,
    ensures
        r == tally(w@, len as int, if p + 8 < len { p + 8 } else { len as int }),
{
    let mut t = s;
    for q in 0..8usize
        invariant
            w.len() == len,
            len <= 1000,
            p < len,
            t == tally(w@, len as int, p + q),
            -128 * (p + q) <= t <= 127 * (p + q),
    {
        let x: i32 = if p + q < len { w[p + q] as i32 } else { 0 };
        t = t + x;
    }
    proof {
        if p + 8 > len {
            r3_tally_pad(w@, len as int, p + 8);  // ◀ W4
        }
    }
    t
}

} // verus!
