/* Guide for M270 (Bresenham raytrace picks the nearest cells).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M270_bresenham_first_octant/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M270` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on an object that is not the exercise's (fence posts at equal distances).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/i64, Vec and v@,
spec fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · a signed difference of two u32 values. Exec arithmetic adds an overflow goal to the GOAL
// LIST. Widening each operand to i64 BEFORE doubling or subtracting makes that goal provable:
// both values are below 2^32, and i64 also holds the negative results. This entry has no step to
// comment out: uncomment its two probes, which are the versions that fail.
fn r1_gap(a: u32, b: u32) -> (g: i64)
    ensures
        g == 2 * a - b,
{
    // ? let bad: u32 = a - b;
    // ? let bad: i64 = (2 * a) as i64;
    2 * (a as i64) - b as i64
}

// R2 · a Vec built by push whose neighbours are related. The invariants change the GOAL LIST: the
// relation for the entries pushed so far, and a link "the last entry is the current value". The
// link turns "the new value is not below the current one" into "not below its left neighbour".
// h[0] = 0, and the height climbs by one at every true flag.
fn r2_climb(up: &Vec<bool>) -> (h: Vec<usize>)
    ensures
        h.len() == up.len() + 1,
        forall|k: int| 1 <= k < h.len() ==> h[k - 1] <= #[trigger] h[k],
{
    let mut h: Vec<usize> = Vec::new();
    h.push(0);
    let mut x: usize = 0;
    for i in 0..up.len()
        invariant
            h.len() == i + 1,
            h[i as int] == x,  // ◀ R2
            x <= i,  // ◀ R2
            forall|k: int| 1 <= k <= i ==> h[k - 1] <= #[trigger] h[k],  // ◀ R2
    {
        if up[i] {
            x = x + 1;
        }
        h.push(x);
        // ? assert(h[i + 1] == x);
    }
    h
}

// R3 · an error term. `level` is what has not been accounted for yet: total inflow minus the
// buckets carried away. An equality in the invariant says what it means, a window says that the
// correction always comes in time. They change the GOAL LIST: every pass must keep both. In return
// they pin the count b after the loop. 5 litres flow in per tick; a full bucket holds 8.
fn r3_buckets(n: u32) -> (b: u32)
    requires
        n <= 1000,
    ensures
        8 * b <= 5 * n < 8 * b + 8,
{
    let mut b: u32 = 0;
    let mut level: u32 = 0;
    for i in 0..n
        invariant
            n <= 1000,
            level == 5 * i - 8 * b,  // ◀ R3
            level < 8,  // ◀ R3
    {
        level = level + 5;
        // ? assert(level == 5 * i - 8 * b);
        if level >= 8 {
            b = b + 1;
            level = level - 8;  // ◀ R3
        }
        // ? assert(level == 5 * (i + 1) - 8 * b);
    }
    b
}

// R4 · a product of two variables. The verifier treats w * i and w * (i + 1) as two unrelated
// numbers: it does not multiply out. `assert(...) by (nonlinear_arith)` proves the identity in a
// separate query and adds it to the CONTEXT; the rest is linear again. Even "0 == w * i at i = 0"
// can fail before the loop; mentioning w * 0 in an assert settles it.
fn r4_tiles(w: u32, n: u32) -> (t: u32)
    requires
        w <= 1000,
        n <= 1000,
    ensures
        t == w * n,
{
    let mut t: u32 = 0;
    assert(w * 0 == 0);  // ◀ R4
    for i in 0..n
        invariant
            w <= 1000,
            n <= 1000,
            t == w * i,
            t <= 1000 * i,
    {
        // ? assert(w * (i + 1) == w * i + w);
        assert(w * (i + 1) == w * i + w) by (nonlinear_arith);  // ◀ R4
        // ? assert(3 * w * i == 3 * (w * i));
        t = t + w;
    }
    t
}

// R5 · loop isolation: inside a loop the function's `requires` are NOT known. A precondition that a
// pass of the loop needs is restated in the invariant, which puts it back in the CONTEXT.
// A fuel gauge: every step burns `burn` and refuels `refuel`, which is at least as much.
fn r5_gauge(n: u32, burn: u32, refuel: u32)
    requires
        burn <= refuel <= 100,
{
    let mut fuel: i64 = 0;
    for i in 0..n
        invariant
            burn <= refuel <= 100,  // ◀ R5
            0 <= fuel <= 100 * i,
    {
        fuel = fuel + refuel as i64 - burn as i64;
    }
}

// R6 · cancelling a factor. `assert(F) by (nonlinear_arith) requires A;` changes the GOAL LIST: A is
// a goal here, and F is proved from A alone. Two whole numbers a and b whose multiples c * a and
// c * b are less than c apart must be equal.
proof fn r6_cancel(c: int, a: int, b: int)
    requires
        -c < c * a - c * b < c,
    ensures
        a == b,
{
    // ? assert(a == b);
    // ? assert(a == b) by (nonlinear_arith);
    assert(a == b) by (nonlinear_arith) requires -c < c * a - c * b < c;  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R4 + R5: the positions of n + 1 fence posts, s apart, computed by adding only.
//   invariant: the requires restated (R5), the closed form of p (R4) and of every post placed so
//   far, and the neighbour relation (R2; no link is needed here, because p and the last post have
//   the same closed form); body: multiply out one product (R4), add, push.
fn w1_posts(s: u32, n: u32) -> (w: Vec<u64>)
    requires
        s <= 1000,
    ensures
        w.len() == n + 1,
        forall|k: int| 0 <= k <= n ==> #[trigger] w[k] == s * k,
        forall|k: int| 1 <= k <= n ==> #[trigger] w[k] - w[k - 1] == s,
{
    let mut w: Vec<u64> = Vec::new();
    w.push(0);
    let mut p: u64 = 0;
    assert(s * 0 == 0);
    for i in 0..n
        invariant
            s <= 1000,  // ◀ W1
            w.len() == i + 1,  // ◀ W1
            p == s * i,  // ◀ W1
            p <= 1000 * i,  // ◀ W1
            forall|k: int| 0 <= k <= i ==> #[trigger] w[k] == s * k,  // ◀ W1
            forall|k: int| 1 <= k <= i ==> #[trigger] w[k] - w[k - 1] == s,  // ◀ W1
    {
        assert(s * (i + 1) == s * i + s) by (nonlinear_arith);  // ◀ W1
        p = p + s as u64;
        w.push(p);
    }
    w
}

} // verus!
