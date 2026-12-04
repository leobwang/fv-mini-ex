/* Guide for M172 (Segment acceptability and trim).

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
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M172_segment_acceptability_and_trim/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M172` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a 16-bit clock that passes
zero: no window, no acceptability test).
Assumed: Verus basics (fn, requires/ensures, u16/u32, spec fn, `if` expressions, tuples).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A clock with 0x1_0000 (2^16) ticks per lap: it reads x in 0 .. 0x1_0000 and wraps to 0 after
// 0xFFFF. tick(x, k) = what it reads k ticks after it read x.
pub open spec fn tick(x: int, k: int) -> int {
    (x + k) % 0x1_0000
}

// ==== Part R ==================================================================================

// R1 · `x.wrapping_sub(y)` changes the CONTEXT: the result is (x - y) % 0x1_0000 for u16, the
// distance FROM y forward TO x around the clock. Swapping the operands gives the distance the
// other way round; the two add up to one lap, 0x1_0000, except when x == y (both are 0). Neither
// adds an overflow goal. A tuple result `-> (r: (u16, u16))` is returned as `(f, g)`, and the
// ensures name its parts r.0 and r.1.
// (`f` and `g` start at 0 so that the function still compiles with a step commented out.)
fn r1_both_ways(a: u16, b: u16) -> (r: (u16, u16))
    ensures
        r.0 == (b - a) % 0x1_0000,
        r.1 == (a - b) % 0x1_0000,
{
    let mut f: u16 = 0;
    let mut g: u16 = 0;
    // ? let bad: u16 = b - a;
    f = b.wrapping_sub(a);  // ◀ R1
    g = a.wrapping_sub(b);  // ◀ R1
    // ? assert(f + g == 0x1_0000);
    // ? assert(a != b ==> f + g == 0x1_0000);
    (f, g)
}

// R2 · `d.wrapping_add(m)` changes the CONTEXT: the result is (d + m) % 0x1_0000, with no
// overflow goal. Applied to a distance d == (b - a) % 0x1_0000 it gives (b + m - a) % 0x1_0000:
// the verifier folds the two reductions mod 2^16 into one by itself. Here m = n - 1, the offset
// of the last of n ticks, and the exec `n - 1` has its own underflow goal: it needs n > 0.
fn r2_last_offset(a: u16, b: u16, n: u16) -> (e: u16)
    requires
        n > 0,  // ◀ R2
    ensures
        e == (b + n - 1 - a) % 0x1_0000,
{
    let d = b.wrapping_sub(a);
    let mut e: u16 = 0;
    // ? e = d + (n - 1);
    e = d.wrapping_add(n - 1);  // ◀ R2
    e
}

// R3 · a minimum by `if` changes the CONTEXT: after `let mut m = x; if y < m { m = y; }` the
// verifier knows m <= x, m <= y, and that m is one of them, branch by branch. There is no exec
// `min` to call for this: write the `if`.
fn r3_min(x: u16, y: u16) -> (m: u16)
    ensures
        m <= x,
        m <= y,
        m == x || m == y,
{
    let mut m = x;
    if y < m { m = y; }  // ◀ R3
    m
}

// R4 · a bound in `requires` changes the CONTEXT of a mod-2^16 fact: a run of n ticks that starts
// at x reads x + k at tick k, with no reduction, only while x + k stays below one lap. The bound
// x + n <= 0x1_0000 says so for every k < n at once. The postcondition is a `forall` with a
// #[trigger] on the spec fn call: the verifier proves it for an arbitrary k (no proof code is
// needed), and a caller gets the instance at each k where tick(x, k) appears.
fn r4_no_lap(x: u16, n: u16)
    requires
        x + n <= 0x1_0000,  // ◀ R4
    ensures
        forall|k: int| 0 <= k < n ==> #[trigger] tick(x as int, k) == x + k,
{
    // ? assert(tick(x as int, n as int) == x + n);
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: the clock reads x; over the next n ticks, from which tick on has it passed zero
// (reads less than x)? It reaches 0 after t = 0x1_0000 - x ticks, which is the wrapping distance
// from x forward to 0 (R1). The answer is t, capped at n when zero comes later (R3). The guard
// x > 0 matters: for x == 0 the wrapping distance is 0, not a full lap, and the clock never reads
// less than 0.
fn w1_passes_zero(x: u16, n: u16) -> (r: u16)
    ensures
        r <= n,
        forall|k: int| 0 <= k < n ==> (r <= k <==> #[trigger] tick(x as int, k) < x),
{
    let t = 0u16.wrapping_sub(x);
    let mut r = n;
    if x > 0 && t < n { r = t; }  // ◀ W1
    // ? if t < n { r = t; }
    r
}

} // verus!
