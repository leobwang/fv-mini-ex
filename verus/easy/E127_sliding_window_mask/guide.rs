/* Guide for E127 (Sliding-window causal mask).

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
  - From a terminal: `tools/check-file verus/easy/E127_sliding_window_mask/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no attention, no window).
Assumed: Verus basics (fn, requires/ensures, usize, spec fn, `x as int`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A cache entry written at tick t is stale at tick now when its time stamp is in the future
// (t > now: the clocks disagree) or when it is at least ttl ticks old. Spec arithmetic is on
// int, so now - t here never underflows, whatever the order of the two tests.
spec fn stale(now: int, t: int, ttl: int) -> bool {
    t > now || now - t >= ttl
}

// ==== Part R ==================================================================================

// R1 · exec `x - y` on an unsigned type (usize, u64, …) adds an UNDERFLOW obligation to the GOAL
// LIST: x - y >= 0, that is, y <= x must be known where the subtraction runs. Here the `requires`
// supplies it. For usize the goal is checked at both widths, 32 and 64 bits.
fn r1_age(now: usize, t: usize) -> (a: usize)
    requires
        t <= now,  // ◀ R1
    ensures
        a == now - t,
{
    // ? let bad: usize = t - now;
    now - t
}

// R2 · `A && B` in exec code changes the CONTEXT of B: B runs only when A is true, so the
// verifier checks B's goals knowing A. A test on the left therefore guards a subtraction on the
// right, with no `requires` and no `if`. The order matters: the same two tests the other way
// round check the subtraction before the test. (`A || B` is the mirror: B runs knowing !A.)
fn r2_close(a: usize, b: usize) -> (r: bool)
    ensures
        r == (b <= a && a - b < 8),
{
    // ? let bad = a - b < 8 && b <= a;
    b <= a &&  // ◀ R2
    a - b < 8
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with `||`: is a cache entry stale? The left test t > now is false on the right,
// so there t <= now is known and now - t cannot underflow. Moving t to the other side as an
// addition (now >= t + ttl) avoids the subtraction but overflows when t + ttl passes usize::MAX.
fn w1_stale(now: usize, t: usize, ttl: usize) -> (r: bool)
    ensures
        r == stale(now as int, t as int, ttl as int),
{
    // ? let bad = t > now || now >= t + ttl;
    t > now ||  // ◀ W1
    now - t >= ttl
}

} // verus!
