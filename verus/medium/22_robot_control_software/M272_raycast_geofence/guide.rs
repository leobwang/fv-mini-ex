/* Guide for M272 (Ray-casting polygon geofence).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M272_raycast_geofence/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M272` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: two entries combined, on an object that is not the exercise's (which of two runs was
slower?). The exercise's loop is left for you to assemble from R3–R6.
Assumed: Verus basics (fn, requires/ensures, if with an early return, for loops with invariants,
i32/i64, Vec and v@, spec fn, forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// below(x, n, d): the integer x lies strictly below the fraction n / d (d != 0), written without
// dividing. Multiplying x < n / d by a negative d reverses it.
spec fn below(x: int, n: int, d: int) -> bool {
    if d > 0 { x * d < n } else { x * d > n }
}

// ons(s, k): how many of the first k entries of s are true. It peels off entry k - 1.
spec fn ons(s: Seq<bool>, k: int) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { ons(s, k - 1) + if s[k - 1] { 1nat } else { 0nat } }
}

// A force sensor on a push button reads x counts, 3 mN each; |x| <= 1000. Above 1500 mN the
// button counts as pressed.
spec fn valid(x: i32) -> bool {
    -1000 <= x <= 1000
}

spec fn pressed(x: i32) -> bool {
    x * 3 > 1500
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved by a separate
// prover that reasons about products of variables. It sees ONLY A and the types of the variables.
// The default solver does not multiply bounds, so exec `f * arm` needs its product bounded first,
// on both sides, from both ends of both factors. Here: torque = force * lever arm, in i32.
fn r1_torque(f: i32, arm: i32) -> (t: i32)
    requires
        -30_000 <= f <= 30_000,
        -30_000 <= arm <= 30_000,
    ensures
        t == f * arm,
{
    // ? assert(f * arm <= 900_000_000);
    // ? assert(f * arm <= 900_000_000) by (nonlinear_arith) requires f <= 30_000, arm <= 30_000;
    assert(-900_000_000 <= f * arm <= 900_000_000) by (nonlinear_arith) requires -30_000 <= f <= 30_000, -30_000 <= arm <= 30_000;  // ◀ R1
    f * arm
}

// R2 · comparing with a fraction n / d without dividing: `x * d < n`, reversed when d < 0. That is
// exact. The reversal changes the CONTEXT in the branch where d is negative. Integer division
// rounds, and the rounded quotient gives another answer: 1 < 3/2, but 3 / 2 is 1.
fn r2_below(x: i32, n: i32, d: i32) -> (r: bool)
    requires
        d != 0,
        -30_000 <= x <= 30_000,
        -30_000 <= n <= 30_000,
        -30_000 <= d <= 30_000,
    ensures
        r == below(x as int, n as int, d as int),
{
    assert(-900_000_000 <= x * d <= 900_000_000) by (nonlinear_arith) requires -30_000 <= x <= 30_000, -30_000 <= d <= 30_000;
    let mut r = x * d < n;
    if d < 0 {
        r = x * d > n;  // ◀ R2
    }
    // ? assert(below(1, 3, 2) && !(1 < 3int / 2));
    // ? return x < n / d;
    r
}

// R3 · `ensures r == P` on a helper fn that returns a bool changes the CONTEXT of the caller: in
// `if helper(x) { … } else { … }` the then branch knows P and the else branch knows !P. The caller
// learns nothing from the helper's body. In exchange each call has the helper's `requires` as a goal.
fn r3_is_pressed(x: i32) -> (r: bool)
    requires
        valid(x),
    ensures r == pressed(x),  // ◀ R3
{
    x * 3 > 1500
}

fn r3_call(x: i32) -> (n: u8)
    requires
        valid(x),
    ensures
        n == if pressed(x) { 1int } else { 0int },
{
    // ? let bad = r3_is_pressed(2000);
    if r3_is_pressed(x) { 1 } else { 0 }
}

// R4 · a toggle keeps a parity. The lamp switches at every `true`, so it is on exactly when the
// number of `true`s so far is odd. As an invariant this changes the GOAL LIST: each pass must carry
// it from i to i + 1. The solver unfolds ons(s, i + 1) once by itself, and % 2 is by a literal.
fn r4_lamp(s: &Vec<bool>) -> (on: bool)
    ensures
        on == (ons(s@, s.len() as int) % 2 == 1),
{
    let mut on = false;
    for i in 0..s.len()
        invariant
            on == (ons(s@, i as int) % 2 == 1),  // ◀ R4
    {
        if s[i] {
            on = !on;  // ◀ R4
        }
        // ? assert(ons(s@, i + 1) == ons(s@, i as int) + if s[i as int] { 1int } else { 0int });
    }
    on
}

// R5 · the next place on a ring, `(i + 1) % n`: after the last place comes place 0. Exec `%` adds
// the goal n != 0. It changes the CONTEXT in two ways: the result is < n, so it is an index, and
// it is the same term as `(i + 1) % n` in a spec. For a VARIABLE n the solver knows little more:
// not even that it is i + 1 when i + 1 < n.
fn r5_neighbour(ring: &Vec<u32>, i: usize) -> (same: bool)
    requires
        i < ring.len(),
    ensures
        same == (ring[i as int] == ring[(i + 1) % ring.len() as int]),
{
    let mut j = i + 1;
    j = j % ring.len();  // ◀ R5
    // ? assert(j < ring.len());
    // ? assert(i + 1 < ring.len() ==> j == i + 1);
    // ? proof { if i + 1 < ring.len() { vstd::arithmetic::div_mod::lemma_small_mod((i + 1) as nat, ring.len() as nat); assert(j == i + 1); } }
    ring[i] == ring[j]
}

// R6 · loop isolation: inside a loop the function's `requires` are NOT known. Restated in the
// invariant, "every entry is valid" is back in the CONTEXT of every pass. A `forall` with trigger
// `v[k]` is used only at an index that appears: reading v[i] gives valid(v[i]), which the call needs.
fn r6_restate(v: &Vec<i32>)
    requires
        forall|k: int| 0 <= k < v.len() ==> valid(#[trigger] v[k]),
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> valid(#[trigger] v[k]),  // ◀ R6
    {
        let b = r3_is_pressed(v[i]);
        // ? assert(b == pressed(v[i as int]));
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: run 1 covered d1 mm in t1 ms, run 2 covered d2 mm in t2 ms (backwards: negative).
// Is run 1 slower, d1 / t1 < d2 / t2? Multiply out: d1 * t2 < d2 * t1 (R2; the times are positive,
// so nothing reverses). Widen to i64 before multiplying, and bound EACH product (R1). Comparing two
// products adds no overflow goal, unlike subtracting them.
fn w1_slower(d1: i32, t1: i32, d2: i32, t2: i32) -> (r: bool)
    requires
        -1_000_000_000 <= d1 <= 1_000_000_000,
        -1_000_000_000 <= d2 <= 1_000_000_000,
        0 < t1 <= 1_000_000_000,
        0 < t2 <= 1_000_000_000,
    ensures
        r == (d1 * t2 < d2 * t1),
{
    // ? let bad = d1 * t2;
    let (a, b, c, d) = (d1 as i64, t2 as i64, d2 as i64, t1 as i64);
    assert(-1_000_000_000_000_000_000 <= a * b <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= a <= 1_000_000_000, 0 < b <= 1_000_000_000;  // ◀ W1
    assert(-1_000_000_000_000_000_000 <= c * d <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= c <= 1_000_000_000, 0 < d <= 1_000_000_000;  // ◀ W1
    a * b < c * d
}

} // verus!
