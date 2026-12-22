/* Guide for M271 (Grid robot executes motion primitives without entering an obstacle).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M271_grid_robot_motion_executor/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M271` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no map, no robot).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, usize, Vec and v@, struct, enum
and match, spec fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ripe(v, i): shelf i exists and holds a cheese aged at least 30 weeks. i may be any int.
spec fn ripe(v: Seq<u8>, i: int) -> bool {
    0 <= i < v.len() && v[i] >= 30
}

// A lamp with ten brightness levels, 0 to 9, and a warm or cold color.
#[derive(Clone, Copy)]
struct Lamp {
    level: u8,
    warm: bool,
}

#[derive(Clone, Copy)]
enum Press {
    Brighter,
    Color,
}

// Button b takes the lamp from state l to state m. At level 9, Brighter does nothing.
spec fn pressed(l: Lamp, b: Press, m: Lamp) -> bool {
    match b {
        Press::Brighter => m.warm == l.warm && m.level == if l.level < 9 { l.level + 1 } else { l.level as int },
        Press::Color => m.warm != l.warm && m.level == l.level,
    }
}

// peak(a, r, b): b is the higher one of the old high-water mark a and the new reading r.
spec fn peak(a: u16, r: u16, b: u16) -> bool {
    b == if r > a { r } else { a }
}

// An elevator stands on a floor, with its light on or off.
#[derive(Clone, Copy)]
struct Lift {
    floor: usize,
    light: bool,
}

// One floor down, from a to b: the lift stays where it is when there is no floor below, or when
// that floor is locked.
spec fn lowered(locked: Seq<bool>, a: Lift, b: Lift) -> bool {
    let below = a.floor - 1;
    &&& b.light == a.light
    &&& b.floor == if 0 <= below && !locked[below] { below } else { a.floor as int }
}

// ==== Part R ==================================================================================

// R1 · `assert(r * n + s < m * n) by (nonlinear_arith) requires s < n, r < m;` changes the CONTEXT:
// seat s of row r, in a cinema with m rows of n seats, has a number below m * n. The verifier does
// not multiply bounds by itself. With the fact, `sold[…]` is in bounds, and neither the `*` nor the
// `+` can overflow: the result is below sold.len(), which is a usize. The proof of the assert sees
// only its own `requires` and the types of its variables, not the function's `requires`: the second
// probe leaves out sold.len() == m * n, the third one lists it.
fn r1_seat(sold: &Vec<bool>, m: usize, n: usize, r: usize, s: usize) -> (b: bool)
    requires
        sold.len() == m * n,
        r < m,
        s < n,
    ensures
        b == sold[r * n + s],
{
    // ? assert(r * n < m * n);
    // ? assert(r * n + s < sold.len()) by (nonlinear_arith) requires s < n, r < m;
    // ? assert(r * n + s < sold.len()) by (nonlinear_arith) requires s < n, r < m, sold.len() == m * n;
    assert(r * n + s < m * n) by (nonlinear_arith) requires s < n, r < m;  // ◀ R1
    sold[r * n + s]
}

// R2 · exec `f - 1` on an unsigned type adds `0 <= f - 1` to the GOAL LIST. An early return for
// f == 0 puts f > 0 in the CONTEXT of the lines after it. In spec code `f - 1` is an int: at
// f == 0 it is simply -1.
fn r2_down(f: usize) -> (g: usize)
    ensures
        g == if 0 <= f - 1 { f - 1 } else { f as int },
{
    // ? assert(f == 0 ==> f - 1 == -1);
    // ? let g = f - 1; if g >= 0 { return g; }
    if f == 0 { return f; }  // ◀ R2
    f - 1
}

// R3 · `ensures b == P(…)` with a spec predicate P makes an exec test usable in proofs: the caller's
// CONTEXT gets "b is true exactly when P holds", and nothing else from the body. In the test, the
// range check comes first: `A && B` checks B's goals knowing A.
fn r3_test(v: &Vec<u8>, i: usize) -> (b: bool)
    ensures
        b == ripe(v@, i as int),  // ◀ R3
{
    i < v.len() &&  // ◀ R3
    v[i] >= 30
}

fn r3_call(v: &Vec<u8>, i: usize) -> (n: u8)
    ensures
        n == if ripe(v@, i as int) { 1int } else { 0 },
{
    let b = r3_test(v, i);
    // ? assert(!b ==> i >= v.len());
    if b { 1 } else { 0 }
}

// R4 · a relation P(before, command, after) in `ensures` puts one GOAL per match arm. Each exec arm
// must give the state that its spec arm describes, also in the special case. Verus unfolds the
// relation by itself. `Lamp { warm: e, ..l }` is l with one field replaced.
fn r4_press(l: Lamp, b: Press) -> (m: Lamp)
    requires
        l.level <= 9,
    ensures
        pressed(l, b, m),
{
    match b {
        Press::Brighter => {
            if l.level == 9 { return l; }  // ◀ R4
            Lamp { level: l.level + 1, ..l }
        },
        Press::Color => {
            // ? assert((Lamp { warm: !l.warm, ..l }).level == l.level);
            Lamp { warm: !l.warm, ..l }
        },
    }
}

// R5 · a loop that logs states: w[0] is the start, and w[k + 1] comes from w[k] and input k. After i
// passes w has i + 1 entries, so the last one is w[i]. The invariants say how long w is, how it
// starts, and that all neighbours logged so far are related: they are GOALS of every pass and the
// CONTEXT of the next one. The function's `requires` are not known in the body: restate the ones it
// uses.
fn r5_log(start: u16, rs: &Vec<u16>) -> (w: Vec<u16>)
    requires
        start >= 10,
    ensures
        w.len() == rs.len() + 1,
        w[0] == start,
        forall|k: int| 0 <= k < rs.len() ==> peak(w[k], #[trigger] rs[k], w[k + 1]),
{
    let mut w: Vec<u16> = Vec::new();
    w.push(start);
    for i in 0..rs.len()
        invariant
            w.len() == i + 1,  // ◀ R5
            w[0] == start,  // ◀ R5
            forall|k: int| 0 <= k < i ==> peak(w[k], #[trigger] rs[k], w[k + 1]),  // ◀ R5
    {
        // ? assert(start >= 10);
        let last = w[i];
        let r = rs[i];
        w.push(if r > last { r } else { last });
    }
    w
}

// R6 · a `forall` about the entries of w is in the CONTEXT as a rule. It gives the fact for one entry
// when its trigger, here `w[k]`, appears at that index: reading w[i] is enough.
fn r6_use(w: &Vec<u8>, i: usize) -> (r: u8)
    requires
        i < w.len(),
        forall|k: int| 0 <= k < w.len() ==> #[trigger] w[k] < 100,  // ◀ R6
    ensures
        r == w[i as int] + 1,
{
    // ? assert(w[i as int] < 100);
    w[i] + 1
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: one floor down. First the case without a floor below, where nothing may be
// subtracted (R2). Then test the floor below (R3): move there, or return the state as it was (R4).
fn w1_lower(locked: &Vec<bool>, a: Lift) -> (b: Lift)
    requires
        a.floor < locked.len(),
    ensures
        lowered(locked@, a, b),
{
    if a.floor == 0 { return a; }  // ◀ W1
    let below = a.floor - 1;
    if locked[below] { return a; }  // ◀ W1
    // ? assert(lowered(locked@, a, a));
    Lift { floor: below, ..a }
}

} // verus!
