/* Guide for E146 (Turning in 90-degree steps).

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
  - From a terminal: `tools/check-file verus/easy/E146_grid_heading_turn/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E146` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a mirror image, not a turn).
Assumed: Verus basics (fn, ensures, spec fn, enums, int, pairs v.0 and v.1).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Gear: which way a drive motor pushes; push(g) is its sign.
pub enum Gear {
    Reverse,
    Neutral,
    Forward,
}

pub open spec fn push(g: Gear) -> int {
    match g {
        Gear::Reverse => -1,
        Gear::Neutral => 0,
        Gear::Forward => 1,
    }
}

// Axis: one of the two axes of the plane; unit(a) is its unit vector as a pair (x, y).
pub enum Axis {
    X,
    Y,
}

pub open spec fn unit(a: Axis) -> (nat, nat) {
    match a {
        Axis::X => (1, 0),
        Axis::Y => (0, 1),
    }
}

// swap(u) exchanges the two components of u.
pub open spec fn swap(u: (nat, nat)) -> (nat, nat) {
    (u.1, u.0)
}

// Phase: the three coils of a three-phase motor, switched on in the order A, B, C, A, …
pub enum Phase {
    A,
    B,
    C,
}

pub open spec fn next(p: Phase) -> Phase {
    match p {
        Phase::A => Phase::B,
        Phase::B => Phase::C,
        Phase::C => Phase::A,
    }
}

// Corner: a corner of a robot's square footprint; at(c) is its position from the centre, as
// (x, y) with x forward and y to the left.
pub enum Corner {
    FrontLeft,
    FrontRight,
    BackLeft,
    BackRight,
}

pub open spec fn at(c: Corner) -> (int, int) {
    match c {
        Corner::FrontLeft => (1, 1),
        Corner::FrontRight => (1, -1),
        Corner::BackLeft => (-1, 1),
        Corner::BackRight => (-1, -1),
    }
}

// mirror(u, a) is u reflected in axis a: the coordinate along a stays, the other changes sign.
pub open spec fn mirror(u: (int, int), a: Axis) -> (int, int) {
    match a {
        Axis::X => (u.0, -u.1),
        Axis::Y => (-u.0, u.1),
    }
}

// ==== Part R ==================================================================================

// R1 · an exec `match x { V1 => e1, …, _ => e }` that returns an enum value changes the CONTEXT:
// each arm knows which variant x is, and `_` knows that no earlier arm matched. The match is an
// expression: its value is the value of the chosen arm, so the ensures is checked for every arm.
fn r1_opposite(g: Gear) -> (r: Gear)
    ensures
        push(r) == -push(g),
{
    match g {
        Gear::Reverse => Gear::Forward,  // ◀ R1
        Gear::Forward => Gear::Reverse,  // ◀ R1
        _ => {
            // ? assert(g == Gear::Neutral);
            g
        },
    }
}

// R2 · a call of a non-recursive spec fn (`unit(a)`, `swap(u)`) changes the CONTEXT: its body is
// known wherever the call appears, so no step unfolds it. An `==` between two pairs is a GOAL with
// two parts, `.0` and `.1`, and the ✔/✘ tree lists them separately.
fn r2_other_axis(a: Axis) -> (r: Axis)
    ensures
        unit(r) == swap(unit(a)),
{
    // ? assert(swap(unit(Axis::X)) == (0nat, 1nat));
    // ? assert(swap(unit(a)).0 == unit(a).1);
    // ? assert(unit(a).0 == 1);
    match a {
        Axis::X => Axis::Y,  // ◀ R2
        _ => Axis::X,
    }
}

// R3 · `ensures f(r) == x`, with the spec fn applied to the RESULT, changes the GOAL: the body must
// return an r that f sends to x. Read each arm backwards: for x = A, which phase has A as its next?
fn r3_previous(p: Phase) -> (r: Phase)
    ensures
        next(r) == p,
{
    // ? return match p { Phase::A => Phase::B, Phase::B => Phase::C, Phase::C => Phase::A };
    match p {
        Phase::A => Phase::C,  // ◀ R3
        Phase::B => Phase::A,  // ◀ R3
        _ => Phase::B,
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the corner on the other side of the robot, one arm per corner. The first
// ensures computes r from c (R2); the second asks which r is mirrored onto c (R3). Mirroring twice
// changes nothing, so here the same r answers both. (Turning twice does change the direction.)
fn w1_other_side(c: Corner) -> (r: Corner)
    ensures
        at(r) == mirror(at(c), Axis::X),
        mirror(at(r), Axis::X) == at(c),
{
    // ? assert(mirror(mirror(at(c), Axis::X), Axis::X) == at(c));
    match c {
        Corner::FrontLeft => Corner::FrontRight,  // ◀ W1
        Corner::FrontRight => Corner::FrontLeft,  // ◀ W1
        Corner::BackLeft => Corner::BackRight,  // ◀ W1
        _ => Corner::BackLeft,
    }
}

} // verus!
