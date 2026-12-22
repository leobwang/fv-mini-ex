// E145 | Turning in 90-degree steps | 1-2 min | exec match returning an enum, tuple-valued spec fns
// GOAL
//   A grid robot faces one of four headings: E, N, W, S (east, north, west, south). dir(h) is the
//   unit step of heading h as a pair (x, y), with x pointing east and y pointing north (the axes of
//   ROS REP 103, the coordinate convention of the Robot Operating System). rot_ccw(v) is the
//   vector v turned 90 degrees counterclockwise: (x, y) becomes (-y, x), so no sine or cosine is
//   needed. Return the heading after a left turn (counterclockwise) in turn_left, and after a
//   right turn (clockwise) in turn_right.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · turn_left
  1. match on h with one arm per heading; each arm is the heading to return.                   R1
  2. For each arm, compute rot_ccw(dir(h)) on paper and pick the heading whose dir is that pair.
     Verus unfolds dir and rot_ccw by itself: no proof step is needed.                         R2
  Checkpoints. Without the arm for S: rustc error E0004, "non-exhaustive patterns: `Heading::S`
  not covered". With `_ => h` in its place: "postcondition not satisfied" on the ensures, whose
  tree splits the pair into `dir(r).0` (marked ✘) and `dir(r).1`.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Heading {
    E,
    N,
    W,
    S,
}

// The unit step of a heading: (x, y), x east, y north.
pub open spec fn dir(h: Heading) -> (int, int) {
    match h {
        Heading::E => (1, 0),
        Heading::N => (0, 1),
        Heading::W => (-1, 0),
        Heading::S => (0, -1),
    }
}

// v turned 90 degrees counterclockwise.
pub open spec fn rot_ccw(v: (int, int)) -> (int, int) {
    (-v.1, v.0)
}

fn turn_left(h: Heading) -> (r: Heading)
    ensures
        dir(r) == rot_ccw(dir(h)),
// END SPEC
{
    match h {
        Heading::E => Heading::N,
        Heading::N => Heading::W,
        Heading::W => Heading::S,
        Heading::S => Heading::E,
    }
}

/* SKELETON · turn_right
  1. match on h again, one arm per heading.                                                    R1
  2. The ensures turns the RESULT: rot_ccw(dir(r)) == dir(h) says "a left turn from r gives h".
     In each arm, return the heading from which a left turn leads to h.                     R2 R3
  Checkpoints. With turn_left's four arms copied here (step 2 skipped): "postcondition not
  satisfied" on the ensures, with both parts of the pair marked ✘ in the tree. The same error
  appears for the body `turn_left(h)`.
*/
// BEGIN SPEC
fn turn_right(h: Heading) -> (r: Heading)
    ensures
        rot_ccw(dir(r)) == dir(h),
// END SPEC
{
    match h {
        Heading::E => Heading::S,
        Heading::N => Heading::E,
        Heading::W => Heading::N,
        Heading::S => Heading::W,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both bodies are a single match on h whose four arms are headings (R1). Nothing to prove by hand.
H2. Draw the compass: a left turn goes E, N, W, S and back to E, the order in which the enum lists
    them (R2, W1). turn_right goes the other way round: its ensures is turn_left's, read from the
    result back to the argument (R3).
H3. turn_left: match h { Heading::E => Heading::N, Heading::N => Heading::W, … }
    turn_right: the same pairs with the arrows reversed, so Heading::N => Heading::E, …
*/
