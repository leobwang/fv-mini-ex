// M271 | Grid robot executes motion primitives without entering an obstacle | 15-20 min | flat index y*cols + x (nonlinear_arith), usize underflow at the map edge, enum commands, loop that logs every state
// GOAL
//   A grid robot executes a list of commands and logs its pose after each one, after the step
//   function of MiniGrid, a grid-world simulator. Each command is a motion primitive, a small fixed
//   motion from which longer paths are built. Subset modeled: the primitives left, right and
//   forward; no objects to pick up, no goal cell, no step limit. One command takes one tick.
//   The map has cols * rows cells. Cell (x, y) is entry y * cols + x of g; 0 means free, any other
//   value means not free. x points east and y points north, so row 0 is the south edge (as in
//   OccupancyGrid, the map message of ROS, the Robot Operating System; MiniGrid's own y points
//   down). A pose is a cell plus a heading.
//   Left and Right turn the robot by 90 degrees on the spot. Forward moves it one cell along its
//   heading if that cell is on the map and free; otherwise the pose does not change.
//   execute(g, cols, rows, start, cmds): return the trace, the list of all poses. trace[0] is
//   start, and trace[k + 1] is the pose after command cmds[k]. The robot starts on a free cell;
//   prove also that no pose of the trace is off the map or on an occupied cell.
//   Example: cols = 3, rows = 2, g = [0, 0, 0, 1, 0, 0], so only cell (0, 1) is occupied. From
//   (0, 0) facing W: Forward stays (map edge), Right turns to N, Forward stays (occupied cell),
//   Right turns to E, Forward moves to (1, 0).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

fn cell_free(g: &Vec<u8>, cols: usize, rows: usize, x: usize, y: usize) -> (b: bool)
    requires
        g.len() == cols * rows,
    ensures
        b == free(g@, cols, rows, (x as int, y as int)),
{
    if x < cols && y < rows {
        assert(y * cols + x < cols * rows) by (nonlinear_arith)
            requires x < cols, y < rows;
        g[y * cols + x] == 0
    } else {
        false
    }
}

fn apply(g: &Vec<u8>, cols: usize, rows: usize, p: Pose, c: Cmd) -> (q: Pose)
    requires
        g.len() == cols * rows,
        free(g@, cols, rows, cell(p)),
    ensures
        step(g@, cols, rows, p, c, q),
{
    match c {
        Cmd::Forward => {
            let (x, y) = match p.h {
                Heading::E => (p.x + 1, p.y),
                Heading::N => (p.x, p.y + 1),
                Heading::W => if p.x == 0 { return p; } else { (p.x - 1, p.y) },
                Heading::S => if p.y == 0 { return p; } else { (p.x, p.y - 1) },
            };
            if cell_free(g, cols, rows, x, y) { Pose { x, y, h: p.h } } else { p }
        },
        Cmd::Left => {
            let h = match p.h {
                Heading::E => Heading::N,
                Heading::N => Heading::W,
                Heading::W => Heading::S,
                Heading::S => Heading::E,
            };
            Pose { h, ..p }
        },
        Cmd::Right => {
            let h = match p.h {
                Heading::E => Heading::S,
                Heading::S => Heading::W,
                Heading::W => Heading::N,
                Heading::N => Heading::E,
            };
            Pose { h, ..p }
        },
    }
}

/* SKELETON · execute
  1. Write a helper fn above the spec: is the cell (x, y), given as two usize, on the map and free?
     Its ensures says that the returned bool is the spec's `free` at that cell; its requires is what
     you need to read g.                                                                       R3
     Test the range before you read g. The entry number multiplies two variables, so state and
     prove that it is below cols * rows. That proof sees only the facts you list for it.       R1
  2. Write a second helper fn: one command. It takes a pose and a command and returns the next
     pose; its ensures is the spec's `step`. One match arm per command:                        R4
       Forward   work out the cell ahead in usize. Heading W at x == 0 and heading S at y == 0
                 have no cell ahead: return the pose unchanged before you subtract.        R2, W1
                 Then ask helper 1 whether to move.
       turns     a match on the heading, as in E145. Nothing to prove.
  3. In execute: a new Vec, then push start. Loop for i in 0..cmds.len(); each pass applies
     cmds[i] to the last pose of the trace and pushes the result.                              R5
  4. Invariants:
       g.len() == …                      restated from `requires`                              R5
       trace.len() == …                  where the next push lands                             R5
       trace[0] == start                 kept by every push                                    R5
       forall|k: int| 0 <= k < i ==> …   the commands done so far obey `step`                  R5
     One more is missing: go through the last postcondition and through the requires of your second
     helper, and see what the loop has to remember for them.                                   R6
  5. After the loop, return the trace. Nothing more to add.
  Checkpoints.
  - Helper 1 without the product fact: "possible arithmetic underflow/overflow" on the line that
    reads g. With the product fact but without one of the two range tests: "requires not
    satisfied" on the assert, and "postcondition not satisfied" on the helper's ensures.
  - The product fact with g.len() in place of cols * rows, and only the two range tests in its
    requires: "assertion failed". There g.len() == cols * rows is not known.
  - Helper 1 without its ensures: "postcondition not satisfied" in helper 2, with ✘ on
    `cell(q) == if free(…) { ahead } else { cell(old(p)) }`. The same if Forward always moves.
  - Helper 2 without the early return at x == 0: "possible arithmetic underflow/overflow", with
    `0 <= p.x - 1 ✘`. The same error on x + 1 and y + 1 means that the helper does not know that the
    robot is on the map.
  - Right with the four arms of Left: "postcondition not satisfied", with ✘ on
    `rot_ccw(dir(q.h)) == dir(old(p).h)`.
  - Loop without g.len() == …: "precondition not satisfied" at the call of helper 2.
  - Loop without the invariant about the commands done so far: "postcondition not satisfied" on the
    clause with `step`.
  - Loop with exactly the four invariants listed in step 4: "postcondition not satisfied" on the last
    clause and, if helper 2 requires what it needs, "precondition not satisfied" at its call.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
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

#[derive(Clone, Copy)]
enum Cmd {
    Forward,
    Left,
    Right,
}

#[derive(Clone, Copy)]
struct Pose {
    x: usize,
    y: usize,
    h: Heading,
}

spec fn cell(p: Pose) -> (int, int) {
    (p.x as int, p.y as int)
}

// Cell c = (x, y) is on the map and free. c may be any pair of ints, also a negative one.
spec fn free(g: Seq<u8>, cols: usize, rows: usize, c: (int, int)) -> bool {
    &&& 0 <= c.0 < cols
    &&& 0 <= c.1 < rows
    &&& g[c.1 * cols + c.0] == 0
}

// Command c takes the robot from pose p to pose q.
spec fn step(g: Seq<u8>, cols: usize, rows: usize, p: Pose, c: Cmd, q: Pose) -> bool {
    match c {
        Cmd::Forward => {
            let ahead = (p.x + dir(p.h).0, p.y + dir(p.h).1);
            &&& q.h == p.h
            &&& cell(q) == if free(g, cols, rows, ahead) { ahead } else { cell(p) }
        },
        Cmd::Left => cell(q) == cell(p) && dir(q.h) == rot_ccw(dir(p.h)),
        // A right turn, seen from its result: a left turn from q gives p back.
        Cmd::Right => cell(q) == cell(p) && rot_ccw(dir(q.h)) == dir(p.h),
    }
}

fn execute(g: &Vec<u8>, cols: usize, rows: usize, start: Pose, cmds: &Vec<Cmd>) -> (trace: Vec<Pose>)
    requires
        g.len() == cols * rows,
        free(g@, cols, rows, cell(start)),
    ensures
        trace.len() == cmds.len() + 1,
        trace[0] == start,
        forall|k: int| 0 <= k < cmds.len() ==> step(g@, cols, rows, trace[k], #[trigger] cmds[k], trace[k + 1]),
        forall|k: int| 0 <= k < trace.len() ==> free(g@, cols, rows, cell(#[trigger] trace[k])),
// END SPEC
{
    let mut trace: Vec<Pose> = Vec::new();
    trace.push(start);
    for i in 0..cmds.len()
        invariant
            g.len() == cols * rows,
            trace.len() == i + 1,
            trace[0] == start,
            forall|k: int| 0 <= k < i ==> step(g@, cols, rows, trace[k], #[trigger] cmds[k], trace[k + 1]),
            forall|k: int| 0 <= k <= i ==> free(g@, cols, rows, cell(#[trigger] trace[k])),
    {
        let q = apply(g, cols, rows, trace[i], cmds[i]);
        trace.push(q);
    }
    trace
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split the work: a helper that tests one cell (R1, R3), a helper that applies one command (R2, R4,
    W1), and a loop that only calls the second one and pushes (R5). All arithmetic is in the helpers.
H2. The step helper needs to know that the pose it gets is on the map (otherwise x + 1 may overflow),
    so it requires `free` at that pose. In the loop that must hold for the last pose of the trace,
    and at the end for every pose: one forall over the whole trace gives both (R6). `step` keeps it
    without help: the robot either moves to a free cell or stays where it was.
H3. test helper:  assert(y * cols + x < cols * rows) by (nonlinear_arith) requires x < cols, y < rows;
    step helper:  Heading::W => if p.x == 0 { return p; } else { (p.x - 1, p.y) },
    loop:         forall|k: int| 0 <= k <= i ==> free(g@, cols, rows, cell(#[trigger] trace[k])),
*/
