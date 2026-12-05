// M228 | XY routing on a 4x4 mesh | 15-20 min | Vec of structs built by two loops, two-sided cursor invariant, path-shape invariants over Seq, strictly increasing rank kept by an all-below-the-next bound, restating the first loop's exit fact
// GOAL
//   Model: InfiniBand Architecture Vol 1 fabric, reduced to 16 switches in a 4x4 2D mesh with
//   dimension-order (XY) routing, the rule of OpenSM's DOR routing engine and of on-chip mesh
//   networks; RC (reliable connected) transport plays no part here. A node is (x, y) with
//   x, y < 4. A channel Chan { x, y, dir } is the one-way link that leaves node (x, y) toward
//   E (x + 1), W (x - 1), N (y + 1) or S (y - 1). It ends at (end_x(c), end_y(c)), and link(c)
//   says both its ends are on the mesh. route returns the channels from the source (sx, sy) to
//   the target (tx, ty): the first leaves the source, each starts where the previous one ends,
//   the last ends at the target, and there are dist(sx, tx) + dist(sy, ty) of them, with
//   dist(a, b) = |a - b| (none when source == target). Every X hop (E or W, axis 0) comes
//   before every Y hop (N or S, axis 1). The frozen rank (E at x: x; W at x: 3 - x; N at y:
//   10 + y; S at y: 13 - y) strictly increases along the route: it is the channel numbering
//   Dally and Seitz use to prove that a routing cannot deadlock (every route takes its
//   channels in increasing rank order).
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Dir {
    E,
    W,
    N,
    S,
}

struct Chan {
    x: u8,
    y: u8,
    dir: Dir,
}

spec fn end_x(c: Chan) -> int {
    match c.dir {
        Dir::E => c.x + 1,
        Dir::W => c.x - 1,
        _ => c.x as int,
    }
}

spec fn end_y(c: Chan) -> int {
    match c.dir {
        Dir::N => c.y + 1,
        Dir::S => c.y - 1,
        _ => c.y as int,
    }
}

spec fn link(c: Chan) -> bool {
    c.x < 4 && c.y < 4 && match c.dir {
        Dir::E => c.x < 3,
        Dir::W => c.x > 0,
        Dir::N => c.y < 3,
        Dir::S => c.y > 0,
    }
}

spec fn axis(c: Chan) -> int {
    match c.dir {
        Dir::E | Dir::W => 0,
        Dir::N | Dir::S => 1,
    }
}

spec fn rank(c: Chan) -> int {
    match c.dir {
        Dir::E => c.x as int,
        Dir::W => 3 - c.x,
        Dir::N => 10 + c.y,
        Dir::S => 13 - c.y,
    }
}

spec fn dist(a: int, b: int) -> int {
    if a <= b { b - a } else { a - b }
}
// END SPEC

/* SKELETON · route
  1. State: r = Vec::new(); x: u8 = sx, the column the route has reached.
  2. X loop: while x != tx, decreases dist(x as int, tx as int). Push the hop that leaves
     (x, sy): Chan { x, y: sy, dir: Dir::E } then x = x + 1 when x < tx, else Dir::W and
     x = x - 1.                                                                                R1
  3. X-loop invariants (the `requires` are not known inside the loop: restate them):
       sx <= x <= tx || tx <= x <= sx              x moves from sx toward tx, from either side  R1
       r.len() == dist(sx as int, x as int)        one hop per column so far                    R1
       r.len() > 0 ==> r[0].x == sx && r[0].y == sy    the first hop (with r empty, x == sx)     R2
       r.len() > 0 ==> end_x(r[r.len() - 1]) == x && end_y(r[r.len() - 1]) == sy
                                                   the last hop ends at the cursor              R3
       the ensures' link, contiguity and rank clauses over r so far (keep their index forms:
         forall|k: int| 0 <= k < r.len() - 1 ==> … for contiguity,
         forall|i: int, j: int| 0 <= i < j < r.len() ==> … for the rank)                       R3 R4
       every hop so far ranks below the hop the loop pushes next:
         forall|k: int| 0 <= k < r.len() ==> rank(r[k]) < (if sx < tx { … } else { … })
         Work out the next hop's rank from rank's definition, as an int.                       R4
  4. Y loop: y: u8 = sy; while y != ty, decreases dist(y as int, ty as int). Push
     Chan { x, y, dir: Dir::N } then y = y + 1 when y < ty, else Dir::S and y = y - 1.
  5. Y-loop invariants: the X loop's exit fact x == tx, restated (R5); then step 3's list with
     y for x. The length is now dist(sx, tx) + dist(sy, y), the last hop ends at (tx, y), and
     the next-rank bound uses the Y ranks. At the turn it holds already: every hop so far is
     an X hop of rank at most 3, below every Y rank (W2).                                      R5 W2
  6. Return r. The axis clause needs no invariant: X ranks are at most 3 and Y ranks at least
     10, so an increasing rank never goes from Y back to X.
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
    Without the X loop's two-sided invariant: "invariant not satisfied at end of loop body" on
      the length invariant and on the rank invariant. The note "not all errors may have been
      reported" beside them is harmless (here and below).
    Without the X loop's first-hop invariant: "invariant not satisfied before loop" on the
      Y loop's first-hop invariant (the X loop itself still verifies).
    Without the X loop's next-rank bound: "invariant not satisfied at end of loop body" on the
      rank invariant, and "invariant not satisfied before loop" on the Y loop's bound (the
      bound is also what says every hop so far is an X hop).
    Without x == tx in the Y loop: "invariant not satisfied at end of loop body" on the Y
      loop's first-hop and last-hop invariants.
    Bound written (if sx < tx { x } else { 3 - x }): "`if` and `else` have incompatible types"
      (expected `u8`, found `int`): write x as int.
*/
// BEGIN SPEC
fn route(sx: u8, sy: u8, tx: u8, ty: u8) -> (r: Vec<Chan>)
    requires
        sx < 4 && sy < 4 && tx < 4 && ty < 4,
    ensures
        r.len() == dist(sx as int, tx as int) + dist(sy as int, ty as int),
        forall|k: int| 0 <= k < r.len() ==> link(r[k]),
        r.len() > 0 ==> r[0].x == sx && r[0].y == sy,
        forall|k: int| 0 <= k < r.len() - 1 ==> r[k + 1].x == end_x(r[k]) && r[k + 1].y == end_y(r[k]),
        r.len() > 0 ==> end_x(r[r.len() - 1]) == tx && end_y(r[r.len() - 1]) == ty,
        forall|i: int, j: int| 0 <= i < j < r.len() ==> axis(r[i]) <= axis(r[j]),
        forall|i: int, j: int| 0 <= i < j < r.len() ==> rank(r[i]) < rank(r[j]),
// END SPEC
{
    let mut r: Vec<Chan> = Vec::new();
    let mut x: u8 = sx;
    while x != tx
        invariant
            sx < 4 && sy < 4 && tx < 4 && ty < 4,
            // WHY: one-sided `sx <= x` is false on a westward route; the length needs both sides.
            sx <= x <= tx || tx <= x <= sx,
            r.len() == dist(sx as int, x as int),
            r.len() > 0 ==> r[0].x == sx && r[0].y == sy,
            r.len() > 0 ==> end_x(r[r.len() - 1]) == x && end_y(r[r.len() - 1]) == sy,
            forall|k: int| 0 <= k < r.len() ==> link(r[k]),
            forall|k: int| 0 <= k < r.len() - 1 ==> r[k + 1].x == end_x(r[k]) && r[k + 1].y == end_y(r[k]),
            forall|i: int, j: int| 0 <= i < j < r.len() ==> rank(r[i]) < rank(r[j]),
            // WHY: the rank of the hop pushed next; every new pair (k, new) is one instance.
            forall|k: int| 0 <= k < r.len() ==> rank(r[k]) < (if sx < tx { x as int } else { 3 - x }),
        decreases dist(x as int, tx as int),
    {
        if x < tx {
            r.push(Chan { x, y: sy, dir: Dir::E });
            x = x + 1;
        } else {
            r.push(Chan { x, y: sy, dir: Dir::W });
            x = x - 1;
        }
    }
    let mut y: u8 = sy;
    while y != ty
        invariant
            sx < 4 && sy < 4 && tx < 4 && ty < 4,
            // WHY: the X loop's exit fact is forgotten inside this loop, like the requires.
            x == tx,
            sy <= y <= ty || ty <= y <= sy,
            r.len() == dist(sx as int, tx as int) + dist(sy as int, y as int),
            r.len() > 0 ==> r[0].x == sx && r[0].y == sy,
            r.len() > 0 ==> end_x(r[r.len() - 1]) == tx && end_y(r[r.len() - 1]) == y,
            forall|k: int| 0 <= k < r.len() ==> link(r[k]),
            forall|k: int| 0 <= k < r.len() - 1 ==> r[k + 1].x == end_x(r[k]) && r[k + 1].y == end_y(r[k]),
            forall|i: int, j: int| 0 <= i < j < r.len() ==> rank(r[i]) < rank(r[j]),
            forall|k: int| 0 <= k < r.len() ==> rank(r[k]) < (if sy < ty { 10 + y } else { 13 - y }),
        decreases dist(y as int, ty as int),
    {
        if y < ty {
            r.push(Chan { x, y, dir: Dir::N });
            y = y + 1;
        } else {
            r.push(Chan { x, y, dir: Dir::S });
            y = y - 1;
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops, X first and then Y, each pushing the hop that leaves the cursor (W1 is one
    leg, W2 two legs). The path shape is W1's three invariants (R1, R2, R3). The rank needs a
    bound: every hop so far ranks below the next hop (R4).
H2. X loop: restated requires; the two-sided cursor and the length (R1); the first hop (R2);
    the last hop ends at (x, sy) (R3); link, contiguity and rank pairs over r so far; the
    next-rank bound (R4). Y loop: the same with y, plus x == tx (R5). The bound at the turn
    holds because X ranks are at most 3 (W2).
H3. X loop: forall|k: int| 0 <= k < r.len() ==> rank(r[k]) < (if sx < tx { x as int } else { 3 - x }),
    Y loop: x == tx, sy <= y <= ty || ty <= y <= sy,
        r.len() == dist(sx as int, tx as int) + dist(sy as int, y as int),
        r.len() > 0 ==> end_x(r[r.len() - 1]) == tx && end_y(r[r.len() - 1]) == y,
        forall|k: int| 0 <= k < r.len() ==> rank(r[k]) < (if sy < ty { 10 + y } else { 13 - y }),
*/
