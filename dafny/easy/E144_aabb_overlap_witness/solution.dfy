// E144 | An AABB overlap test is exact | 2-3 min | existential postcondition, witness by assert, if-then-else expression, AABB, collision detection
// GOAL
//   An AABB (axis-aligned bounding box) is a rectangle with sides parallel to the x and y axes. Here
//   it is a closed box of integer points: Box(minx, maxx, miny, maxy) contains (x, y) when
//   minx <= x <= maxx and miny <= y <= maxy, edges included. WF(b) (well-formed) says min <= max on
//   both axes. Write the overlap test every collision engine runs first: r is true exactly when
//   some point lies in both boxes. Boxes that only touch, at an edge or a corner, overlap.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Overlaps
  1. Set r with one Boolean expression, no loop. Along one axis two boxes are apart only when
     one ends before the other starts, so "not apart" is two comparisons per axis, four in all.
     Touching counts, so equality must pass.                                                  R2
  2. Direction "a common point exists ==> r": nothing to write.                               R2
  3. Direction "r ==> a common point exists": inside `if r { … }`, compute one common point
     (x, y), each coordinate with an if-then-else expression over two edges.             R2, R3
  4. Still inside the if, assert that both boxes contain (x, y).                          R1, W1
  Checkpoints. Step 1 alone, or steps 1 and 3 without the assert of step 4: one error, "a
  postcondition could not be proved on this return path", on the ensures. Step 1 with < for <=
  and the rest right: the same error. Step 1 with only the two x comparisons: "assertion might
  not hold" at step 4, twice, once for each box. Steps 3 and 4 outside the `if r`: "assertion
  might not hold" at step 4. Step 4 for one box only: verifies (the other box's part is then
  proved with the exists).
*/

// BEGIN SPEC
datatype Box = Box(minx: int, maxx: int, miny: int, maxy: int)

ghost predicate WF(b: Box) { b.minx <= b.maxx && b.miny <= b.maxy }

predicate Contains(b: Box, x: int, y: int) {
  b.minx <= x <= b.maxx && b.miny <= y <= b.maxy
}

method Overlaps(a: Box, b: Box) returns (r: bool)
  requires WF(a) && WF(b)
  ensures r <==> exists x, y :: Contains(a, x, y) && Contains(b, x, y)
// END SPEC
{
  r := a.minx <= b.maxx && b.minx <= a.maxx && a.miny <= b.maxy && b.miny <= a.maxy;
  if r {
    // WHY: the verifier never invents a witness for the exists; name a common point.
    var x := if a.minx >= b.minx then a.minx else b.minx;
    var y := if a.miny >= b.miny then a.miny else b.miny;
    assert Contains(a, x, y) && Contains(b, x, y);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from "apart": on some axis, one box ends before the other starts. r is the negation,
    written with <= (R2). Then ask which direction of <==> still fails.
H2. The failing direction is r ==> exists: the verifier does not invent a point (R1). Under
    `if r`, build one as W1 does, on x and on y separately. The leftmost common x is the larger
    of the two left edges, by an if-then-else expression (R3).
H3. var x := if a.minx >= b.minx then a.minx else b.minx;  (y the same way), then
    assert Contains(a, x, y) && Contains(b, x, y);
*/
