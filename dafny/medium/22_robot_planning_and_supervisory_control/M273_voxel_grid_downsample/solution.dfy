// M273 | Voxel-grid downsampling | 12-18 min | compiled set, seq accumulator, append, ghost variable, membership invariant, exists witness, ghost predicate around exists, voxel grid filter, point cloud, perception, robotics
// GOAL
//   A LiDAR or depth camera gives a point cloud far denser than a planner needs. A voxel-grid
//   filter cuts space into cubes of side s and keeps one point per occupied cube. (PCL, the Point
//   Cloud Library, has such a filter, VoxelGrid; it outputs each cube's centroid, which is not
//   modelled here: every output is a real input point.) A point is Pt(x, y, z), integer
//   millimetres; pts is the input cloud, a sequence of points. For s > 0, Key(p, s) =
//   Pt(p.x / s, p.y / s, p.z / s) names the cube (voxel) that p lies in: Dafny's / on int rounds
//   down for a positive divisor, also for negative coordinates (-1 / 10 == -1). FirstIn(pts, p, s):
//   p is some pts[i] and no point before i in pts lies in p's voxel. Covers(out, v, s): some point
//   of out lies in voxel v. Both are ghost predicates: specs, invariants and asserts may use them,
//   code may not. Write Downsample(pts, s), returning out such that every out[k] is the first
//   input point met in its voxel, no two outputs lie in the same voxel, and every input point's
//   voxel is covered by out.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes; R5 has probes only: it explains how the spec is written).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Downsample
  1. Two accumulators: out := [] for the result, and a compiled set seen: set<Pt> := {} of the
     voxels already used, so that "is this voxel new?" is one test, key !in seen.            R1, W2
  2. One loop, for i := 0 to |pts|, with four invariants:
       each output is first in its voxel:  the first postcondition as it stands
       no two outputs share a voxel:       the second postcondition as it stands
       seen is exactly the voxels of out:  forall q :: q in seen <==> …                      R4, W2
       every voxel before i is in seen:    forall j :: 0 <= j < i ==> …                      R1, W2
     Covers and FirstIn may appear in invariants (R5 says why the spec uses them).
  3. In the body, with key := Key(pts[i], s): if key !in seen, then
       name the old out (ghost var prev := out), append pts[i], and restate the old part:
         every prev[k] is still out[k];                                                      R2, W1
       name the witness for key: the new last element's voxel is key;                        R3, W1
       add key to seen.
     That pts[i] is first in its voxel needs no step: key !in seen and the last invariant say
     that no pts[j] with j < i has voxel key. If key is in seen already, change nothing.
  4. After the loop, the postconditions are the invariants at i = |pts|: no proof step.      W2
  Checkpoints. Without the R2 assert: "this invariant could not be proved to be maintained by
  the loop" on the seen invariant; the same without the R3 assert, without both, and without
  `seen := seen + {key};`. Without the seen invariant: that error on the no-shared-voxel
  invariant, and "a postcondition could not be proved on this return path" at the body's
  opening brace, related location the Covers postcondition. Without the every-voxel-before-i
  invariant: the invariant error on the first-in-its-voxel invariant, and the same postcondition
  error. Without the first or the second invariant: only the postcondition error, related
  location its own postcondition. Testing pts[i] !in seen in place of key !in seen type-checks
  (both are Pt), and the verifier gives up: "Verification out of resource (Downsample)".
  Testing !Covers(out, key, s) is rejected before verification: "assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context", at the
  append and at the update of seen.
  Try a checkpoint on a copy of this file: tools/check-file <copy>.
*/

// BEGIN SPEC
// A 3-D point with integer coordinates (millimetres).
datatype Pt = Pt(x: int, y: int, z: int)

// The voxel of side s that p lies in: each coordinate divided by s, rounded down.
function Key(p: Pt, s: int): Pt
  requires s > 0
{
  Pt(p.x / s, p.y / s, p.z / s)
}

// p is some pts[i], and no point before i in pts lies in p's voxel.
ghost predicate FirstIn(pts: seq<Pt>, p: Pt, s: int)
  requires s > 0
{
  exists i :: 0 <= i < |pts| && pts[i] == p &&
    forall j :: 0 <= j < i ==> Key(pts[j], s) != Key(p, s)
}

// Some point of out lies in voxel v.
ghost predicate Covers(out: seq<Pt>, v: Pt, s: int)
  requires s > 0
{
  exists k :: 0 <= k < |out| && Key(out[k], s) == v
}

method Downsample(pts: seq<Pt>, s: int) returns (out: seq<Pt>)
  requires s > 0
  ensures forall k :: 0 <= k < |out| ==> FirstIn(pts, out[k], s)
  ensures forall k, l :: 0 <= k < l < |out| ==> Key(out[k], s) != Key(out[l], s)
  ensures forall i :: 0 <= i < |pts| ==> Covers(out, Key(pts[i], s), s)
// END SPEC
{
  out := [];
  var seen: set<Pt> := {};
  for i := 0 to |pts|
    invariant forall k :: 0 <= k < |out| ==> FirstIn(pts, out[k], s)
    invariant forall k, l :: 0 <= k < l < |out| ==> Key(out[k], s) != Key(out[l], s)
    invariant forall q :: q in seen <==> Covers(out, q, s)
    invariant forall j :: 0 <= j < i ==> Key(pts[j], s) in seen
  {
    var key := Key(pts[i], s);
    if key !in seen {
      ghost var prev := out;
      out := out + [pts[i]];
      // WHY: Covers is an exists; each old witness must be restated in the new out.
      assert forall k :: 0 <= k < |prev| ==> out[k] == prev[k];
      assert Key(out[|out| - 1], s) == key;
      seen := seen + {key};
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the voxels already used in a compiled set beside out and scan pts once: W2's loop,
    with Key(pts[i], s) in place of the value a[i] (R1, R4, W2).
H2. Invariants: the first two postconditions as they stand; seen is exactly the voxels that out
    covers (R4); every voxel before i is in seen (R1). After the append, the two asserts of W1:
    the old part of out is unchanged (R2) and the new last element is the witness for key (R3).
H3. invariant forall q :: q in seen <==> Covers(out, q, s)
    invariant forall j :: 0 <= j < i ==> Key(pts[j], s) in seen
    (after out := out + [pts[i]]:  assert forall k :: 0 <= k < |prev| ==> out[k] == prev[k];
                                   assert Key(out[|out| - 1], s) == key;)
*/
