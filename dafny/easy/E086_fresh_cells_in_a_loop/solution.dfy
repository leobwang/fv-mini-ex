// E086 | Fresh cells in a loop | 2-3 min | class, new, fresh, loop invariant, object identity
// GOAL
//   Cell is a class: each Cell object holds one int field val. MakeCells(n) returns a sequence r
//   of n cells, each one fresh (allocated after MakeCells started) and holding 0, and no two the
//   same object: r[i] != r[j] compares the objects themselves, not their val fields. The frozen
//   Client writes one cell and checks that the others still hold 0, which needs exactly that.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MakeCells
  1. Start from the empty sequence, r := [], and one loop: for i := 0 to n. Each pass makes one
     cell with new Cell(0) and appends it to r.                                               R2
  2. Four invariants. Each is one postcondition with n replaced by i, because the loop changes r
     and the verifier forgets at the loop head every fact about r that no invariant states:
       the length so far:                          |r| == i
       every cell so far was made by this call:    forall k :: 0 <= k < i ==> fresh(r[k])      R1
       every cell so far holds 0:                  forall k :: 0 <= k < i ==> r[k].val == 0    R3
       no two cells so far are the same object:    forall k, l :: …                            R2
  3. Nothing else: the new cell differs from every cell already in r by itself (R2's probe).
  Checkpoints. Without the fresh invariant: one error, "a postcondition could not be proved on
  this return path", at MakeCells's opening brace, with the second ensures as related location.
  Without the val invariant: the same error at the same ensures. Without the distinctness
  invariant: the same error, now with the third ensures. Without the length invariant: "index
  out of range" on each r[k] and r[l] of the other three invariants (nothing says k < |r|), and
  "this invariant could not be proved to be maintained by the loop" on the fresh invariant.
*/

// BEGIN SPEC
class Cell {
  var val: int

  constructor (v: int)
    ensures val == v
  {
    val := v;
  }
}

method MakeCells(n: nat) returns (r: seq<Cell>)
  ensures |r| == n
  ensures forall i :: 0 <= i < n ==> fresh(r[i]) && r[i].val == 0
  ensures forall i, j :: 0 <= i < j < n ==> r[i] != r[j]
// END SPEC
{
  r := [];
  for i := 0 to n
    invariant |r| == i
    invariant forall k :: 0 <= k < i ==> fresh(r[k])
    invariant forall k :: 0 <= k < i ==> r[k].val == 0
    // WHY: every cell holds 0, so equal values say nothing about which cells are the same object.
    invariant forall k, l :: 0 <= k < l < i ==> r[k] != r[l]
  {
    var c := new Cell(0);
    r := r + [c];
  }
}

// BEGIN SPEC
method Client()
{
  var cs := MakeCells(3);
  cs[0].val := 5;
  assert cs[1].val == 0 && cs[2].val == 0;
  assert cs[0].val == 5;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop changes r, so at the loop head the verifier knows about r only what the invariants
    say. Every postcondition needs a matching invariant over the part already built (R1, R3).
H2. The new cell is different from every cell already in r without help (R2's first probe), but
    "no two elements of r are the same object" is a fact about all of r: it must be an invariant
    too (R2). val == 0 for every cell says nothing about which cells are the same object.
H3. invariant |r| == i
    invariant forall k :: 0 <= k < i ==> fresh(r[k])
    invariant forall k :: 0 <= k < i ==> r[k].val == 0
    invariant forall k, l :: 0 <= k < l < i ==> r[k] != r[l]
    (body: var c := new Cell(0); r := r + [c];)
*/
