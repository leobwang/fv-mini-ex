// M286 | Sweep-and-prune along x finds every overlapping pair | 15-20 min | generalizing a lemma, nested recursion, early stop justified by sortedness, set of pairs, exists witness, collision detection, broad phase [R63]
// GOAL
//   The broad phase of a collision engine finds the pairs of boxes that may touch, without
//   testing every pair. A Box(minx, maxx, miny, maxy) is a closed rectangle of integer points;
//   WF(b) (well-formed) says min <= max on both axes. Overlap(a, b): the two boxes share a point;
//   boxes that only touch, at an edge or a corner, overlap. Sweep-and-prune takes the boxes sorted
//   by left edge: SortedMin(bs), ties allowed. For each i it scans j = i + 1, i + 2, … and stops
//   ("prunes") at the first box j that starts right of box i, bs[j].minx > bs[i].maxx. Before
//   that stop it reports the pair (i, j) when the two boxes overlap on y (YOverlap), and it never
//   tests the other x comparison, bs[i].minx <= bs[j].maxx. SAP(bs) is the list of reported
//   pairs; AllPairs(bs) is the set of all pairs i < j that overlap; NoDup(ps) says that no pair
//   occurs twice in the list ps.
//   Prove SAPExact: on sorted, well-formed boxes the sweep reports exactly the overlapping pairs,
//   each once. Then prove UnsortedMisses: without SortedMin it can miss an overlapping pair, by
//   exhibiting a list of boxes.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A closed rectangle of integer points with sides parallel to the axes.
datatype Box = Box(minx: int, maxx: int, miny: int, maxy: int)

ghost predicate WF(b: Box) { b.minx <= b.maxx && b.miny <= b.maxy }

predicate YOverlap(a: Box, b: Box) { a.miny <= b.maxy && b.miny <= a.maxy }

ghost predicate Overlap(a: Box, b: Box)
{
  a.minx <= b.maxx && b.minx <= a.maxx && a.miny <= b.maxy && b.miny <= a.maxy
}

ghost predicate SortedMin(bs: seq<Box>)
{
  forall i, j :: 0 <= i < j < |bs| ==> bs[i].minx <= bs[j].minx
}

// Row i of the sweep, from index j on: stop at the first box that starts right of box i,
// otherwise test y only.
function SweepFrom(bs: seq<Box>, i: nat, j: nat): seq<(int, int)>
  requires i < |bs|
  decreases |bs| - j
{
  if j >= |bs| || bs[j].minx > bs[i].maxx then []
  else (if YOverlap(bs[i], bs[j]) then [(i, j)] else []) + SweepFrom(bs, i, j + 1)
}

// The rows i, i + 1, … of the sweep. Row i starts right after box i.
function SweepRows(bs: seq<Box>, i: nat): seq<(int, int)>
  decreases |bs| - i
{
  if i >= |bs| then [] else SweepFrom(bs, i, i + 1) + SweepRows(bs, i + 1)
}

// Sweep-and-prune: the list of reported pairs.
function SAP(bs: seq<Box>): seq<(int, int)> { SweepRows(bs, 0) }

// What a brute-force check of every pair would find.
ghost function AllPairs(bs: seq<Box>): set<(int, int)>
{
  set i, j | 0 <= i < j < |bs| && Overlap(bs[i], bs[j]) :: (i, j)
}

ghost predicate NoDup(ps: seq<(int, int)>)
{
  forall k, l :: 0 <= k < l < |ps| ==> ps[k] != ps[l]
}
// END SPEC

/* SKELETON · SAPExact
  1. SAP is two recursions, one inside the other: SweepRows walks over i, SweepFrom over j.
     SAPExact is about their start values only, so neither recursion can use it as an induction
     hypothesis. Write two lemmas of your own, outside the spec regions (after SAPExact's body,
     say): one about SweepFrom at every i and j, one about SweepRows at every i.           R1, R2
  2. Each lemma has two conclusions:
       which pairs are in the list, as  forall a, b :: (a, b) in … <==> …  (not as an equation
         between sets). For one row: which a, and which b? For the rows from i on: which a?    R1
       the list has no duplicates. Its proof needs the first conclusion.                       R3
  3. The hypotheses. The row lemma needs both hypotheses of SAPExact: SortedMin says that the
     stop loses nothing, and SortedMin with WF supplies the x comparison that the sweep never
     tests. It also needs to know how i and j are ordered.                                 R4, R5
  4. The row lemma's body: induction, a call at j + 1 when the scan goes on. Nothing to write for
     the branch that stops. It needs a decreases clause; copy the function's.              R1, R4
  5. The lemma about the rows: call the row lemma for row i, at the j where SweepRows starts it,
     and the lemma itself at i + 1, with its own decreases clause. That no pair of row i comes
     back in a later row needs no step.                                                    R1, W1
  6. SAPExact's body: call the second lemma at the first row. That proves NoDup. For the set
     equation, take an arbitrary p in SAP(bs) and split it into its two numbers.       R2, R6, W1
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on this
  return path", one per ensures. Step 6 with only the call: the first of these stays. With a forall
  statement over p in SAP(bs) but p not split: "possible violation of postcondition of forall
  statement". The next four are errors in your two lemmas. The row lemma without SortedMin,
  without WF, or without the order of i and j: one postcondition error, on its first conclusion.
  Without its decreases clause: "cannot prove termination; try supplying a decreases clause".
  Without its first conclusion: three postcondition errors, one on its own NoDup and one per
  conclusion of the lemma about the rows. Step 5 without the call of the row lemma: two
  postcondition errors, one per conclusion. Without the recursive calls of steps 4 and 5 it still
  verifies: Dafny's automatic induction makes them, as long as the decreases clauses are there.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma SAPExact(bs: seq<Box>)
  requires SortedMin(bs)
  requires forall i :: 0 <= i < |bs| ==> WF(bs[i])
  ensures (set p | p in SAP(bs)) == AllPairs(bs)
  ensures NoDup(SAP(bs))
// END SPEC
{
  RowsOK(bs, 0);
  forall p | p in SAP(bs) ensures p in AllPairs(bs) {
    var (i, j) := p;  // WHY: names the witnesses i, j that membership in AllPairs asks for.
  }
}

// Row i from index j on reports exactly the partners b >= j of box i, each once.
lemma RowOK(bs: seq<Box>, i: nat, j: nat)
  requires SortedMin(bs)
  requires forall k :: 0 <= k < |bs| ==> WF(bs[k])
  requires i < j && i < |bs|
  ensures forall a, b :: (a, b) in SweepFrom(bs, i, j) <==>
    a == i && j <= b < |bs| && Overlap(bs[i], bs[b])
  ensures NoDup(SweepFrom(bs, i, j))
  decreases |bs| - j
{
  if j < |bs| && bs[j].minx <= bs[i].maxx { RowOK(bs, i, j + 1); }
}

// The rows from i on report exactly the overlapping pairs (a, b) with i <= a, each once.
lemma RowsOK(bs: seq<Box>, i: nat)
  requires SortedMin(bs)
  requires forall k :: 0 <= k < |bs| ==> WF(bs[k])
  ensures forall a, b :: (a, b) in SweepRows(bs, i) <==>
    i <= a < b < |bs| && Overlap(bs[a], bs[b])
  ensures NoDup(SweepRows(bs, i))
  decreases |bs| - i
{
  if i < |bs| {
    RowOK(bs, i, i + 1);
    RowsOK(bs, i + 1);
  }
}

/* SKELETON · UnsortedMisses
  1. The witness is a list of boxes, all well-formed. Three are enough: some row must stop too
     early, at a box that starts far to the right, and a later box must overlap the row's own.  R7
  2. Name the list, var bs := [ … ];, then assert that the missed pair is not in SAP(bs).      R7
  Checkpoints. The empty body (the stub), and the var line alone: one error, "a postcondition could
  not be proved on this return path". The same boxes in sorted order, with the pair renumbered:
  "assertion might not hold" at step 2.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma UnsortedMisses()
  ensures exists bs: seq<Box>, i: nat, j: nat ::
    (forall k :: 0 <= k < |bs| ==> WF(bs[k])) &&
    i < j < |bs| && Overlap(bs[i], bs[j]) && (i, j) !in SAP(bs)
// END SPEC
{
  var bs := [Box(0, 4, 0, 1), Box(7, 9, 0, 1), Box(2, 5, 0, 1)];
  assert (0, 2) !in SAP(bs);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not look for one induction that proves SAPExact. Say what one row returns when its scan
    starts at any j, then what the rows from any i on return (R1). The two statements at the start
    values are what SAPExact needs (R2). For UnsortedMisses, put a far box between two boxes that
    overlap.
H2. The row from j on returns the pairs (i, b) with b >= j whose boxes overlap; the rows from i on
    return the overlapping pairs (a, b) with a >= i. Both also ensure NoDup of their list (R3), and
    both require SortedMin and WF (R4, R5); the row lemma also requires i < j. Then SAPExact is
    one call and a forall statement over p in SAP(bs), as at the end of W1 (R6).
H3. lemma RowOK(bs: seq<Box>, i: nat, j: nat)
      ensures forall a, b :: (a, b) in SweepFrom(bs, i, j) <==>
        a == i && j <= b < |bs| && Overlap(bs[i], bs[b])
    lemma RowsOK(bs: seq<Box>, i: nat)
      ensures forall a, b :: (a, b) in SweepRows(bs, i) <==>
        i <= a < b < |bs| && Overlap(bs[a], bs[b])
    plus the NoDup ensures, the requires of H2 and the decreases clauses of the two functions.
    UnsortedMisses: box 0 = Box(0, 4, 0, 1), box 1 starts at x = 7, box 2 at x = 2;
    assert (0, 2) !in SAP(bs);
*/
