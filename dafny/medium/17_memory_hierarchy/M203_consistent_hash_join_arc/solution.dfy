// M203 | Consistent hashing: a join moves only the new arc | 10-15 min | while scan of a sorted seq, sorted insert with slices, wraparound neighbour, ring distance, memory hierarchy
// GOAL
//   Consistent hashing spreads the keys of a distributed cache over its servers (nodes) so that
//   adding a node moves few keys. The ring has R = 64 positions (Pos: an int in 0..63), read
//   clockwise and wrapping from 63 back to 0. Each node sits at a position, and each key is hashed
//   to a position h (the hash is abstract: keys arrive as positions). Dist(h, n) is the clockwise
//   distance from h to n, in 0..63. The OWNER of h in a set S of node positions is the first node
//   at h or clockwise after it, the n in S with the least Dist(h, n) (a node at h owns h, since
//   Dist(h, h) == 0): IsOwner(S, h, n). InArc(lo, m, h) says h lies on the arc (lo, m]: past lo,
//   up to and including m. The ring is stored as nodes, a nonempty, strictly increasing (Incr) seq
//   of positions; Elems(nodes) is its set of elements.
//   1. Lookup(nodes, h): return the owner of h. Past the last node the ring wraps to the first.
//   2. Join(nodes, m), for a new position m: return nodes', the ring with m inserted (still
//      strictly increasing), lo, the node just before m on the ring (counter-clockwise), and hi,
//      the node just after m, which owned m's arc until now. The frozen ensures then say: a key h
//      changes owner exactly when h is on (lo, m]; it moves to m, its old owner was hi, and every
//      other key keeps its owner.
//   No timing and no crashes. How evenly keys spread is a probability fact, out of scope here.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Lookup and Join below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const R: int := 64
type Pos = p: int | 0 <= p < R

// Clockwise distance from h to n, in case-split form (no %).
function Dist(h: Pos, n: Pos): int
{
  if n >= h then n - h else n - h + R
}

ghost function Elems(nodes: seq<Pos>): set<Pos>
{
  set x | x in nodes
}

ghost predicate Incr(nodes: seq<Pos>)
{
  forall i, j :: 0 <= i < j < |nodes| ==> nodes[i] < nodes[j]
}

// n owns h: n is a node, and no node is closer to h clockwise.
ghost predicate IsOwner(S: set<Pos>, h: Pos, n: Pos)
{
  n in S && forall x :: x in S ==> Dist(h, n) <= Dist(h, x)
}

// h is on the arc (lo, m]: past lo, up to and including m.
ghost predicate InArc(lo: Pos, m: Pos, h: Pos)
{
  0 < Dist(lo, h) <= Dist(lo, m)
}
// END SPEC

/* SKELETON · Lookup
  1. Scan for the first node at or past h: i from 0, while i < |nodes| && nodes[i] < h. The left
     operand of && makes the index in the right one safe.                                     R1
  2. Two invariants: a bound on i (without it the index in the next invariant is unsafe), and
     "every node already passed lies before h", a forall over the indices below i.        R1, R2
  3. After the loop the negated guard says: i == |nodes|, or nodes[i] >= h. Incr puts every later
     node at or past h as well; the verifier uses that by itself, with no step.               R3
  4. The answer is nodes[i] when i < |nodes|. Otherwise no node is at or past h, and the owner is
     the first node clockwise after the wrap.                                                 R6
  Checkpoints. Without the forall invariant: one error, "a postcondition could not be proved on
  this return path", at ensures IsOwner(Elems(nodes), h, n) (related location: IsOwner's body,
  n in S && forall x :: …). Without the bound invariant: one error, "index out of range", at
  nodes[j] in the forall invariant. Answering the last node when nothing is at or past h: the
  same error as without the forall invariant.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Lookup(nodes: seq<Pos>, h: Pos) returns (n: Pos)
  requires |nodes| > 0 && Incr(nodes)
  ensures IsOwner(Elems(nodes), h, n)
// END SPEC
{
  var i := 0;
  while i < |nodes| && nodes[i] < h
    invariant 0 <= i <= |nodes|
    invariant forall j :: 0 <= j < i ==> nodes[j] < h
  {
    i := i + 1;
  }
  if i < |nodes| { n := nodes[i]; } else { n := nodes[0]; }
}

/* SKELETON · Join
  1. The same scan as Lookup's, for m: the first index i with nodes[i] > m (m is not a node), and
     the same two invariants with m for h.                                            R1, R2, W1
  2. nodes': m inserted at index i, with slices. Its Incr and its element set follow from the
     forall invariant and Incr(nodes), with no step.                                      R4, W1
  3. hi, the node just after m: as Lookup's answer, wrapping forward past the end (calling
     Lookup(nodes, m) works too: its ensures are all the proof needs).                        R6
  4. lo, the node just before m: nodes[i - 1] when there is one. Find the other case from the
     error that lo := nodes[i - 1]; alone gives: which node comes before m when i == 0?   R5, R6
  5. Nothing for the movement ensures (the forall over h, a, b): once nodes', lo and hi are
     right, the verifier proves it by itself.
  Checkpoints. Without the forall invariant: one error, "a postcondition could not be proved on
  this return path", at ensures Incr(nodes') && … (related location: Incr's body). lo :=
  nodes[i - 1]; with no case for i == 0: one error, "index out of range", on that line. lo :=
  nodes[0] when i == 0, or lo := hi: one error, the same message, at the movement ensures
  forall h, a, b :: … (no related location inside a predicate).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Join(nodes: seq<Pos>, m: Pos) returns (nodes': seq<Pos>, lo: Pos, hi: Pos)
  requires |nodes| > 0 && Incr(nodes) && m !in Elems(nodes)
  ensures Incr(nodes') && Elems(nodes') == Elems(nodes) + {m}
  ensures lo in Elems(nodes) && hi in Elems(nodes)
  ensures forall h, a, b :: IsOwner(Elems(nodes), h, a) && IsOwner(Elems(nodes'), h, b) ==>
            (b == m <==> InArc(lo, m, h)) && (b == m ==> a == hi) && (b != m ==> b == a)
// END SPEC
{
  var i := 0;
  while i < |nodes| && nodes[i] < m
    invariant 0 <= i <= |nodes|
    invariant forall j :: 0 <= j < i ==> nodes[j] < m
  {
    i := i + 1;
  }
  nodes' := nodes[..i] + [m] + nodes[i..];
  // WHY: when i == 0 no node is below m, so m's counter-clockwise neighbour is the LAST node.
  if i > 0 { lo := nodes[i - 1]; } else { lo := nodes[|nodes| - 1]; }
  if i < |nodes| { hi := nodes[i]; } else { hi := nodes[0]; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both methods start with the same scan (R1, R2): the first index i whose node is at or past
    the position. Lookup answers from i (R6); Join inserts m at i (R4, W1) and reads its two ring
    neighbours around i, each with a wraparound case (R6).
H2. Two invariants per scan (R1, R2): a bound on i, and "every node passed is below the
    position". Lookup's answer is the node at i, with a wrapped case when i ran off the end (R6).
    Join inserts m at i with two slices (R4); hi is Lookup's answer at m; lo is the node at
    i - 1, with its own wrapped case when i == 0 (R6 the other way round).
H3. The invariants: 0 <= i <= |nodes| and forall j :: 0 <= j < i ==> nodes[j] < h (m in Join).
    Lookup: if i < |nodes| { n := nodes[i]; } else { n := nodes[0]; }. Join: nodes' :=
    nodes[..i] + [m] + nodes[i..], and hi as Lookup's answer. For lo when i == 0: every node is
    above m, so going counter-clockwise from m you pass 0, wrap to 63 and meet the largest node.
*/
