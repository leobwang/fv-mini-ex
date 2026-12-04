// M161 | Build the precedence graph | 10-15 min | datatypes, tuples, sets, set comprehension, nested loops, ghost function, precedence graph, conflict serializability
// GOAL
//   A history h is a seq of operations, run one at a time in order (an operation's index is its
//   time). An operation is Read(t, k) or Write(t, k, v): transaction t reads or writes key k (t and
//   k are nat ids; v is the int written). Two operations CONFLICT when they belong to different
//   transactions, touch the same key, and at least one is a Write. The PRECEDENCE GRAPH of h has
//   an edge (Ti, Tj) when an operation of Ti comes before a conflicting operation of Tj; PrecEdges(h)
//   is its set of edges. (h is CONFLICT-SERIALIZABLE when some serial order, one transaction after
//   another, keeps every conflicting pair in h's order; that holds exactly when this graph has no
//   cycle.) Write BuildPrecedence(h), which returns exactly PrecEdges(h), with two nested loops
//   that add one edge at a time: for each operation j, scan the operations before it. PrecEdges
//   is ghost: code cannot call it. Conflict is compiled: code may.
//   REVIEW RULE (./check cannot enforce it): a compiled copy of PrecEdges's set comprehension,
//   assigned to g with no loop, also verifies (cheatsheet Traps); that is not a solution.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · BuildPrecedence
  1. g starts empty. Outer loop for j := 0 to |h|: operation j is the LATER end of every edge
     this pass adds. Its invariant: g is the precedence graph of the history so far,
       g == PrecEdges(h[..j])                                                                 R2
  2. Inner loop for i := 0 to j, over the operations before j. It assigns g, so its invariant
     must say what ALL of g is: the outer part, plus the edges into operation j from the
     operations at positions 0 .. i - 1:
       g == PrecEdges(h[..j]) + (the edges into j from the first i operations)               R4
     Write that second set as a ghost helper function of your own, below the method (outside
     the spec): a set comprehension over one position a < i (R1), with a `requires` that puts
     its indices in range (R3). W1 is the inner loop on its own.                     R1, R3, W1
  3. Inner body: if Conflict(h[i], h[j]), add the edge (h[i].t, h[j].t) to g.                R1
  4. No assert is needed: the step from i to i + 1, the seam (at i = j the inner invariant is
     the outer one at j + 1) and h[..|h|] == h after the loop are all known by themselves.
  Checkpoints. Without the inner invariant: "this invariant could not be proved to be
  maintained by the loop" on the OUTER invariant. The inner invariant without its
  PrecEdges(h[..j]) part: that error, plus "this loop invariant could not be proved on entry" on
  the inner invariant. The inner invariant with only PrecEdges(h[..j]): "maintained" errors on
  both invariants. Adding the edge reversed, (h[j].t, h[i].t): "maintained" on the inner
  invariant. The helper without its `requires`: "index out of range" in its body. Without the
  outer invariant: "a postcondition could not be proved on this return path", and "could not
  be proved on entry" on the inner invariant.
*/

// BEGIN SPEC
datatype Op = Read(t: nat, k: nat) | Write(t: nat, k: nat, v: int)

predicate Conflict(a: Op, b: Op) {
  a.t != b.t && a.k == b.k && (a.Write? || b.Write?)
}

ghost function PrecEdges(h: seq<Op>): set<(nat, nat)> {
  set i, j | 0 <= i < j < |h| && Conflict(h[i], h[j]) :: (h[i].t, h[j].t)
}

method BuildPrecedence(h: seq<Op>) returns (g: set<(nat, nat)>)
  ensures g == PrecEdges(h)
// END SPEC
{
  g := {};
  for j := 0 to |h|
    invariant g == PrecEdges(h[..j])
  {
    // WHY: the inner loop assigns g, so its invariant restates the outer part; Into alone is not g.
    for i := 0 to j
      invariant g == PrecEdges(h[..j]) + Into(h, i, j)
    {
      if Conflict(h[i], h[j]) {
        g := g + {(h[i].t, h[j].t)};
      }
    }
  }
}

// Into(h, i, j): the edges into operation j from the operations at positions 0 .. i - 1.
ghost function Into(h: seq<Op>, i: nat, j: nat): set<(nat, nat)>
  requires i <= j < |h|
{
  set a | 0 <= a < i && Conflict(h[a], h[j]) :: (h[a].t, h[j].t)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops, two invariants, one helper ghost function, no asserts. The outer invariant is the
    spec function at a prefix (R2); the inner one restates it and adds the edges into operation j
    found so far (R4), written with a helper like W1's (R1, R3).
H2. Outer: g == PrecEdges(h[..j]). Inner: g == PrecEdges(h[..j]) + Into(h, i, j), where
    Into(h, i, j) is the set of edges (h[a].t, h[j].t) for the positions a < i whose operation
    conflicts with h[j]. Its requires: i <= j < |h|.
H3. ghost function Into(h: seq<Op>, i: nat, j: nat): set<(nat, nat)>
      requires i <= j < |h|
    { set a | 0 <= a < i && Conflict(h[a], h[j]) :: (h[a].t, h[j].t) }
    invariant g == PrecEdges(h[..j])                  (outer loop)
    invariant g == PrecEdges(h[..j]) + Into(h, i, j)  (inner loop)
*/
