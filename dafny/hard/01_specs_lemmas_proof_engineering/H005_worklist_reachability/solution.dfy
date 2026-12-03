// H005 | Worklist reachability: a cardinality measure | 40-75 min | set cardinality, int decreases on |X|, ghost snapshot, processed-part invariant, invariant over all sets, exists witness, induction on a sequence, set comprehension, milestones
// GOAL
//   A graph g: map<nat, set<nat>> maps each node u (a key of g, so u in g.Keys) to its set of
//   successors g[u]; ValidGraph(g) says every successor is a node. Closed(g, S) says that every
//   node u of g that lies in the set S has all its successors in S. A path from a to b is a
//   nonempty sequence p with p[0] == a and last element b, each element a successor of the one
//   before (IsPath(g, p, a, b)); b is Reachable from a when such a path exists.
//   1. Reach(g, src) returns R without mentioning paths: src is in R, R <= g.Keys, R is closed,
//      and R is inside every closed S that contains src. Its worklist code is frozen, including
//      the measure decreases |g.Keys| - |R|, |work|, where |X| is the number of elements of the
//      finite set X. Fill the three TODO gaps: loop invariants, and ghost and proof lines at the
//      start and at the end of the loop body. Dafny does not know that a subset has at most as
//      many elements, so the measure needs two cardinality facts (CardMono, CardLt).
//   2. LeastClosedIsReachable: any R with those three properties holds exactly the nodes
//      reachable from src. This is why Reach's path-free spec means "the reachable nodes".
//   The gaps accept any code, but the ensures pin R down: whatever the gaps compute, they need
//   invariants that carry those ensures, and cardinality facts for the frozen measure.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the lemma below each have a SKELETON: the order in which those entries are
//   used. The milestones at the end of the file are the lemmas they call.

// BEGIN SPEC
predicate ValidGraph(g: map<nat, set<nat>>) { forall u :: u in g ==> g[u] <= g.Keys }

predicate Closed(g: map<nat, set<nat>>, S: set<nat>) { forall u :: u in S && u in g ==> g[u] <= S }

ghost predicate IsPath(g: map<nat, set<nat>>, p: seq<nat>, a: nat, b: nat) {
  |p| > 0 && p[0] == a && p[|p| - 1] == b &&
  forall i :: 0 <= i < |p| - 1 ==> p[i] in g && p[i + 1] in g[p[i]]
}

ghost predicate Reachable(g: map<nat, set<nat>>, a: nat, b: nat) { exists p :: IsPath(g, p, a, b) }
// END SPEC

/* SKELETON · Reach
  Each pass of the frozen loop takes a node u out of work, adds its successors g[u] to R, and
  puts the new ones, nw = g[u] - R, into work. Your lines go in the three TODO gaps; the
  milestones CardMono and CardLt are the two cardinality facts.
  1. After the loop the verifier knows only the invariants and work == {}. Bound the two sets:
     work <= R <= g.Keys (this also makes g[u] defined), and src in R.                       W2
  2. At the end work is empty, so Closed(g, R) must come from the nodes already taken out of
     work, the set R - work: every such node has all its successors in R.                R5, W2
  3. The last ensures is about every closed S that contains src. Carry it as an invariant of
     the same shape. One pass keeps it: u is in R, so in S, and S is closed.             R4, W2
  4. An int measure must be >= 0 at the end of every pass, and the verifier does not get
     |R| <= |g.Keys| from R <= g.Keys. Prove CardMono with a decomposition equation, and
     call it on R and g.Keys at the start of the body (the end works too).               R1, R3
  5. The measure must drop. When nw is empty R does not change and |work| drops, with no
     help. When nw is not empty R grows, but the verifier does not reliably see that |R| grows
     (Traps). Save R at the start of the body in a ghost variable R0; prove CardLt with the
     same equation as CardMono (the new part B - A is not empty, as in R2); at the end of the
     body call it on R0 and R, only when nw != {} (its requires needs that).         R1, R2, W1
  Checkpoints. Without the CardMono call: "decreases expression at index 0 must be bounded
  below by 0 at end of loop iteration", on the decreases line. Without the whole line
  if nw != {} { CardLt(R0, R); }: "decreases expression might not decrease", at the while
  (deleting only the call and leaving an empty if may verify by luck; see Traps). CardLt
  called also when nw is empty: "a precondition for this call could not be proved", at the
  call. Without step 2: "a postcondition could not be proved on this return path", on the
  ensures with Closed(g, R). Without step 3: the same error, on the last ensures. Without
  src in R: the same error, on the first ensures. Without work <= R <= g.Keys: "element
  might not be in domain" at g[u] in the step-2 invariant and in the body, and "this
  invariant could not be proved to be maintained by the loop" on the step-3 invariant.
*/

// BEGIN SPEC
method Reach(g: map<nat, set<nat>>, src: nat) returns (R: set<nat>)
  requires ValidGraph(g) && src in g
  ensures src in R && R <= g.Keys && Closed(g, R)
  ensures forall S :: src in S && Closed(g, S) ==> R <= S
{
  R := {src};
  var work := {src};
  while work != {}
    decreases |g.Keys| - |R|, |work|
// END SPEC
    invariant work <= R <= g.Keys
    invariant src in R
    invariant forall u :: u in R - work ==> g[u] <= R
    invariant forall S :: src in S && Closed(g, S) ==> R <= S
// BEGIN SPEC
  {
// END SPEC
    ghost var R0 := R;
    CardMono(R, g.Keys);   // WHY: the int measure must be >= 0 at the end of the pass
// BEGIN SPEC
    var u :| u in work;
    var nw := g[u] - R;
    R := R + g[u];
    work := work - {u} + nw;
// END SPEC
    if nw != {} { CardLt(R0, R); }   // WHY: the verifier does not reliably see |R| grow
// BEGIN SPEC
  }
}
// END SPEC

/* SKELETON · LeastClosedIsReachable
  The ensures is an iff for every v, so there are two directions; prove each for an arbitrary v
  in a forall statement (`forall v | P(v) ensures Q(v) { … }`).
  1. Reachable ==> in R. A path that starts in a closed set never leaves it. Prove PathStaysIn
     by induction on the path: the path without its last node is a path to the node before,
     and the recursive call on it is the induction hypothesis.                               R7
  2. For each v with Reachable(g, src, v), Reachable is an exists: pick a path with :| and
     call PathStaysIn on R.                                                                  R6
  3. In R ==> Reachable. The verifier knows nothing about R except the three hypotheses, and
     the third speaks about every closed set that contains src. Use it on the set of
     reachable nodes, S0 := set v | v in g && Reachable(g, src, v), a ghost variable. The
     hypothesis fires only on a set that the proof shows closed and containing src.      R8, W3
  4. src is in S0: the one-node path [src] is the witness.                                   R6
  5. S0 is closed: a path to u, extended by a successor w of u, is a path to w. Prove
     ReachStep (pick a path, assert the extended one), call it for every u in S0 and w in g[u]
     in a forall statement, then assert Closed(g, S0).                                   R6, W3
  Checkpoints. Without the PathStaysIn call in step 2: "possible violation of postcondition of
  forall statement", at the forall over v. PathStaysIn without its recursive call: "a
  postcondition could not be proved on this return path", on its ensures; the call without the
  guard |p| > 1: "index out of range" at p[|p| - 2]. Without the [src] witness (step 4), or
  without the final assert Closed(g, S0): "a postcondition could not be proved on this return
  path", on the ensures of LeastClosedIsReachable. Without the ReachStep call: "possible
  violation of postcondition of forall statement", at the forall over u, w. ReachStep without
  its assert: the postcondition error on its ensures, with a related location at the exists in
  Reachable.
*/

// BEGIN SPEC
lemma LeastClosedIsReachable(g: map<nat, set<nat>>, src: nat, R: set<nat>)
  requires ValidGraph(g) && src in g
  requires src in R && Closed(g, R)
  requires forall S :: src in S && Closed(g, S) ==> R <= S
  ensures forall v :: v in R <==> Reachable(g, src, v)
// END SPEC
{
  forall v | Reachable(g, src, v) ensures v in R {
    var p :| IsPath(g, p, src, v);
    PathStaysIn(g, R, p, src, v);
  }
  ghost var S0 := set v | v in g && Reachable(g, src, v);
  assert IsPath(g, [src], src, src);   // WHY: src in S0 needs a witness path
  forall u, w | u in S0 && u in g && w in g[u] ensures w in S0 {
    ReachStep(g, src, u, w);
  }
  assert Closed(g, S0);   // WHY: the hypothesis on R fires only on a set shown closed
}

// MILESTONE (optional: change or delete)
// A subset has at most as many elements.
lemma CardMono(A: set<nat>, B: set<nat>)
  requires A <= B
  ensures |A| <= |B|
{
  assert B == A + (B - A);
}

// MILESTONE (optional: change or delete)
// A proper subset (A <= B and A != B) has fewer elements.
lemma CardLt(A: set<nat>, B: set<nat>)
  requires A < B
  ensures |A| < |B|
{
  assert B == A + (B - A);
}

// MILESTONE (optional: change or delete)
// A path to u, extended by a successor w of u, is a path to w.
lemma ReachStep(g: map<nat, set<nat>>, a: nat, u: nat, w: nat)
  requires Reachable(g, a, u) && u in g && w in g[u]
  ensures Reachable(g, a, w)
{
  var p :| IsPath(g, p, a, u);
  assert IsPath(g, p + [w], a, w);
}

// MILESTONE (optional: change or delete)
// A path that starts in a closed set never leaves it.
lemma PathStaysIn(g: map<nat, set<nat>>, S: set<nat>, p: seq<nat>, a: nat, b: nat)
  requires IsPath(g, p, a, b) && a in S && Closed(g, S)
  ensures b in S
{
  if |p| > 1 {
    PathStaysIn(g, S, p[..|p| - 1], a, p[|p| - 2]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Reach has two separate jobs. Invariants from which the ensures follow once work is empty:
    which nodes do you know everything about (R4, R5, W2)? And the two halves of the frozen
    measure, bounded below and decreasing (R3, W1), each a cardinality fact (R1, R2).
    LeastClosedIsReachable has two directions. One is an induction along a path (R7); the other
    uses the hypothesis about every closed set on one well-chosen set (R8, W3).
H2. Reach: invariants for the bounds, src in R, "every node of R - work has its successors in
    R", and "R is inside every closed S that contains src". Body: snapshot R, CardMono(R, g.Keys)
    for the bound, CardLt(R0, R) when nw is not empty. Each cardinality milestone is one
    decomposition equation of B into A and B - A (R1).
    The lemma: the well-chosen set is the set of reachable nodes. It contains src (the path
    [src]) and is closed (ReachStep: extend a picked path by one node, R6). The other direction
    picks a path to v and calls PathStaysIn, which recurses on the path minus its last node.
H3. invariant work <= R <= g.Keys
    invariant src in R
    invariant forall u :: u in R - work ==> g[u] <= R
    invariant forall S :: src in S && Closed(g, S) ==> R <= S
    start of the body:  ghost var R0 := R;  CardMono(R, g.Keys);
    end of the body:    if nw != {} { CardLt(R0, R); }
    both cardinality milestones:  assert B == A + (B - A);
    the lemma:   ghost var S0 := set v | v in g && Reachable(g, src, v);
                 assert IsPath(g, [src], src, src);
                 forall u, w | u in S0 && u in g && w in g[u] ensures w in S0 { ReachStep(…); }
                 assert Closed(g, S0);
    ReachStep:   var p :| IsPath(g, p, a, u);  assert IsPath(g, p + [w], a, w);
    PathStaysIn: if |p| > 1 { PathStaysIn(g, S, p[..|p| - 1], a, p[|p| - 2]); }
*/
