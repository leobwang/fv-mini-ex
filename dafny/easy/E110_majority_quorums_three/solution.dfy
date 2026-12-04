// E110 | Two majorities of three meet | 3 min | set cardinality, lemma call, assign such that, majority quorums
// GOAL
//   A cluster has N = 3 nodes, the integers 0, 1, 2 (the subset type Node). A quorum is a set of
//   nodes; it is a majority when it holds more than half of them, 2 * |q| > N (|q| is the number
//   of elements of q), so at least 2 of the 3. Prove that any two majorities share a node, and
//   return one such node. SubsetCard (a subset is no larger than its superset) is given, proved.
//
// GUIDE
//   Entries R1–R3 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · QuorumsIntersect
  1. Two majorities have 2 + 2 = 4 members between them, but there are only N = 3 nodes. The
     verifier knows that q1 + q2 is a subset of the set of all nodes {0, 1, 2}, and it does not
     know that this makes |q1 + q2| <= 3. Call the given SubsetCard on those two sets.        R1
  2. The size identity |q1 + q2| + |q1 * q2| == |q1| + |q2| needs no step. With step 1 it gives
     |q1 * q2| >= 1: the intersection is not empty.                                        R2, W1
  3. Name a member of the intersection with `n :| …`: n is the out-parameter, so this one
     statement both picks the node and returns it.                                            R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path"
  twice (once per conjunct of ensures n in q1 && n in q2), and "out-parameter 'n', which is
  subject to definite-assignment rules, might be uninitialized at this return point". Step 1
  alone: the same three errors. Step 3 alone: "cannot establish the existence of LHS values that
  satisfy the such-that predicate". Step 1 on each quorum separately (SubsetCard(q1, {0, 1, 2})
  and the same for q2) instead of on the union: the same such-that error.
*/

// BEGIN SPEC
const N := 3
type Node = i: int | 0 <= i < N

ghost predicate IsMajority(q: set<Node>) { 2 * |q| > N }

lemma SubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
{
  if a != {} {
    var x :| x in a;
    SubsetCard(a - {x}, b - {x});
  }
}

lemma QuorumsIntersect(q1: set<Node>, q2: set<Node>) returns (n: Node)
  requires IsMajority(q1) && IsMajority(q2)
  ensures n in q1 && n in q2
// END SPEC
{
  // WHY: the verifier never counts the members of a set; this call is the only size bound.
  SubsetCard(q1 + q2, {0, 1, 2});
  n :| n in q1 && n in q2;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The verifier does not count: it does not know that a set of nodes has at most 3 members.
    Which given lemma turns "subset" into "no larger" (R1)?
H2. Bound the union q1 + q2 by the set of all nodes (R1); the sizes of union and intersection
    add up by themselves (R2, W1). Then pick the node with `:|` (R3).
H3. SubsetCard(q1 + q2, {0, 1, 2});  then  n :| n in q1 && n in q2;
*/
