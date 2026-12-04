// E094 | Weight of an extended walk | 2-3 min | seq induction, {:induction false}, extensionality, weighted walks
// GOAL
//   Prove WeightSnoc: appending a vertex v to a walk p adds the weight of its last edge,
//   Weight(W, p + [v]) == Weight(W, p) + W[p[|p| - 1]][v]. The graph is a complete digraph on the
//   vertices 0 .. n-1 (n = |W|) with W[u][v] >= 0 the weight of the edge u -> v; Square(W) says
//   W is an n-by-n matrix. A walk is a nonempty sequence of vertices, and Weight(W, p) sums its
//   |p| - 1 edge weights from the FRONT. WeightSnoc carries {:induction false}, which turns off
//   Dafny's automatic induction: without it, Dafny would supply the induction hypothesis itself.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · WeightSnoc
  1. Induction on p, the argument Weight peels from the front: split on |p| >= 2. The base
     case |p| == 1 (the walk p + [v] is the single edge p[0] -> v) needs no step.           R1
  2. |p| >= 2: Weight(W, p + [v]) unfolds by itself to its first edge plus
     Weight(W, (p + [v])[1..]). Rewrite that tail as "the tail of p, then v" with one
     extensionality assert (as in R2, W1).                                                    R2
  3. Then the induction hypothesis: call WeightSnoc on the shorter walk p[1..].               R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Without the step 2 assert, or without the step 3 call: the same
  error, on the `if |p| >= 2` branch. The step 3 call outside the if: "a precondition for this
  call could not be proved", on requires |p| >= 1 (p[1..] is empty when |p| == 1).
*/

// BEGIN SPEC
ghost predicate Square(W: seq<seq<nat>>) {
  forall i :: 0 <= i < |W| ==> |W[i]| == |W|
}

ghost function Weight(W: seq<seq<nat>>, p: seq<nat>): nat
  requires Square(W)
  requires forall i :: 0 <= i < |p| ==> p[i] < |W|
{
  if |p| <= 1 then 0 else W[p[0]][p[1]] + Weight(W, p[1..])
}

lemma {:induction false} WeightSnoc(W: seq<seq<nat>>, p: seq<nat>, v: nat)
  requires Square(W)
  requires |p| >= 1 && v < |W|
  requires forall i :: 0 <= i < |p| ==> p[i] < |W|
  ensures Weight(W, p + [v]) == Weight(W, p) + W[p[|p| - 1]][v]
// END SPEC
{
  if |p| >= 2 {
    assert (p + [v])[1..] == p[1..] + [v];
    WeightSnoc(W, p[1..], v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Weight peels the FIRST edge, but v is added at the END. Induct on p (R1); the only gap is
    that the verifier does not see what the tail of p + [v] is (R2).
H2. if |p| >= 2: one extensionality assert about (p + [v])[1..] (R2), then the recursive call
    on p[1..] (R1). Nothing in the else branch. W1 is the same shape on another function.
H3. Inside if |p| >= 2 { … }:  assert (p + [v])[1..] == p[1..] + [v];  then call the lemma on
    p[1..] with the same W and v.
*/
