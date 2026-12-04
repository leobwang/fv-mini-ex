// M074 | Critical path in a task DAG | 15-20 min | DAG, DP in topological order, ghost witness table, {:trigger}, exists by a named witness, chain induction (E093's walk induction), forall statement
// GOAL
//   A project has tasks 0..n-1. M is an n-by-n boolean matrix (SquareB(M): every row has n
//   entries); M[u][v] means task u must finish before task v starts. The tasks are numbered in
//   topological order: M[u][v] implies u < v, so the graph has no cycle (a DAG). dur[u] is how
//   long task u takes. A chain p is a nonempty sequence of tasks, each one required before the
//   next (IsChain). Before(dur, p) is the total duration of every task of p except the last: the
//   time the chain needs before its last task can start. Achieved(M, dur, v, t): some chain
//   ending at v has Before equal to t. Return es, where es[v] is the earliest start of task v:
//   the largest Before over all chains ending at v. The spec says both halves: es[v] is achieved
//   by a chain, and no chain needs more. The spec asks only for es; the rest of the critical
//   path method follows from it: the project takes the largest es[v] + dur[v], and a critical
//   path is a chain p ending at such a v with Before(dur, p) + dur[v] equal to it.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment: toggle its step and see the error
//   it fixes, or (R1 and R3, which have no step) uncomment its probes.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · EarliestStart
  1. Start es empty, and a ghost table P empty: P[x] will be a chain that achieves es[x].      R1
  2. Outer loop for v := 0 to |M|: compute es[v], then append it to es and its chain to P.
     Every task u required before v has u < v, so es[u] is already final.                     R1
  3. Outer invariants:
       the lengths: |es| == v and |P| == v;
       the witness table: for every x < v, P[x] is a chain ending at x whose Before is es[x];
       every edge into a finished task is respected: for u < x < v with M[u][x],
       es[u] + dur[u] <= es[x] (W1's second invariant has this shape).                       W1
     Give the witness table {:trigger P[x]} and the edge fact {:trigger M[u][x]}: the verifier
     then uses each only at terms P[…] or M[…][…] of the proof (the ones you write, and the
     ones it creates by unfolding IsChain). With Dafny's own triggers the two feed each other
     without end.                                                                             R4
  4. Inner loop for u := 0 to v: a running best (start 0) and its ghost chain p (start [v],
     the chain of v alone, whose Before is 0). If M[u][v] and es[u] + dur[u] beats best, take
     best := es[u] + dur[u] and p := P[u] + [v]. Invariants: p is a chain ending at v whose
     Before is best; every y < u with M[y][v] has es[y] + dur[y] <= best.                     R2
     Before(dur, P[u] + [v]) unfolds by itself: no extensionality assert is needed (R3). The
     inner loop assigns neither es nor P, so the outer invariants hold inside it as they are
     (W1's probe).                                                                      R3, W1
  5. After the outer loop, Achieved for every v: a forall statement over v whose body names
     the witness, assert IsChain(M, P[v]);                                                     R4
  6. The upper bound: a helper lemma, by induction on the chain (drop its last task, as E093):
     if every edge u -> x has es[u] + dur[u] <= es[x], then every chain p has
     Before(dur, p) <= es[p[|p| - 1]]. Then a forall statement calls it for every chain p.  R5, R6
  Checkpoints. Steps 1–4 alone: two errors, "a postcondition could not be proved on this
  return path", on the Achieved ensures and on the upper-bound ensures; step 5 removes the
  first, step 6 the second. Without either trigger of step 3 (neither one written):
  "Verification out of resource (EarliestStart)", located at the method's declaration line, not
  at a clause. Without only the edge trigger {:trigger M[u][x]}: the same while step 6 is
  missing; the finished method verifies. Without only the witness trigger {:trigger P[x]}: the
  same while step 5 or step 6 is missing, and the finished method passes ./check (10M resource
  units) but runs out of resource at the 5M limit of ./check --solutions (it needs about 6.5M),
  so write both. With step 5's body empty: "possible violation of postcondition
  of forall statement". Without the inner invariant about every y < u: "this invariant could
  not be proved to be maintained by the loop" on the edge invariant. Without the edge
  invariant: "a precondition for this call could not be proved" at the lemma call of step 6, on
  its edge requires (stated over all u, x < |M|, as in H3). The lemma's own call outside
  `if |p| > 1`: "a precondition for this call could not be proved" (the prefix of a one-task
  chain is empty).
*/

// BEGIN SPEC
ghost predicate SquareB(M: seq<seq<bool>>) {
  forall u :: 0 <= u < |M| ==> |M[u]| == |M|
}

ghost predicate IsChain(M: seq<seq<bool>>, p: seq<nat>)
  requires SquareB(M)
{
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |M|) &&
  (forall i :: 0 <= i < |p| - 1 ==> M[p[i]][p[i + 1]])
}

ghost function Before(dur: seq<nat>, p: seq<nat>): nat
  requires forall i :: 0 <= i < |p| ==> p[i] < |dur|
{
  if |p| <= 1 then 0 else Before(dur, p[..|p| - 1]) + dur[p[|p| - 2]]
}

ghost predicate Achieved(M: seq<seq<bool>>, dur: seq<nat>, v: nat, t: nat)
  requires SquareB(M) && |dur| == |M|
{
  exists p :: IsChain(M, p) && p[|p| - 1] == v && Before(dur, p) == t
}

method EarliestStart(M: seq<seq<bool>>, dur: seq<nat>) returns (es: seq<nat>)
  requires SquareB(M) && |dur| == |M|
  requires forall u, v :: 0 <= u < |M| && 0 <= v < |M| && M[u][v] ==> u < v
  ensures |es| == |M|
  ensures forall v :: 0 <= v < |M| ==> Achieved(M, dur, v, es[v])
  ensures forall p :: IsChain(M, p) ==> Before(dur, p) <= es[p[|p| - 1]]
// END SPEC
{
  es := [];
  ghost var P: seq<seq<nat>> := [];
  for v := 0 to |M|
    invariant |es| == v && |P| == v
    // WHY: the triggers stop a matching loop: by default the witness fact fires at every es[x],
    // each chain it unfolds names edges, and the edge fact turns those into new es entries
    invariant forall x {:trigger P[x]} :: 0 <= x < v ==>
      IsChain(M, P[x]) && P[x][|P[x]| - 1] == x && Before(dur, P[x]) == es[x]
    invariant forall u, x {:trigger M[u][x]} :: 0 <= u < x < v && M[u][x] ==> es[u] + dur[u] <= es[x]
  {
    var best := 0;
    ghost var p: seq<nat> := [v];  // WHY: a chain is nonempty: [v] alone, Before 0
    for u := 0 to v
      invariant IsChain(M, p) && p[|p| - 1] == v && Before(dur, p) == best
      invariant forall y :: 0 <= y < u && M[y][v] ==> es[y] + dur[y] <= best
    {
      if M[u][v] && es[u] + dur[u] > best {
        best := es[u] + dur[u];
        p := P[u] + [v];
      }
    }
    es := es + [best];
    P := P + [p];
  }
  forall v | 0 <= v < |M|
    ensures Achieved(M, dur, v, es[v])
  {
    assert IsChain(M, P[v]);  // WHY: names the witness P[v], so the triggered invariant fires
  }
  forall p | IsChain(M, p) {
    Upper(M, dur, es, p);
  }
}

lemma {:induction false} Upper(M: seq<seq<bool>>, dur: seq<nat>, es: seq<nat>, p: seq<nat>)
  requires SquareB(M) && |dur| == |M| && |es| == |M|
  requires forall u, x :: 0 <= u < |M| && 0 <= x < |M| && M[u][x] ==> es[u] + dur[u] <= es[x]
  requires IsChain(M, p)
  ensures Before(dur, p) <= es[p[|p| - 1]]
  decreases |p|
{
  if |p| > 1 { Upper(M, dur, es, p[..|p| - 1]); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compute es in task order: es[v] is the best es[u] + dur[u] over the tasks u required before
    v (all < v, so already done), or 0 if there are none. For every finished task keep a ghost
    chain that achieves its value (R1, R2, W1).
H2. Outer invariants: the lengths, the witness table, and "every edge into a finished task is
    respected", with the triggers {:trigger P[x]} and {:trigger M[u][x]} (R4). Inner: best with its chain p (R2), and best beats every
    predecessor y < u. After the loop: a forall statement naming P[v] (R4), and a helper lemma
    by chain induction (E093's walk induction: drop the last task) for the upper bound, called
    in a forall statement (R5, R6).
H3. outer:  invariant forall x {:trigger P[x]} :: 0 <= x < v ==>
              IsChain(M, P[x]) && P[x][|P[x]| - 1] == x && Before(dur, P[x]) == es[x]
            invariant forall u, x {:trigger M[u][x]} :: 0 <= u < x < v && M[u][x] ==>
              es[u] + dur[u] <= es[x]
    inner:  invariant IsChain(M, p) && p[|p| - 1] == v && Before(dur, p) == best
            invariant forall y :: 0 <= y < u && M[y][v] ==> es[y] + dur[y] <= best
    lemma {:induction false} Upper(M: seq<seq<bool>>, dur: seq<nat>, es: seq<nat>, p: seq<nat>)
      requires SquareB(M) && |dur| == |M| && |es| == |M|
      requires forall u, x :: 0 <= u < |M| && 0 <= x < |M| && M[u][x] ==> es[u] + dur[u] <= es[x]
      requires IsChain(M, p)
      ensures Before(dur, p) <= es[p[|p| - 1]]
      decreases |p|
    { if |p| > 1 { Upper(M, dur, es, p[..|p| - 1]); } }
*/
