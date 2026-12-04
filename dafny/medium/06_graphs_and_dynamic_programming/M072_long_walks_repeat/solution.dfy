// M072 | Long walks repeat a vertex | 12-18 min | walks, pigeonhole, set cardinality, recursive set function, induction on a bound, proof by contradiction, {:induction false}
// GOAL
//   g is a directed graph given by adjacency lists: its vertices are 0 .. n - 1 with n = |g|, and
//   g[u] lists the successors of u. A walk p (IsWalk) is a nonempty sequence of vertices in which
//   each vertex is a successor of the one before it. Prove LongWalkRepeats, the pigeonhole
//   principle on walks: a walk with more than n vertices visits some vertex twice, at positions
//   i < j, and the segment p[i..j + 1] (positions i to j, both included) is itself a walk, a cycle
//   that starts and ends at that vertex. LongWalkRepeats carries {:induction false}, which turns
//   off Dafny's automatic induction on it (it would not find this proof either); helper lemmas
//   you write keep it. Its decreases |p| is the topic's convention for frozen lemmas: the
//   intended proof never calls LongWalkRepeats itself, so it plays no part.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · LongWalkRepeats
  The plan: count. If no vertex repeated, p would have |p| different values, all below |g|,
  and |p| > |g|. Three helper lemmas about the SET of values of p turn that into sizes.
  1. Write a ghost function Elems(p): set<nat>, the set of the values of p, peeling off the
     last element as the guide's Sources (R1) does. Write also ghost predicate Distinct(p): no
     two positions i < j of p hold equal values (steps 3 and 5 use it).                       R1
  2. Lemma: every member of Elems(p) occurs in p (x in p). An induction on the prefix; your
     lemma keeps Dafny's automatic induction, which proves this one with an empty body (R1's
     R1_auto probe).                                                                         R1
  3. Lemma: if Distinct(p), |Elems(p)| == |p|. Induction on the prefix (automatic
     induction supplies that call; writing it does no harm). The last value is new, by step
     2's lemma on the prefix, so adding it grows the set by one.                          R2, W1
  4. Lemma: a set of naturals that are all below n has at most n members. Induction on n,
     removing one end value; automatic induction does not find this one.                 R3, W2
  5. LongWalkRepeats, by contradiction: split on "no value repeats in p" (your Distinct(p)
     from step 1). In that branch, steps 2–4 give |p| == |Elems(p)| <= |g| < |p|, so it cannot
     happen.                                                                                  R4
     After the split, the verifier knows some p[i] == p[j] with i < j, and the segment
     p[i..j + 1] is a walk by itself: no `var i, j :|` and no assert are needed.              R5
  Checkpoints, with the lemmas stated as in HINTS H3. In LongWalkRepeats: without the step-3
  call, or without the step-4 call, one error, "a postcondition could not be proved on this
  return path", on the ensures. Without the step-2 call: "a precondition for this call could
  not be proved" at the step-4 call, pointing at its requires (every member below n). The calls
  outside the split: "a precondition for this call could not be proved" at the step-3 call,
  pointing at Distinct. In step 4's lemma, without its recursive call: "a postcondition could
  not be proved" on |S| <= n; the call on n instead of n - 1 adds "cannot prove termination;
  try supplying a decreases clause". In step 3's lemma, without the step-2 call on the prefix:
  "a postcondition could not be proved" on |Elems(p)| == |p|.
*/

// BEGIN SPEC
ghost predicate IsWalk(g: seq<seq<nat>>, p: seq<nat>) {
  |p| >= 1 && (forall i :: 0 <= i < |p| ==> p[i] < |g|) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in g[p[i]])
}

lemma {:induction false} LongWalkRepeats(g: seq<seq<nat>>, p: seq<nat>)
  requires IsWalk(g, p) && |p| > |g|
  ensures exists i, j :: 0 <= i < j < |p| && p[i] == p[j] && IsWalk(g, p[i..j + 1])
  decreases |p|
// END SPEC
{
  if Distinct(p) {
    ElemsIn(p);
    DistinctCard(p);
    CardBelow(Elems(p), |g|); // WHY: now |p| == |Elems(p)| <= |g| < |p|: this branch is impossible
  }
  // WHY: no `var i, j :|` needed: !Distinct(p) is the repeat, and IsWalk carries to the segment
}

ghost predicate Distinct(p: seq<nat>) {
  forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j]
}

ghost function Elems(p: seq<nat>): set<nat> {
  if |p| == 0 then {} else Elems(p[..|p| - 1]) + {p[|p| - 1]}
}

lemma ElemsIn(p: seq<nat>)
  ensures forall x :: x in Elems(p) ==> x in p
{
  // WHY: empty: Dafny's automatic induction proves it (a lemma without {:induction false})
}

lemma DistinctCard(p: seq<nat>)
  requires Distinct(p)
  ensures |Elems(p)| == |p|
{
  if |p| > 0 {
    DistinctCard(p[..|p| - 1]);
    ElemsIn(p[..|p| - 1]);
  }
}

lemma CardBelow(S: set<nat>, n: nat)
  requires forall x :: x in S ==> x < n
  ensures |S| <= n
{
  if n > 0 {
    CardBelow(S - {n - 1}, n - 1);  // WHY: automatic induction does not invent S - {n - 1}
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not look for the repeat: count. A sequence with no repeated value has as many different
    values as positions (W1), and values below |g| number at most |g| (W2). The repeat comes
    from a contradiction (R4).
H2. Elems(p) = Elems(p[..|p| - 1]) + {p[|p| - 1]} (R1). Three lemmas: members of Elems(p) occur
    in p; no repeats ==> |Elems(p)| == |p| (W1); all members below n ==> |S| <= n (R3, W2). In
    LongWalkRepeats: `if Distinct(p) { … }` with the three calls, and nothing after it (R4, R5).
H3. ghost predicate Distinct(p: seq<nat>) { forall i, j :: 0 <= i < j < |p| ==> p[i] != p[j] }
    lemma ElemsIn(p: seq<nat>) ensures forall x :: x in Elems(p) ==> x in p
    lemma DistinctCard(p: seq<nat>) requires Distinct(p) ensures |Elems(p)| == |p|
      (its step: ElemsIn(p[..|p| - 1]);)
    lemma CardBelow(S: set<nat>, n: nat) requires forall x :: x in S ==> x < n ensures |S| <= n
      (its step: if n > 0 { CardBelow(S - {n - 1}, n - 1); })
*/
