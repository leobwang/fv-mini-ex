// M135 | Quorums intersect for any n | 10-15 min | set cardinality, induction on n, {:induction false}, helper lemma, disjoint union, lemma call, flexible quorums [R42]
// GOAL
//   A cluster has n nodes, the integers 0 .. n - 1, for any n (E110 fixed n = 3). Range(n) is
//   that set of ids, built recursively: Range(n) = Range(n - 1) + {n - 1}. A quorum is a set of
//   ids inside Range(n); |q| is its number of members and q1 * q2 the members two quorums share.
//   Prove: |Range(n)| == n (RangeCard); a subset is no larger than its superset (SubsetCard); and
//   two quorums whose sizes add up to more than n share a node (QuorumsIntersect, the
//   flexible-quorum rule: a small write quorum and a large read quorum still meet). The corollary
//   for two majorities, 2 * |q| > n (MajoritiesIntersect), is given, proved from QuorumsIntersect.
//   RangeCard carries {:induction false}: Dafny does no induction for it by itself, so its
//   induction hypothesis comes from a recursive call you write.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · RangeCard
  1. Induction on n. For n > 0, call RangeCard(n - 1): |Range(n - 1)| == n - 1 is now known. R1
  2. Range(n) is Range(n - 1) + {n - 1}, and adding an element grows a set by one only when it
     is new. Is n - 1 already in Range(n - 1)? The verifier cannot tell, even by assert.     R2
  3. So write a helper lemma outside the spec regions: every member of Range(m) lies in
     0 .. m - 1. Give it no attribute: Dafny proves it by induction by itself, with an empty
     body. Call it at n - 1 next to the recursive call. (A helper that also states the size
     verifies the same way and does step 1's induction for you: valid, but it skips R1.)  R1, W1
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" (one
  error), related location |Range(n)| == n. Step 1 without step 3's call, or the call without
  step 1: the same error, reported at the `if n > 0 {` line. `assert n - 1 !in Range(n - 1);`
  in place of the helper call: "assertion might not hold" at that assert (one error).
*/

// BEGIN SPEC
ghost function Range(n: nat): set<int>
{
  if n == 0 then {} else Range(n - 1) + {n - 1}
}

lemma {:induction false} RangeCard(n: nat)
  ensures |Range(n)| == n
// END SPEC
{
  if n > 0 {
    RangeCard(n - 1);
    // WHY: the recursive call alone fails: Range(n) == Range(n - 1) + {n - 1} has n members only
    // if n - 1 is not already in Range(n - 1), and that needs its own induction (the helper).
    RangeBound(n - 1);
  }
}

// Helper: Dafny proves it by automatic induction (no attribute), so the body stays empty.
lemma RangeBound(m: nat)
  ensures forall x :: x in Range(m) ==> 0 <= x < m
{
}

/* SKELETON · SubsetCard
  1. b falls into two disjoint parts, and a is one of them. The verifier knows the size of a
     disjoint union by itself, so one set equation (proved member by member) is the proof.  R3
     (E110's proof, an induction that removes one member of a from both sets, also works.)
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" (one
  error), related location |a| <= |b|.
*/

// BEGIN SPEC
lemma SubsetCard<T>(a: set<T>, b: set<T>)
  requires a <= b
  ensures |a| <= |b|
// END SPEC
{
  // WHY: b is the disjoint union of a and b - a; the verifier knows that union's size by itself.
  assert b == a + (b - a);
}

/* SKELETON · QuorumsIntersect
  1. The union q1 + q2 lies inside Range(n), so it has at most n members. Two lemma calls give
     that: SubsetCard on the union (not on each quorum; it does W2's split for you), and
     RangeCard for |Range(n)|.                                                               W2
  2. Nothing else: |q1 + q2| + |q1 * q2| == |q1| + |q2| is known by itself, so the shared part
     has at least |q1| + |q2| - n >= 1 members.                                               W2
  Checkpoints. The empty body, either call alone, or SubsetCard on q1 and on q2 separately:
  "a postcondition could not be proved on this return path" (one error), related location
  q1 * q2 != {}.
*/

// BEGIN SPEC
lemma QuorumsIntersect(n: nat, q1: set<int>, q2: set<int>)
  requires q1 <= Range(n) && q2 <= Range(n)
  requires |q1| + |q2| > n
  ensures q1 * q2 != {}
// END SPEC
{
  // WHY: bound the union, not each quorum: |q1| <= n and |q2| <= n say nothing about the overlap.
  SubsetCard(q1 + q2, Range(n));
  RangeCard(n);
}

// BEGIN SPEC
ghost predicate IsMajority(n: nat, q: set<int>) { 2 * |q| > n }

// Given, proved: two majorities have sizes adding up to more than n.
lemma MajoritiesIntersect(n: nat, q1: set<int>, q2: set<int>)
  requires q1 <= Range(n) && q2 <= Range(n)
  requires IsMajority(n, q1) && IsMajority(n, q2)
  ensures q1 * q2 != {}
{
  QuorumsIntersect(n, q1, q2);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RangeCard is W1 on Range instead of Odds: the recursive call alone is not enough, because
    the verifier cannot see that n - 1 is a new member (R2). The other two lemmas need no
    induction: a set equation (R3) and two lemma calls (W2).
H2. Helper for RangeCard: every member of Range(m) is in 0 .. m - 1 (empty body, automatic
    induction). SubsetCard: b is a plus what b has beyond a (R3). QuorumsIntersect: bound the
    union, as in W2.
H3. lemma RangeBound(m: nat) ensures forall x :: x in Range(m) ==> 0 <= x < m { }
    RangeCard:  if n > 0 { RangeCard(n - 1); RangeBound(n - 1); }
    SubsetCard: assert b == a + (b - a);
    QuorumsIntersect: SubsetCard(q1 + q2, Range(n)); RangeCard(n);
*/
