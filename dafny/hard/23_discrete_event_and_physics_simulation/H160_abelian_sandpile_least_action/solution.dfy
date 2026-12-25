// H160 | The Abelian sandpile: every stabilization topples the same sites equally often | 45-90 min | induction over a log, closed form of a replay, least action, trigger terms, forall statement, sequence equality, proof by contradiction, milestones, sandpile [R66]
// GOAL
//   A sandpile on a path of n sites, 0 to n - 1: h[v] is the number of grains on site v, so
//   n = |h|. A site with 2 or more grains may topple: it gives one grain to each neighbour
//   (Topple). Beyond both ends lies a sink: a grain sent there is gone. A configuration is Stable
//   when no site can topple. A log A lists the sites that toppled, in order; Run(h, A) is the
//   configuration after A, and Legal(h, A) says that every site in A had at least 2 grains when it
//   toppled. Count(A, v) is the number of times that site v occurs in A. The entries of h are any
//   integers: the proof never needs h[v] >= 0, so no such hypothesis is missing.
//   When several sites can topple, any of them may go first, so there are many ways to stabilize h,
//   that is, to topple legally until the configuration is stable. Prove Abelian: they all end in
//   the same configuration, and in all of them each site topples the same number of times. (The
//   name says that the order does not matter, as in an Abelian group, where a + b == b + a.)
//   The proof idea is the principle of least action: in a legal log, no site topples more often
//   than in any log that ends in a stable configuration. That some legal log does end in a stable
//   configuration is a different theorem (M281, for h[v] >= 0), and is not needed here.
//   The three MILESTONES are lemmas on the way: change them or delete them. They carry
//   {:induction false}, so the recursive call that you write is the induction (without it Dafny
//   proves LegalInRange by itself).
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Abelian and each MILESTONE below have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Site v gives away two grains, one to each neighbour. A neighbour outside 0..|h|-1 is a sink.
function Topple(h: seq<int>, v: int): seq<int>
  requires 0 <= v < |h|
  ensures |Topple(h, v)| == |h|
{
  var h1 := h[v := h[v] - 2];
  var h2 := if v > 0 then h1[v - 1 := h1[v - 1] + 1] else h1;
  if v + 1 < |h| then h2[v + 1 := h2[v + 1] + 1] else h2
}

// The configuration after toppling the sites of A in order, A[0] first (an entry that is no site
// does nothing).
ghost function Run(h: seq<int>, A: seq<int>): seq<int>
{
  if A == [] then h
  else
    var g := Run(h, A[..|A| - 1]);
    var v := A[|A| - 1];
    if 0 <= v < |g| then Topple(g, v) else g
}

// Every toppling in A happened at a site that held at least 2 grains at that moment.
ghost predicate Legal(h: seq<int>, A: seq<int>)
{
  A == [] ||
  (var g := Run(h, A[..|A| - 1]);
   var v := A[|A| - 1];
   Legal(h, A[..|A| - 1]) && 0 <= v < |g| && g[v] >= 2)
}

ghost predicate Stable(h: seq<int>) { forall v :: 0 <= v < |h| ==> h[v] < 2 }

// How many times site v toppled in A.
ghost function Count(A: seq<int>, v: int): nat
{
  if A == [] then 0 else Count(A[..|A| - 1], v) + (if A[|A| - 1] == v then 1 else 0)
}
// END SPEC

// Given: every entry of A is one of the n sites. The milestones use it.
ghost predicate InRange(n: nat, A: seq<int>) { forall i :: 0 <= i < |A| ==> 0 <= A[i] < n }

/* SKELETON · LegalInRange
  1. Induction on A: if A is not empty, call the lemma on A without its last entry.             R1
     Nothing else to write. Legal's body speaks about the last entry only, and says that the rest
     is legal; the call covers the rest, and the length.
  Checkpoints. The empty body (the stub): two errors in this lemma, both "a postcondition could
  not be proved on this return path", one for InRange and one for the length. (The whole file
  has seven as given: five more in the lemmas below.)
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// MILESTONE (optional: change or delete)
// A legal log lists only sites, and toppling does not change the number of sites.
lemma {:induction false} LegalInRange(h: seq<int>, A: seq<int>)
  requires Legal(h, A)
  ensures InRange(|h|, A) && |Run(h, A)| == |h|
{
  if A != [] {
    LegalInRange(h, A[..|A| - 1]);
  }
}

/* SKELETON · ClosedForm
  1. The same induction. The last toppling, at site u, changes three entries of the configuration
     and one count, Count(.., u); the equation at v contains the counts of v - 1, v and v + 1.
     The verifier goes through the cases by itself.                                         R1, R2
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on this
  return path", one for the length and one for the equation. The call on A[1..], without the first
  entry, instead of the last: the same two errors.
  Without the requires, the finished body fails too: one error, the same message, for
  the equation. The entry -1 is no site, so Run ignores it, but it would count as a toppling of
  site 0's neighbour.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// MILESTONE (optional: change or delete)
// The configuration depends only on how often each site toppled: it gets one grain per toppling of
// a neighbour, and loses two per toppling of its own.
lemma {:induction false} ClosedForm(h: seq<int>, A: seq<int>)
  requires InRange(|h|, A)
  ensures |Run(h, A)| == |h|
  ensures forall v :: 0 <= v < |h| ==>
    Run(h, A)[v] == h[v] + Count(A, v - 1) + Count(A, v + 1) - 2 * Count(A, v)
{
  if A != [] {
    ClosedForm(h, A[..|A| - 1]);
  }
}

/* SKELETON · LeastAction
  B may be any log of sites that ends stable. It does not have to be legal.
  1. Induction on A alone; B stays whole. The empty log needs nothing: a Count is a nat, so 0 is at
     most any other. Otherwise look at the last toppling of A, at a site v.                  R1, W1
  2. The last toppling changes one count. So the claim can break in one case only: find it.      R4
  3. Refute that case. What you know about v is in grains: Legal speaks about the moment before the
     last toppling, Stable about the end of B. Step 1 speaks about counts. Translate; the lemma
     that does it has a requires, and another milestone supplies it.                         R2, W1
  4. Then every fact is there, and the verifier still does not see the contradiction. R3 says why,
     and what to write.                                                                          R3
  Checkpoints. The message is "a postcondition could not be proved on this return path" unless
  another one is quoted. All are for the solution with one change. The empty body, or a
  body with the recursive call alone: one error. Without the recursive call: three errors, one of
  that kind and "assertion might not hold" at both asserts of step 4. Without LegalInRange: one
  error, "a precondition for this call could not be proved", at the call that needs it.
  Without either translation of step 3, or without either assert of step 4: one error. The solution
  ends step 4 with assert false; and there the error is "assertion might not hold", at that line. It
  is the postcondition message if you leave that line out; the proof does not need it.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// MILESTONE (optional: change or delete)
// Least action: a legal log topples no site more often than a log that ends stable.
lemma {:induction false} LeastAction(h: seq<int>, A: seq<int>, B: seq<int>)
  requires Legal(h, A)
  requires InRange(|h|, B) && Stable(Run(h, B))
  ensures forall v :: Count(A, v) <= Count(B, v)
{
  if A != [] {
    var A' := A[..|A| - 1];
    var v := A[|A| - 1];
    LeastAction(h, A', B);
    LegalInRange(h, A');
    ClosedForm(h, A');
    ClosedForm(h, B);
    if Count(A', v) == Count(B, v) {
      // WHY: ClosedForm's forall is used at v only when both neighbours' counts are mentioned.
      assert Count(A', v - 1) <= Count(B, v - 1);
      assert Count(A', v + 1) <= Count(B, v + 1);
      assert false;  // v has >= 2 grains after A', so also after B, which is stable
    }
  }
}

/* SKELETON · Abelian
  1. The counts: each log is legal and each ends stable, so LeastAction applies both ways.       W2
     It wants to know that the second log lists only sites: LegalInRange, once per log.
  2. The configurations: ClosedForm writes both with their counts, and the counts are equal.     R2
  3. Two sequences are equal when their lengths and all their entries are. A forall statement over
     the sites, with the equality of the two entries as its ensures. In its body, mention the
     counts of both neighbours, as in LeastAction.                                           R5, R3
  Checkpoints. The stub as given (empty bodies): seven errors, all "a postcondition could not be
  proved on this return path": LegalInRange 2, ClosedForm 2, LeastAction 1, Abelian 2. The rest are
  for the solution with one change. An empty Abelian: two errors, the same
  message, one per ensures. Without one of the LegalInRange calls: one error, "a precondition for
  this call could not be proved", at the LeastAction call that has this log second. Without one of
  the LeastAction calls: four errors, the first message for the counts, "possible violation of
  postcondition of forall statement", and "assertion might not hold" at both asserts. Without one
  of the ClosedForm calls, or one of the two asserts: one error, the forall statement one. Without
  the forall statement: one error, the first message, for the configurations.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Abelian(h: seq<int>, A: seq<int>, B: seq<int>)
  requires Legal(h, A) && Stable(Run(h, A))
  requires Legal(h, B) && Stable(Run(h, B))
  ensures Run(h, A) == Run(h, B)
  ensures forall v :: Count(A, v) == Count(B, v)
// END SPEC
{
  LegalInRange(h, A);
  LegalInRange(h, B);
  LeastAction(h, A, B);
  LeastAction(h, B, A);
  ClosedForm(h, A);
  ClosedForm(h, B);
  forall v | 0 <= v < |h|
    ensures Run(h, A)[v] == Run(h, B)[v]
  {
    assert Count(A, v - 1) == Count(B, v - 1);
    assert Count(A, v + 1) == Count(B, v + 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Forget the configurations and count topplings. The first two milestones are one recursive call
    each, on A[..|A| - 1] (R1). For LeastAction, follow the last toppling of A, at v, and call the
    log before it A'. What if v had already toppled as often in A' as in all of B (R4)? Compare the
    grains on v after A' and after B.
H2. LeastAction is W1 with one more step, because "may topple" is about grains, not about counts:
    ClosedForm translates, for A' and for B (R2). Then the counts of v - 1 and v + 1 have to be
    mentioned (R3). Abelian: LeastAction(h, A, B) and LeastAction(h, B, A) give the counts (W2);
    ClosedForm for both logs and a forall statement over the sites give the configurations (R5).
H3. In LeastAction, for A != [], with A' := A[..|A| - 1] and v := A[|A| - 1]: call
    LeastAction(h, A', B), LegalInRange(h, A'), and ClosedForm for A' and for B; then
      assert Count(A', v - 1) <= Count(B, v - 1);   and the same for v + 1.
    In Abelian, after the six calls:
      forall v | 0 <= v < |h| ensures Run(h, A)[v] == Run(h, B)[v] { … }
    with the same two asserts in its body, == for <= and A for A'.
*/
