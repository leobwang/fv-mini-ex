// M281 | Sandpile toppling terminates: a concave potential | 15-20 min | ghost potential as a loop measure, decreases on a loop, assign-such-that, weighted-sum update lemma, boundary cases, generalizing a lemma, toppling log, sandpile [R66]
// GOAL
//   A sandpile on a path of n sites, 0 to n - 1: h[v] is the number of grains on site v, so
//   n = |h|. A site with 2 or more grains may topple: it gives one grain to each neighbour
//   (Topple). Beyond both ends lies a sink: a grain sent there is gone. A configuration is Stable
//   when no site can topple. A log A lists the sites that toppled, in order; Run(h, A) is the
//   configuration after A, and Legal(h, A) says that every site in A had 2 grains when it toppled.
//   Topplings trigger topplings, so why does this ever stop? The number of grains does not show
//   it: away from the ends it stays the same. A potential does, a number attached to the
//   configuration that every toppling lowers. Here it is Phi(h), the sum of W(n, i) * h[i], with
//   the weight W(n, i) = (i + 1) * (n - i). W is concave: W(n, i - 1) + W(n, i + 1) is
//   2 * W(n, i) - 2. It is 0 at both sinks, i = -1 and i = n.
//   Prove TopplePhi (a toppling lowers Phi by exactly 2) and PhiNonNeg (Phi >= 0 when no site
//   holds a negative number, NonNeg). Then implement Stabilize: topple until the configuration is
//   stable, and return it with the log A of at most Phi(h0) / 2 topplings.
//   PhiUpd (what changing one site does to Phi) is given, with its proof.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas and the method below each have a SKELETON: the order in which those entries
//   are used.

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

ghost predicate NonNeg(h: seq<int>) { forall v :: 0 <= v < |h| ==> h[v] >= 0 }

// The weight of site i on a path of n sites. It is 0 at the two sinks, i == -1 and i == n.
ghost function W(n: int, i: int): int { (i + 1) * (n - i) }

// The weighted number of grains on the first k sites, and on all sites (the potential).
ghost function PhiTo(h: seq<int>, k: nat): int
  requires k <= |h|
{
  if k == 0 then 0 else PhiTo(h, k - 1) + W(|h|, k - 1) * h[k - 1]
}

ghost function Phi(h: seq<int>): int { PhiTo(h, |h|) }

// Given: what one changed site does to PhiTo, and to Phi.
lemma PhiToUpd(h: seq<int>, i: nat, x: int, k: nat)
  requires i < |h| && k <= |h|
  ensures PhiTo(h[i := x], k) == PhiTo(h, k) + (if i < k then W(|h|, i) * (x - h[i]) else 0)
{
  if k > 0 {
    PhiToUpd(h, i, x, k - 1);
  }
}

lemma PhiUpd(h: seq<int>, i: nat, x: int)
  requires i < |h|
  ensures Phi(h[i := x]) == Phi(h) + W(|h|, i) * (x - h[i])
{
  PhiToUpd(h, i, x, |h|);
}
// END SPEC

/* SKELETON · TopplePhi
  1. Topple changes up to three sites, one after the other: v, then v - 1, then v + 1. Name the
     configurations in between, h1 and h2. The two var lines in Topple's body can be copied.   R1
  2. One PhiUpd call per changed site, each on the configuration that this change starts from:
     h, h1, h2. Its third argument is the new number of grains on that site.                   R1
  3. The calls for v - 1 and v + 1 go under the conditions that Topple uses.                   R2
  4. Nothing to write for the arithmetic. The three weights add up to -2 (W is concave), and a
     missing neighbour is a sink, whose weight is 0: the verifier sees both from W's body.     W1
  Checkpoints. The empty body (the stub), or the body without any one of the three calls: one
  error, "a postcondition could not be proved on this return path". Both neighbour calls on h
  instead of h1 and h2, or only the last one on h1: the same error. The v - 1 call without its
  if: "value does not satisfy the subset constraints of 'nat'". The v + 1 call without its if:
  "index out of range".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma TopplePhi(h: seq<int>, v: int)
  requires 0 <= v < |h|
  ensures Phi(Topple(h, v)) == Phi(h) - 2
// END SPEC
{
  PhiUpd(h, v, h[v] - 2);
  var h1 := h[v := h[v] - 2];
  if v > 0 { PhiUpd(h1, v - 1, h1[v - 1] + 1); }
  var h2 := if v > 0 then h1[v - 1 := h1[v - 1] + 1] else h1;
  if v + 1 < |h| { PhiUpd(h2, v + 1, h2[v + 1] + 1); }
}

/* SKELETON · PhiNonNeg
  1. Phi(h) is PhiTo(h, k) at the one value k == |h|, so there is nothing to do induction on.
     Write a lemma of your own, outside the spec regions, about PhiTo(h, k) for every k.       R3
  2. Its proof: induction on k. A weight W(n, i) of a site is a product of two positive numbers,
     and the verifier sees that a weight times h[i] >= 0 is not negative.                      R3
  3. PhiNonNeg's body: one call of that lemma.                                                 R3
  Checkpoints. The empty body (the stub): one error, "a postcondition could not be proved on this
  return path". Your lemma with an empty body still verifies: Dafny's automatic induction makes
  the recursive call for you. Stating it for every k is the step.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma PhiNonNeg(h: seq<int>)
  requires NonNeg(h)
  ensures Phi(h) >= 0
// END SPEC
{
  PhiToNonNeg(h, |h|);
}

lemma PhiToNonNeg(h: seq<int>, k: nat)
  requires NonNeg(h) && k <= |h|
  ensures PhiTo(h, k) >= 0
{
  if k > 0 {
    PhiToNonNeg(h, k - 1);
    // WHY: only for speed. Beside the induction, the product can use up the solver's resources.
    TermNonNeg(|h|, k - 1, h[k - 1]);
  }
}

lemma TermNonNeg(n: int, i: int, x: int)
  requires 0 <= i < n && x >= 0
  ensures W(n, i) * x >= 0
{
  assert W(n, i) > 0;
}

/* SKELETON · Stabilize
  1. Start with h0 and the empty log. Loop while some site can topple: an exists over v as the
     condition, with the range 0 <= v < |h| written out, then v from it with :| in the body.   R4
  2. Write the decreases clause first: the potential, not the grains.                          R5
  3. The body topples v and appends v to the log, at the end. Before the assignment, two calls,
     for the two goals of the decreases clause: Phi gets smaller, and it was not negative.  R5, W2
  4. Four invariants:
       no site holds a negative number (the second goal, the bound on |A| and a
       postcondition need it);
       replaying the log from h0 gives h;                                                      R6
       the log is legal;                                                                       R6
       the potential that is left, against Phi(h0) and the length of the log. What does each
       toppling cost?                                                                      R6, W2
  5. After the loop, Stable is the negated condition: no step. The bound on |A| needs one more
     call: the potential that is left is not negative.                                         W2
  Checkpoints. The empty body (the stub): five errors, a postcondition error for each of Legal,
  the replay, Stable and NonNeg, and "out-parameter 'A', which is subject to definite-assignment
  rules, might be uninitialized at this return point".
  The bare loop (no clauses, no calls): two errors, "cannot prove termination; try supplying a
  decreases clause for the loop", and "a postcondition could not be proved on this return path"
  for the bound. The other invariants are missing too, but Dafny does not say so until the loop
  has a decreases clause.
  In the finished method, each of these alone gives one error. No decreases clause: the
  termination error. No PhiNonNeg call in the body: "decreases expression must be bounded below
  by 0 at end of loop iteration". No PhiNonNeg call after the loop, no legal-log invariant, or no
  potential invariant: a postcondition error.
  These give two. No TopplePhi call: "decreases expression might not decrease", and "this
  invariant could not be proved to be maintained by the loop" (the potential). No NonNeg
  invariant: "a precondition for this call could not be proved" at both PhiNonNeg calls. No replay
  invariant: a postcondition error, and Legal is not maintained. Appending v at the front: the
  replay and the Legal invariant are not maintained.
  The solution calls one more lemma of its own, LogStep, only for speed: it states the replay and
  the legal log after one toppling. With that call in place, no legal-log invariant and no replay
  invariant each also give the precondition error at the call; for the replay, that error comes
  instead of "Legal is not maintained".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Stabilize(h0: seq<int>) returns (h: seq<int>, A: seq<int>)
  requires NonNeg(h0)
  ensures Legal(h0, A)
  ensures h == Run(h0, A)
  ensures Stable(h) && NonNeg(h)
  ensures 2 * |A| <= Phi(h0)
// END SPEC
{
  h, A := h0, [];
  while exists v :: 0 <= v < |h| && h[v] >= 2
    invariant NonNeg(h)
    invariant h == Run(h0, A)
    invariant Legal(h0, A)
    invariant Phi(h) + 2 * |A| == Phi(h0)
    decreases Phi(h)
  {
    var v :| 0 <= v < |h| && h[v] >= 2;
    TopplePhi(h, v);
    PhiNonNeg(h);  // WHY: the measure must be >= 0 before the pass
    LogStep(h0, A, h, v);  // WHY: only for speed: the two log invariants, apart from the loop
    h, A := Topple(h, v), A + [v];
  }
  PhiNonNeg(h);
}

lemma LogStep(h0: seq<int>, A: seq<int>, h: seq<int>, v: int)
  requires NonNeg(h) && h == Run(h0, A) && Legal(h0, A) && 0 <= v < |h| && h[v] >= 2
  ensures Run(h0, A + [v]) == Topple(h, v) && Legal(h0, A + [v])
  ensures NonNeg(Topple(h, v))
{
  assert (A + [v])[..|A|] == A;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. TopplePhi is three uses of PhiUpd, one per changed site (R1, R2). For PhiNonNeg, ask what is
    true of the first k sites (R3). Stabilize has the plan of W2: the potential is the measure,
    and an invariant adds up what the topplings have used.
H2. TopplePhi: name h1 and h2 as Topple does, and call PhiUpd on h, on h1 and on h2. PhiNonNeg: a
    lemma about PhiTo(h, k) by induction on k (R3). Stabilize: decreases Phi(h), and in the body
    TopplePhi and PhiNonNeg on the old h (R5). Keep NonNeg(h), Legal(h0, A), h as the replay of A,
    and an equation between Phi(h), |A| and Phi(h0) (R6, W2).
H3. PhiUpd(h1, v - 1, h1[v - 1] + 1) under if v > 0; PhiUpd(h2, v + 1, h2[v + 1] + 1) under
    if v + 1 < |h|.
    lemma PhiToNonNeg(h: seq<int>, k: nat)
      requires NonNeg(h) && k <= |h|  ensures PhiTo(h, k) >= 0
    while exists v :: 0 <= v < |h| && h[v] >= 2
      invariant Phi(h) + 2 * |A| == Phi(h0)
    PhiNonNeg(h) once in the body and once after the loop.
*/
