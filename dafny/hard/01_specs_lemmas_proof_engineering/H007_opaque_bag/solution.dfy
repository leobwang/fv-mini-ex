// H007 | A bag behind an opaque abstraction | 45-90 min | opaque, reveal, characterization lemma, multiset, multiplicity update, pointwise multiset equality, seq constructor, loop invariant over an abstraction, {:induction false}, milestones
// GOAL
//   A bag of numbers below N is stored as a count sequence c: seq<nat> of length N: c[x] is how
//   many copies of x the bag holds. Abs(c) is the bag itself, a multiset<nat>. For a multiset m,
//   m[x] is the count of x, |m| the total number of copies, m + p and m - p add and remove
//   copies (counts never go below 0), multiset(xs) is the bag of the elements of xs, and the
//   multiplicity update m[x := k] is m with the count of x set to k. Abs is built from such
//   updates and is opaque: its body is hidden except after `reveal Abs();`. Implement Insert,
//   Remove, Union, Size and Build; every spec talks about Abs only. The intended route: reveal
//   Abs in one lemma (the milestone AbsCount: the count of x in Abs(c) is c[x], or 0 past the
//   end) and prove everything else from that lemma. AbsCount is {:induction false}: with
//   Dafny's automatic induction on, `reveal Abs();` alone proves it, so its induction is a call
//   you write. Revealing Abs in other proofs is allowed, but each such proof then has to redo
//   Abs's recursion over prefixes.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1–W2: the entries combined on other objects (the loops of Size and Build).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used. The milestones
//   at the end of the file are the lemmas they call.

// BEGIN SPEC
opaque ghost function Abs(c: seq<nat>): multiset<nat>
{
  if |c| == 0 then multiset{} else Abs(c[..|c| - 1])[|c| - 1 := c[|c| - 1]]
}
// END SPEC

/* SKELETON · Insert
  Prove the milestone AbsCount first (its proof plan is at the milestone): every method uses it.
  1. Compute r: c with entry x one higher (a sequence update, c[x := …]).
  2. Abs is opaque here, so the verifier knows nothing about Abs(r) or Abs(c). Compare the two
     sides count by count: a forall statement over y: nat whose ensures says that the count of
     y in Abs(r) equals the count of y on the right-hand side. Two multisets with the same
     counts are equal, so after the forall the ensures follows with no further step.          R3
  3. In the forall body, call AbsCount at y once per opaque multiset (Abs(r) and Abs(c)). Each
     call turns a count of Abs into an entry or 0; the counts of + and multiset{x} the verifier
     knows by itself.                                                                     R1, R2
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path", on the ensures. Without either AbsCount call: "possible violation of
  postcondition of forall statement", on the forall's ensures line.
*/

// BEGIN SPEC
method Insert(c: seq<nat>, x: nat) returns (r: seq<nat>)
  requires x < |c|
  ensures |r| == |c| && Abs(r) == Abs(c) + multiset{x}
// END SPEC
{
  r := c[x := c[x] + 1];
  forall y: nat
    ensures Abs(r)[y] == (Abs(c) + multiset{x})[y]
  {
    AbsCount(r, y);
    AbsCount(c, y);
  }
}

/* SKELETON · Remove
  1. Insert's shape, one lower: c[x] - 1 is a nat because c[x] > 0.
  2. The same forall over the counts, with the same two AbsCount calls. The count of y in a
     difference m - multiset{x} is m[y] - 1 only where m[y] > 0 is known; the requires
     c[x] > 0 says so at x, through AbsCount.                                         R3, R1, R2
  Checkpoints. Without the forall statement: "a postcondition could not be proved on this
  return path", on the ensures. Without either AbsCount call: "possible violation of
  postcondition of forall statement", on the forall's ensures line.
*/

// BEGIN SPEC
method Remove(c: seq<nat>, x: nat) returns (r: seq<nat>)
  requires x < |c| && c[x] > 0
  ensures |r| == |c| && Abs(r) == Abs(c) - multiset{x}
// END SPEC
{
  r := c[x := c[x] - 1];
  forall y: nat
    ensures Abs(r)[y] == (Abs(c) - multiset{x})[y]
  {
    AbsCount(r, y);
    AbsCount(c, y);
  }
}

/* SKELETON · Union
  1. Build r entry by entry with the sequence constructor: length |c|, entry i the sum of c[i]
     and d[i]. Its lambda indexes c and d, so it needs a requires that bounds i.              R4
  2. The same forall over the counts as in Insert, now with three opaque multisets: one
     AbsCount call each, for r, c and d.                                                  R3, R1
  Checkpoints. The lambda without its requires: "index out of range", at c[i] in the
  constructor. Without the forall statement: "a postcondition could not be proved on this
  return path", on the ensures. Without any one of the three AbsCount calls: "possible
  violation of postcondition of forall statement", on the forall's ensures line.
*/

// BEGIN SPEC
method Union(c: seq<nat>, d: seq<nat>) returns (r: seq<nat>)
  requires |c| == |d|
  ensures |r| == |c| && Abs(r) == Abs(c) + Abs(d)
// END SPEC
{
  r := seq(|c|, i requires 0 <= i < |c| => c[i] + d[i]);
  forall y: nat
    ensures Abs(r)[y] == (Abs(c) + Abs(d))[y]
  {
    AbsCount(r, y);
    AbsCount(c, y);
    AbsCount(d, y);
  }
}

/* SKELETON · Size
  Abs is ghost, so n cannot be read off |Abs(c)|: add up the entries of c in a loop. W1 is this
  method's shape on other objects.
  1. A running total n (start 0) and one loop, for i := 0 to |c|, with the invariant "n is the
     size of the bag of the prefix scanned so far", in terms of Abs(c[..i]).                  W1
  2. On entry the prefix c[..0] is empty, and so is its bag: the milestone AbsAllZero (its
     requires is vacuous on an empty sequence).                                           R3, W1
  3. In the body, first make the verifier see c[..i + 1] as c[..i] + [c[i]] (extensionality).
     Then the milestone AbsSnoc gives the bag of the longer prefix as an update of the bag of
     c[..i], at index i. Its size grows by c[i] only if the old count of i is known to be 0:
     AbsCount at (c[..i], i) says so. Then add c[i] to n.                             R5, R2, W1
  4. After the loop the invariant is about c[..|c|]; one more extensionality step makes that
     c (as at the end of W2).                                                                 R5
  Checkpoints. Without the AbsAllZero call: "this loop invariant could not be proved on
  entry", on the invariant. Without the extensionality step, the AbsSnoc call or the AbsCount
  call: "this invariant could not be proved to be maintained by the loop", on the invariant.
  Without the step after the loop: "a postcondition could not be proved on this return path",
  on the ensures.
*/

// BEGIN SPEC
method Size(c: seq<nat>) returns (n: nat)
  ensures n == |Abs(c)|
// END SPEC
{
  n := 0;
  AbsAllZero(c[..0]);
  for i := 0 to |c|
    invariant n == |Abs(c[..i])|
  {
    assert c[..i + 1] == c[..i] + [c[i]];
    AbsSnoc(c[..i], c[i]);
    AbsCount(c[..i], i);  // WHY: |m[i := v]| == |m| - m[i] + v, so the old count m[i] must be known
    n := n + c[i];
  }
  assert c[..|c|] == c;
}

/* SKELETON · Build
  W2 is this method's loop on other objects; Insert does the work in the body.
  1. Start from N zero counts, seq(N, _ => 0) (no index in the lambda, so no requires), and
     get Abs of it is empty from the milestone AbsAllZero.                                    R4
  2. One loop, for i := 0 to |xs|, that calls your Insert on xs[i]: the call's ensures is all
     the verifier learns about the new c. Two invariants, as one or two lines:
       the length stays N (Insert's requires needs xs[i] < |c|);
       the bag so far is the bag of the scanned part: in terms of multiset(xs[..i]).          W2
  3. In the body, before the call: the extensionality step for xs[..i + 1].                   R5
  4. After the loop: one more extensionality step, for xs[..|xs|].                            R5
  Checkpoints. Without the AbsAllZero call: "this loop invariant could not be proved on
  entry", on the invariant. Without the step of 3: "this invariant could not be proved to be
  maintained by the loop", on the invariant. Without the step of 4: "a postcondition could
  not be proved on this return path", on the ensures. Without the length invariant: "a
  precondition for this call could not be proved", at the Insert call, and the same
  postcondition error.
*/

// BEGIN SPEC
method Build(xs: seq<nat>, N: nat) returns (c: seq<nat>)
  requires forall i :: 0 <= i < |xs| ==> xs[i] < N
  ensures |c| == N && Abs(c) == multiset(xs)
// END SPEC
{
  c := seq(N, _ => 0);
  AbsAllZero(c);
  for i := 0 to |xs|
    invariant |c| == N && Abs(c) == multiset(xs[..i])
  {
    assert xs[..i + 1] == xs[..i] + [xs[i]];
    c := Insert(c, xs[i]);
  }
  assert xs[..|xs|] == xs;
}

// MILESTONE (optional: change or delete)
// The characterization lemma: the count of x in Abs(c) is the entry c[x] inside the universe and
// 0 outside it. The only lemma that needs `reveal Abs();`. (Without {:induction false}, the
// reveal alone proves it.)
//   Proof plan. Reveal Abs (R1). Abs(c) is an update of Abs of the prefix without the
//   last entry, so the induction hypothesis is the lemma at that prefix, called when |c| > 0
//   (R1). Checkpoint: without the reveal or without the call, "a postcondition could not be
//   proved on this return path", on the ensures.
lemma {:induction false} AbsCount(c: seq<nat>, x: nat)
  ensures Abs(c)[x] == if x < |c| then c[x] else 0
{
  reveal Abs();
  if |c| > 0 {
    AbsCount(c[..|c| - 1], x);
  }
}

// MILESTONE (optional: change or delete)
// Appending an entry v sets the count of the new index |c| to v. (A forall over the counts with
// two AbsCount calls, as in R3.)
lemma AbsSnoc(c: seq<nat>, v: nat)
  ensures Abs(c + [v]) == Abs(c)[|c| := v]
{
  forall y: nat
    ensures Abs(c + [v])[y] == Abs(c)[|c| := v][y]
  {
    AbsCount(c + [v], y);
    AbsCount(c, y);
  }
}

// MILESTONE (optional: change or delete)
// All-zero counts are the empty bag. (A forall over the counts with one AbsCount call, as at
// the start of W1.)
lemma AbsAllZero(c: seq<nat>)
  requires forall i :: 0 <= i < |c| ==> c[i] == 0
  ensures Abs(c) == multiset{}
{
  forall y: nat
    ensures Abs(c)[y] == 0
  {
    AbsCount(c, y);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Never look inside Abs outside AbsCount. To show two bags are equal, show that every count
    agrees (R3), and get each count of Abs from AbsCount (R1). Size and Build are loops whose
    invariant talks about the bag of a prefix (W1, W2).
H2. AbsCount: reveal, then the hypothesis at c[..|c| - 1]. Insert, Remove, Union, AbsSnoc and
    AbsAllZero: `forall y: nat ensures <left>[y] == <right>[y] { AbsCount(…, y); … }`, one call per
    Abs. Size: invariant on |Abs(c[..i])|, and in the body the prefix split (R5), AbsSnoc and
    AbsCount at the new index (R2). Build: invariant on |c| and Abs(c), a call of Insert.
H3. Insert body:  r := c[x := c[x] + 1];
                  forall y: nat ensures Abs(r)[y] == (Abs(c) + multiset{x})[y]
                  { AbsCount(r, y); AbsCount(c, y); }
    Size:   invariant n == |Abs(c[..i])|
            body: assert c[..i + 1] == c[..i] + [c[i]]; AbsSnoc(c[..i], c[i]); AbsCount(c[..i], i);
    Build:  invariant |c| == N && Abs(c) == multiset(xs[..i])
    AbsCount: reveal Abs(); if |c| > 0 { AbsCount(c[..|c| - 1], x); }
*/
