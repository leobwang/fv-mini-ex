// M009 | Opaque function | 10-15 min | opaque, reveal
// GOAL
//   AllNonNeg is opaque: its body is hidden unless revealed. Prove the two interface lemmas
//   with reveal. Then write Abses, which returns the absolute values of a's elements as a
//   sequence, and prove AllNonNeg of it using only the lemmas (no reveal in Abses).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma and the method below has a SKELETON: the order in which those entries are used.

/* SKELETON · AllNonNegSnoc
  1. Make the body of AllNonNeg visible inside this lemma. With the body known, the verifier
     proves the ensures from the requires by itself.                                          R1
  Checkpoint. An empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures.
*/

// BEGIN SPEC
opaque ghost predicate AllNonNeg(s: seq<int>) { forall i :: 0 <= i < |s| ==> s[i] >= 0 }

lemma AllNonNegSnoc(s: seq<int>, x: int)
  requires AllNonNeg(s) && x >= 0
  ensures AllNonNeg(s + [x])
// END SPEC
{
  reveal AllNonNeg();
}

/* SKELETON · AllNonNegEmpty
  1. The same single step as AllNonNegSnoc.                                                   R1
  Checkpoint. An empty body: "a postcondition could not be proved on this return path".
*/

// BEGIN SPEC
lemma AllNonNegEmpty()
  ensures AllNonNeg([])
// END SPEC
{
  reveal AllNonNeg();
}

/* SKELETON · Abses
  1. Start with r empty, and get AllNonNeg(r) from the empty interface lemma. The body of
     AllNonNeg is hidden here unless Abses reveals it, which the exercise asks you not to do:
     reason through the lemmas only.                                                          R2, R4
  2. One loop: for i := 0 to a.Length, appending one element of r per pass.                    R3
  3. Three invariants:
       one element of r per scanned index:          |r| == i                                  R3
       r is non-negative, through the predicate:    AllNonNeg(r)                              R4
       each element is a[k] or its negation:        forall k :: 0 <= k < i ==> …              R3
         (the second postcondition, with the bound a.Length replaced by i)
  4. In the body: v := the absolute value of a[i]; call the append lemma on the OLD r and v,
     and only then append v to r (as in W1).                                                  R2, R4
  5. After the loop, the invariants at i = a.Length are the postconditions.
  Checkpoints. Without the lemma call of step 1: one error, "this loop invariant could not be
  proved on entry", on the AllNonNeg invariant. Without the lemma call of step 4: "this
  invariant could not be proved to be maintained by the loop", on the same invariant. The step-4
  call placed after the append: "a precondition for this call could not be proved" (related
  location: AllNonNeg(s) in the lemma's requires). Without |r| == i: the postcondition on
  |r| == a.Length, and "not maintained" plus "index out of range" on the forall invariant.
*/

// BEGIN SPEC
method Abses(a: array<int>) returns (r: seq<int>)
  ensures |r| == a.Length && AllNonNeg(r)
  ensures forall i :: 0 <= i < a.Length ==> r[i] == a[i] || r[i] == -a[i]
// END SPEC
{
  r := [];
  AllNonNegEmpty();
  for i := 0 to a.Length
    invariant |r| == i && AllNonNeg(r)
    invariant forall k :: 0 <= k < i ==> r[k] == a[k] || r[k] == -a[k]
  {
    var v := if a[i] < 0 then -a[i] else a[i];
    AllNonNegSnoc(r, v);
    r := r + [v];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lemmas are one line each (R1). In Abses, carry AllNonNeg(r) as a loop invariant and
    reason about it only through the two lemmas (R2, R4).
H2. Establish the invariant with AllNonNegEmpty() before the loop; maintain it with
    AllNonNegSnoc(r, v) just before r := r + [v], while r is still the old sequence (R4, W1).
    Carry |r| == i as well, so that r[k] is in range (R3).
H3. invariant |r| == i && AllNonNeg(r)
    invariant forall k :: 0 <= k < i ==> r[k] == a[k] || r[k] == -a[k]
    (lemma bodies: reveal AllNonNeg();)
*/
