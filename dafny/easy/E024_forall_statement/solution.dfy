// E024 | All powers positive | 2-3 min | forall statement, assert forall
// GOAL
//   Pow2Pos proves one instance. Turn it into the universal statements below.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · AllPow2Pos
  1. Pow2Pos gives Pow2(n) > 0 for ONE n per call. A plain call needs a concrete n, and this
     lemma has no parameter, so there is nothing to call it at.                                  R1
  2. One forall statement over every n: nat, whose ensures is the postcondition's body and whose
     body calls Pow2Pos at that n. After it, the postcondition is known.                         R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return path",
  at the body's `{`, with the ensures as the related location. The forall statement with an empty
  body { }: "possible violation of postcondition of forall statement", on the statement.
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

lemma Pow2Pos(n: nat)
  ensures Pow2(n) > 0
{}

lemma AllPow2Pos()
  ensures forall n: nat :: Pow2(n) > 0
// END SPEC
{
  forall n: nat ensures Pow2(n) > 0 { Pow2Pos(n); }
}

/* SKELETON · Pow2OfSeq
  1. One forall statement over the indices i of s. Its range 0 <= i < |s| makes s[i] a legal
     index inside it; its ensures is what the postcondition says about s[i].                     R2
  2. The body calls Pow2Pos at s[i].                                                             R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", at the
  body's `{`, with the ensures as the related location. No range (forall i: int ensures …): "index out of range", twice. The body { }:
  "possible violation of postcondition of forall statement". Calling AllPow2Pos() instead also
  verifies: its universal postcondition is then known and applies at every s[i] (as in W1).
*/

// BEGIN SPEC
lemma Pow2OfSeq(s: seq<nat>)
  ensures forall i :: 0 <= i < |s| ==> Pow2(s[i]) > 0
// END SPEC
{
  forall i | 0 <= i < |s| ensures Pow2(s[i]) > 0 { Pow2Pos(s[i]); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The verifier does not prove a universal about a recursive function by itself, and Pow2Pos
    speaks about one n per call. Which statement calls a lemma "for every n" (R1)?
H2. One forall statement per lemma: its body calls Pow2Pos at the bound variable (R1); for the
    seq, bind the index with a range so s[i] is in bounds (R2).
H3. forall n: nat ensures Pow2(n) > 0 { Pow2Pos(n); }    (the seq version adds | 0 <= i < |s|)
*/
