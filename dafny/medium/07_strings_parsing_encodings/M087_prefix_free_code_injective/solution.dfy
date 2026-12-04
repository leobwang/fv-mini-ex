// M087 | Prefix-free codes decode uniquely | 15-20 min | string, prefix <=, prefix-free code, induction on two sequences, lemma call order
// GOAL
//   A code is a list of strings: code[i] is the codeword of symbol i. A message m is a list of
//   symbols (seq<nat>). InRange(code, m) says every symbol of m has a codeword, and
//   Enc(code, m) writes the codewords of m one after another. p <= s is Dafny's prefix operator
//   (s starts with p). The code is prefix-free when every codeword is non-empty and no symbol's
//   codeword is a prefix of another symbol's. First prove PrefixesComparable: two strings that
//   both start one string are comparable (one is a prefix of the other). Then prove Unique: with
//   a prefix-free code, two messages with the same encoding are equal, so decoding is unique.
//   Unique carries {:induction false}: without it, Dafny's automatic induction supplies the
//   induction hypothesis by itself, so here it is a call you write. Review rule (./check cannot
//   enforce it): every lemma you add carries {:induction false} too, and no other
//   {:induction ...} attribute appears. Otherwise a helper with Unique's statement gets the
//   hypothesis for free, and Unique's recursive call is skipped.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment: R1, R3, R4 have a step (toggle it, see
//   the error it fixes); R2 needs no step, so it has probes only.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · PrefixesComparable
  1. The requires speaks only of the whole strings a + x and b + y. That a starts a + x is
     true and proved as soon as it is asked, but the verifier never asks it by itself. One
     assert that states it: then a and b are prefixes of one and the same string, and the
     verifier compares them by their lengths with no further step.                            R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location ensures a <= b || b <= a. An if on |a| <= |b| that handles only that case (its
  else-branch empty): the same error, pointing at the if.
*/

// BEGIN SPEC
lemma PrefixesComparable(a: string, x: string, b: string, y: string)
  requires a + x == b + y
  ensures a <= b || b <= a
// END SPEC
{
  assert a <= a + x;
}

// Helper: E098's Cancel (what follows a known prefix is determined).
lemma {:induction false} Cancel(a: string, x: string, y: string)
  requires a + x == a + y
  ensures x == y
{
  assert x == (a + x)[|a|..];
}

/* SKELETON · Unique
  1. Induction on both messages at once, one symbol per step: one if, taken when both are
     non-empty. The other cases need nothing: Enc unfolds one level by itself, an empty
     message encodes to "", and a non-empty one starts with a non-empty codeword.             R4
  2. Both non-empty: name the first codewords and the encodings of the rests (Enc(code, m) is
     the first codeword followed by Enc(code, m[1..])). PrefixesComparable on these four
     strings says the first codewords are comparable; the prefix-free quantifier (codewords of
     two different symbols are never comparable) then gives the same first symbol by itself.  R2
  3. Cancel the common first codeword: add E098's Cancel as a helper lemma (its proof is
     E098's one step) and call it on the first codeword and the two rests. Its requires holds
     only once step 2 is done: the call order matters.                                        R3
  4. The induction hypothesis: Unique on the two rests. Its requires is step 3's result. Equal
     first symbols and equal rests then give m1 == m2 by itself.                               R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location ensures m1 == m2. Cancel called before PrefixesComparable: "a precondition for this
  call could not be proved" at the Cancel call, related location its requires a + x == a + y.
  No PrefixesComparable call at all: that error, plus the postcondition error pointing at the
  if. No Cancel call: the precondition error at the recursive call instead, related location
  requires Enc(code, m1) == Enc(code, m2). No recursive call: only the postcondition error,
  pointing at the if. The recursive call on m1 and m2 themselves: "cannot prove termination;
  try supplying a decreases clause". No if at all: "index out of range" on the line that reads
  code[m1[0]]. An if on |m1| > 0 alone verifies: a non-empty m1 has a non-empty encoding, so
  m2 is non-empty too.
*/

// BEGIN SPEC
predicate PrefixFree(code: seq<string>)
{
  (forall i :: 0 <= i < |code| ==> |code[i]| > 0) &&
  (forall i, j :: 0 <= i < |code| && 0 <= j < |code| && i != j ==> !(code[i] <= code[j]))
}

predicate InRange(code: seq<string>, m: seq<nat>)
{
  forall k :: 0 <= k < |m| ==> m[k] < |code|
}

function Enc(code: seq<string>, m: seq<nat>): string
  requires InRange(code, m)
{
  if |m| == 0 then "" else code[m[0]] + Enc(code, m[1..])
}

lemma {:induction false} Unique(code: seq<string>, m1: seq<nat>, m2: seq<nat>)
  requires PrefixFree(code) && InRange(code, m1) && InRange(code, m2)
  requires Enc(code, m1) == Enc(code, m2)
  ensures m1 == m2
// END SPEC
{
  if |m1| > 0 && |m2| > 0 {
    var a, x := code[m1[0]], Enc(code, m1[1..]);
    var b, y := code[m2[0]], Enc(code, m2[1..]);
    PrefixesComparable(a, x, b, y);   // the first codewords are comparable, so m1[0] == m2[0]
    Cancel(a, x, y);                  // WHY: its requires a + x == a + y needs m1[0] == m2[0] first
    Unique(code, m1[1..], m2[1..]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. PrefixesComparable: what does the verifier need to see about a and a + x (R1)? Unique: an
    induction on both messages (R4); in the step, the first codewords must be the same symbol's
    (R2) before the rests can be compared (R3).
H2. PrefixesComparable is one assert. Unique: if both messages are non-empty, call
    PrefixesComparable on the first codewords and the encoded rests, then a Cancel helper on
    the first codeword and the two rests, then Unique on m1[1..] and m2[1..], in that order.
H3. PrefixesComparable:  assert a <= a + x;
    Unique:  if |m1| > 0 && |m2| > 0 {
               var a, x := code[m1[0]], Enc(code, m1[1..]);
               var b, y := code[m2[0]], Enc(code, m2[1..]);
               PrefixesComparable(a, x, b, y);
               Cancel(a, x, y);
               Unique(code, m1[1..], m2[1..]);
             }
    Cancel:  lemma {:induction false} Cancel(a: string, x: string, y: string)
               requires a + x == a + y ensures x == y { assert x == (a + x)[|a|..]; }
*/
