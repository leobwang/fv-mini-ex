// M082 | Word frequency | 12-15 min | map<string, nat>, spec count
// GOAL
//   Return a map m from each word of words to the number of times it occurs; the keys are
//   exactly the words that occur.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Frequencies
  1. Start from the empty map and scan the words once: for i := 0 to |words|.                  R2
  2. Three invariants, each about the part already scanned, words[..i]:
       the keys are exactly the words seen so far:   forall w :: w in m <==> w in words[..i]    R2
       every stored count is right:                  forall w :: w in m ==> m[w] == …           R2
         (the second postcondition, with words replaced by words[..i])
       the zero case, for words not in m yet:        forall w :: w !in m ==> …                  R4
         (a new word enters with count 1, so its count so far must be known to be 0)
  3. First in the body, the extensionality step, so that Count(words[..i + 1], w) unfolds one
     word, as in R3 with words for s and i for k.                                              R3
  4. Then x := words[i]. If x in m, store m[x] + 1; otherwise store 1. Both are m[x := …].      R1
  5. After the loop the invariants hold at i = |words|. One more extensionality step turns
     words[..|words|] into words, as at the end of R4.                                         R4
  Checkpoints. Without the zero-case invariant: one error, "this invariant could not be proved
  to be maintained by the loop", on the stored-counts invariant. Without the step of 3: the same
  error on the stored-counts and on the zero-case invariant. Without the step of 5: "a
  postcondition could not be proved on this return path" for the second postcondition only.
  Without the keys invariant: the same error for the first postcondition.
*/

// BEGIN SPEC
function Count(s: seq<string>, w: string): nat
{
  if |s| == 0 then 0
  else Count(s[..|s| - 1], w) + (if s[|s| - 1] == w then 1 else 0)
}

method Frequencies(words: seq<string>) returns (m: map<string, nat>)
  ensures forall w :: w in m <==> w in words
  ensures forall w :: w in m ==> m[w] == Count(words, w)
// END SPEC
{
  m := map[];
  for i := 0 to |words|
    invariant forall w :: w in m <==> w in words[..i]
    invariant forall w :: w in m ==> m[w] == Count(words[..i], w)
    invariant forall w :: w !in m ==> Count(words[..i], w) == 0
  {
    assert words[..i + 1][..i] == words[..i];
    var x := words[i];
    if x in m {
      m := m[x := m[x] + 1];
    } else {
      m := m[x := 1];
    }
  }
  assert words[..|words|] == words;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass. Each word either bumps its count (its key is already in m) or enters with count 1
    (R1). Keys and counts both describe the scanned part words[..i] (R2).
H2. Two invariants mirror the postconditions with words[..i] for words (R2). A third carries the
    zero case for words not in m yet (R4): the verifier cannot derive "not seen, so count 0"
    without induction. Unfold Count with the R3 step first in the body, and finish with the
    words[..|words|] step after the loop.
H3. invariant forall w :: w !in m ==> Count(words[..i], w) == 0
    (steps: assert words[..i + 1][..i] == words[..i]; in the body, and
     assert words[..|words|] == words; after the loop)
*/
