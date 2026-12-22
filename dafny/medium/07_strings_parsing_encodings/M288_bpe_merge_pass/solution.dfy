// M288 | One BPE merge pass | 15-20 min | tokenizer, remaining-work invariant, loop that steps by 1 or 2, append lemma, induction with two cases [R32]
// GOAL
//   A BPE (byte-pair encoding) tokenizer stores a text as a list ids of token ids (natural
//   numbers). vocab[t] is the byte string of token t, and a byte is an int in 0 .. 255. One merge
//   pass takes a pair of ids (a, b) and a merged id m, and replaces every a directly followed by
//   b with m, scanning left to right without overlaps: that list is ApplyMerge(ids, a, b, m).
//   InVocab(vocab, ids) says every id in ids is an index of vocab. Decode(vocab, ids) glues the
//   byte strings of the ids together. It is defined from the LAST id, as a detokenizer appends to
//   its output buffer, while ApplyMerge is defined from the first.
//   (1) Write MergePass, one loop that computes ApplyMerge(ids, a, b, m). (2) Prove
//   MergePreservesDecode: if m's bytes are a's bytes followed by b's, a merge pass does not change
//   the decoded text. The lemma carries {:induction false} (Dafny's automatic induction is off),
//   so every induction hypothesis is a recursive call you write.
//   Review rule (./check does not test it): MergePass is a loop and calls no method or function
//   that recurses over ids, no function you add restates ApplyMerge, and every lemma you add
//   carries {:induction false}.
//
// GUIDE
//   Entries R1–R7 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the lemma below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
newtype byte = x: int | 0 <= x < 256

// Replace each pair a, b by m, from left to right; the ids of a replaced pair are used up.
ghost function ApplyMerge(ids: seq<nat>, a: nat, b: nat, m: nat): seq<nat>
{
  if |ids| >= 2 && ids[0] == a && ids[1] == b then [m] + ApplyMerge(ids[2..], a, b, m)
  else if |ids| >= 1 then [ids[0]] + ApplyMerge(ids[1..], a, b, m)
  else []
}

// Two examples: overlapping candidates, and two separate pairs.
lemma ApplyMergeCheck()
  ensures ApplyMerge([1, 1, 1], 1, 1, 9) == [9, 1]
  ensures ApplyMerge([1, 2, 3, 1, 2], 1, 2, 9) == [9, 3, 9]
{}

ghost predicate InVocab(vocab: seq<seq<byte>>, ids: seq<nat>)
{
  forall i :: 0 <= i < |ids| ==> ids[i] < |vocab|
}

// The bytes of all ids, in order. Defined from the last id.
ghost function Decode(vocab: seq<seq<byte>>, ids: seq<nat>): seq<byte>
  requires InVocab(vocab, ids)
{
  if |ids| == 0 then [] else Decode(vocab, ids[..|ids| - 1]) + vocab[ids[|ids| - 1]]
}
// END SPEC

/* SKELETON · MergePass
  1. Start with r empty and a position i at 0, and loop while ids are left.                   R1
  2. Two invariants:
       the position stays inside the list (the other invariant slices ids at i);              R1
       remaining work: what is already in r, followed by what the merge pass still has to
         produce from position i on, is the whole answer.                                     R1
     Do not describe r as the merge of the scanned part ids[..i]: see the checkpoints.        R2
  3. Body, two cases. A pair (a, b) starts at i: emit m and step over both ids. Otherwise emit
     the id at i and step over it. Test that position i + 1 exists before you read it.    R2, R3
  4. After the loop no ids are left, so the remaining work is empty and r is the answer.      R1
  Checkpoints. Without the position invariant: "lower bound out of range" at the slice in the
  other invariant, plus "a postcondition could not be proved on this return path". Without the
  remaining-work invariant: only that postcondition error. With the scanned-part form instead:
  "this invariant could not be proved to be maintained by the loop", plus the postcondition error.
  Without the test that position i + 1 exists, or with that test last in the &&: "index out of
  range". Stepping by 1 after emitting m: "this invariant could not be proved to be maintained by
  the loop". Assigning ApplyMerge(ids, a, b, m) to r: rejected before verification, "a call to a
  ghost function is allowed only in specification contexts".
*/

// BEGIN SPEC
method MergePass(ids: seq<nat>, a: nat, b: nat, m: nat) returns (r: seq<nat>)
  ensures r == ApplyMerge(ids, a, b, m)
// END SPEC
{
  r := [];
  var i := 0;
  while i < |ids|
    invariant i <= |ids|
    // WHY: about ids[i..], not ids[..i]: ApplyMerge unfolds at the front.
    invariant r + ApplyMerge(ids[i..], a, b, m) == ApplyMerge(ids, a, b, m)
  {
    if i + 1 < |ids| && ids[i] == a && ids[i + 1] == b {
      r := r + [m];
      i := i + 2;
    } else {
      r := r + [ids[i]];
      i := i + 1;
    }
  }
}

/* SKELETON · MergePreservesDecode
  1. First state and prove a helper lemma, outside the spec regions: decoding two lists glued
     together gives the two decodings glued together. Decode needs its requires, so the helper
     needs one for each list. Decode peels the last id, so the induction shrinks the SECOND list:
     a base case, and a recursive call plus one step about dropping the last id.          R4, R5
  2. In the lemma, the cases of ApplyMerge: a pair (a, b) at the front, any other nonempty list,
     and the empty list, which needs nothing.                                                 R7
  3. In each nonempty case, first the recursive call, on the same shorter list that ApplyMerge
     recurses on. Its first ensures says the merged rest is InVocab, which step 4 needs.  R7, W1
  4. Then the helper twice: on the merged list (the emitted id, the merged rest) and on ids (the
     ids used up, the rest of ids).                                                       R6, W1
  5. Last, one assert: ids is the ids used up followed by the rest of ids.                R6, W1
     vocab[m] == vocab[a] + vocab[b] needs no step.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path" twice,
  once per ensures. The cases with only their recursive calls: that error for the Decode ensures.
  A case without its recursive call: the same error, plus "a precondition for this call could not
  be proved" at the helper call on the merged list. A case without one of its helper calls or its
  assert: the postcondition error alone. In the helper, without the base-case step, the recursive
  call or the step about the last id: the postcondition error on the helper's ensures.
*/

// BEGIN SPEC
lemma {:induction false} MergePreservesDecode(vocab: seq<seq<byte>>, ids: seq<nat>,
                                              a: nat, b: nat, m: nat)
  requires InVocab(vocab, ids)
  requires a < |vocab| && b < |vocab| && m < |vocab|
  requires vocab[m] == vocab[a] + vocab[b]
  ensures InVocab(vocab, ApplyMerge(ids, a, b, m))
  ensures Decode(vocab, ApplyMerge(ids, a, b, m)) == Decode(vocab, ids)
// END SPEC
{
  if |ids| >= 2 && ids[0] == a && ids[1] == b {
    MergePreservesDecode(vocab, ids[2..], a, b, m);
    DecodeAppend(vocab, [m], ApplyMerge(ids[2..], a, b, m));
    DecodeAppend(vocab, [a, b], ids[2..]);
    assert ids == [a, b] + ids[2..];
  } else if |ids| >= 1 {
    MergePreservesDecode(vocab, ids[1..], a, b, m);
    DecodeAppend(vocab, [ids[0]], ApplyMerge(ids[1..], a, b, m));
    DecodeAppend(vocab, [ids[0]], ids[1..]);
    assert ids == [ids[0]] + ids[1..];
  }
}

// WHY: Decode peels the last id, so the induction is on v, the list at the back.
lemma {:induction false} DecodeAppend(vocab: seq<seq<byte>>, u: seq<nat>, v: seq<nat>)
  requires InVocab(vocab, u) && InVocab(vocab, v)
  ensures Decode(vocab, u + v) == Decode(vocab, u) + Decode(vocab, v)
{
  if |v| == 0 {
    assert u + v == u;
  } else {
    DecodeAppend(vocab, u, v[..|v| - 1]);
    assert (u + v)[..|u + v| - 1] == u + v[..|v| - 1];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. MergePass: ApplyMerge unfolds at the front, so say what is still to come from position i on,
    as R1 does for its filter, and step by 2 as in R2 when a pair starts at i. The lemma:
    ApplyMerge works at the front and Decode at the back, so you need a lemma about Decode of
    u + v (R5), then an induction like W1's, with ApplyMerge's cases (R7).
H2. The invariant is R1's second one with ApplyMerge for Evens. The helper is R5's lemma with
    Decode for Rev, but Decode keeps the order (the part for u comes first), and it needs R4's
    requires. In the pair case, m stands on the merged side where [a, b] stands in ids: one
    helper call for each (R6).
H3. invariant i <= |ids|
    invariant r + ApplyMerge(ids[i..], a, b, m) == ApplyMerge(ids, a, b, m)
    lemma {:induction false} DecodeAppend(vocab: seq<seq<byte>>, u: seq<nat>, v: seq<nat>)
      requires InVocab(vocab, u) && InVocab(vocab, v)
      ensures Decode(vocab, u + v) == Decode(vocab, u) + Decode(vocab, v)
    Pair case, after the recursive call: DecodeAppend on [m] and the merged rest, DecodeAppend
    on [a, b] and ids[2..], then assert ids == [a, b] + ids[2..];
*/
