// E035 | Integer range | 1-2 min | seq comprehension, lambda
// GOAL
//   Range(lo, hi) is lo, lo+1, ..., hi-1 and Reversed(s) is s backwards; build each with one
//   seq comprehension (no recursion).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Range
  1. The body is ONE seq comprehension seq(<length>, <lambda>): no recursion, no loop.          R1
  2. The length is what the first ensures asks for. The lambda maps an index i to element i,
     which the second ensures gives.                                                             R1
  Checkpoints. Lambda i => i (lo forgotten): one error, "a postcondition could not be proved on
  this return path", pointing at `seq`, related location the second ensures (the forall).
  Length hi - lo + 1: the same error, related location the first ensures.
*/

// BEGIN SPEC
function Range(lo: int, hi: int): seq<int>
  requires lo <= hi
  ensures |Range(lo, hi)| == hi - lo
  ensures forall i :: 0 <= i < hi - lo ==> Range(lo, hi)[i] == lo + i
// END SPEC
{
  seq(hi - lo, i => lo + i)
}

/* SKELETON · Reversed
  1. Again one seq comprehension, of length |s|.                                                  R1
  2. Element i is the element of s that is i places from the END of s; the second ensures gives
     its index. The lambda indexes s, so it needs a precondition bounding i on both sides.        R2
  Checkpoints. No requires on the lambda: one error, "index out of range", at the s[…] in the
  lambda. Only the lower bound (requires 0 <= i): the same error. Element s[i] (not from the
  end): "a postcondition could not be proved on this return path", related location the second
  ensures. Element s[|s| - i] (off by one): that error plus "index out of range".
*/

// BEGIN SPEC
function Reversed(s: seq<int>): seq<int>
  ensures |Reversed(s)| == |s|
  ensures forall i :: 0 <= i < |s| ==> Reversed(s)[i] == s[|s| - 1 - i]
// END SPEC
{
  seq(|s|, i requires 0 <= i < |s| => s[|s| - 1 - i])
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is one seq comprehension seq(length, i => element i) (R1). Read the length and
    element i off the two ensures.
H2. Range needs only R1. Reversed's lambda indexes s, so, like R2_Gaps, it needs a precondition
    that bounds i by 0 and |s| (R2).
H3. Range: seq(hi - lo, i => …) with element lo + i.
    Reversed: seq(|s|, i requires 0 <= i < |s| => s[…]) with the index from the second ensures.
*/
