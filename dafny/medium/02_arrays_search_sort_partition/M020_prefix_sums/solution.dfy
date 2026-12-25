// M020 | Prefix sums | 8-12 min | new array, sum lemma, slices [R18]
// GOAL
//   Return p, as long as a, with p[i] = a[0] + ... + a[i-1]: the sum of the elements before
//   position i. So p[0] = 0 when a is not empty, p is empty when a is, and the total of all the
//   elements is not in p. Computed in ONE pass with a running total. Sum is a ghost function:
//   specs, invariants and asserts may use it, code may not.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · PrefixSums
  1. Allocate the result p with a.Length entries. It is fresh, so writing p never changes a.  R1, R5
  2. A running total acc (start 0) and one loop: for i := 0 to a.Length.                       R2
  3. Two invariants:
       acc is the sum of the part already scanned:   acc == Sum(a[..i])                       R2
       every entry written so far is right:          forall k :: 0 <= k < i ==> p[k] == …     R4
         (the second postcondition, with the bound a.Length replaced by i)
  4. In the body: write acc into p[i] BEFORE adding a[i] to acc (p[0] must be 0).              R4
     Sum unfolds one element only after the extensionality step; put it first in the body,
     as in W1, with i for k.                                                                  R3
  5. After the loop, the second invariant at i = a.Length is the second postcondition.        R2
  Checkpoints. Steps 1–4 without the R3 step: one error, "this invariant could not be proved to
  be maintained by the loop", on the acc invariant. Writing entry i after adding a[i]: the same
  error on the invariant of step 4. Writing p[i] := Sum(a[..i]); instead of acc: rejected before
  verification, "a call to a ghost function is allowed only in specification contexts".
*/

// BEGIN SPEC
ghost function Sum(s: seq<int>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

method PrefixSums(a: array<int>) returns (p: array<int>)
  ensures fresh(p) && p.Length == a.Length
  ensures forall i :: 0 <= i < a.Length ==> p[i] == Sum(a[..i])
// END SPEC
{
  p := new int[a.Length];
  var acc := 0;
  for i := 0 to a.Length
    invariant acc == Sum(a[..i])
    invariant forall k :: 0 <= k < i ==> p[k] == Sum(a[..k])
  {
    p[i] := acc;
    assert a[..i + 1][..i] == a[..i];
    acc := acc + a[i];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Sum is ghost, so p[i] cannot be Sum(a[..i]) in code. Keep a running total acc; write it into
    p[i] before adding a[i] (W1 + W2 together).
H2. Invariants: acc == Sum(a[..i]) and all written entries are correct (R2, R4). In the body, the
    R3 step for Sum lets the verifier unfold Sum(a[..i + 1]).
H3. invariant acc == Sum(a[..i])  invariant forall k :: 0 <= k < i ==> p[k] == Sum(a[..k])
    (step: assert a[..i + 1][..i] == a[..i];)
*/
