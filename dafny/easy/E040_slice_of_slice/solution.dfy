// E040 | Slice of a slice | 3 min | seq extensionality, assert
// GOAL
//   Prove SumSnoc (Sum of the prefix s[..i + 1] is Sum(s[..i]) plus s[i]: "snoc" = add one
//   element at the END), then implement SumArray with a loop that sums a, using SumSnoc to
//   verify it. Sum is a ghost function: contracts, invariants and lemmas may use it, the code may
//   not.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below have SKELETONs: the order in which those entries are used.

/* SKELETON · SumSnoc
  1. Sum peels off the LAST element. Since |s[..i + 1]| = i + 1 > 0, the verifier unfolds
     Sum(s[..i + 1]) one level by itself, to Sum of "s[..i + 1] without its last element" plus
     s[i]. Write that shorter sequence out: it is a slice of a slice.                        R1
  2. One extensionality step: assert that this slice of a slice equals s[..i]. Then the
     unfolded Sum is Sum(s[..i]) + s[i], the ensures.                                        R1
  Checkpoints. With the empty body: "a postcondition could not be proved on this return path"
  on the ensures.
*/

// BEGIN SPEC
ghost function Sum(s: seq<int>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

lemma SumSnoc(s: seq<int>, i: int)
  requires 0 <= i < |s|
  ensures Sum(s[..i + 1]) == Sum(s[..i]) + s[i]
// END SPEC
{
  assert s[..i + 1][..i] == s[..i];
}

/* SKELETON · SumArray
  1. Start t at 0; one loop: for i := 0 to a.Length.                                         W1
  2. One invariant, the running total: t is Sum of the part already scanned,
     t == Sum(a[..i]).                                                                       W1
  3. In the body: call SumSnoc on the array's contents a[..] at i, so that Sum(a[..i + 1])
     unfolds to Sum(a[..i]) + a[i]; then add a[i] to t.                                      R2
  4. After the loop, the invariant at i = a.Length is about a[..a.Length]; one extensionality
     step turns it into the ensures, about a[..].                                            R3
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return path"
  on the ensures. Without the SumSnoc call: "this invariant could not be proved to be maintained
  by the loop" on the invariant. Without the step after the loop: the postcondition error again.
*/
// BEGIN SPEC
method SumArray(a: array<int>) returns (t: int)
  ensures t == Sum(a[..])
// END SPEC
{
  t := 0;
  for i := 0 to a.Length
    invariant t == Sum(a[..i])
  {
    SumSnoc(a[..], i);
    t := t + a[i];
  }
  assert a[..a.Length] == a[..];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold Sum(s[..i+1]) by hand: which sequence does the recursive call see? Compare the two
    probes of R1.
H2. That sequence is a slice of a slice; SumSnoc needs one R1 assert naming it. SumArray is W1
    with Sum for Count and prefixes a[..i] for windows a[0..j]: a running total, a call of
    SumSnoc on a[..] at i in the body (R2), and the R3 step after the loop.
H3. assert s[..i + 1][..i] == s[..i];      loop invariant t == Sum(a[..i])
*/
