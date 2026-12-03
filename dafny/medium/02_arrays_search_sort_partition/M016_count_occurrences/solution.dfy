// M016 | Count occurrences | 10-15 min | spec function, helper lemma, seq append [R06]
// GOAL
//   Count how often x occurs in the array. Count is a ghost function (specs, invariants, asserts
//   and lemmas only; the method's code cannot call it). It recurses from the FRONT; a loop from the
//   left grows a prefix at the BACK, so you need a lemma about Count(s + [y], x), for a sequence s
//   and one element y appended at its end.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CountOccurrences
  1. A helper lemma (outside the spec) for one element appended at the BACK, by induction on s:
       Count(s + [y], x) == Count(s, x) + (1 if y == x, else 0)                            R2
     Case |s| > 0: Count unfolds at the FRONT, so first make (s + [y])[1..] the sequence
     s[1..] + [y] with an extensionality step (R1 with t = [y]), then call the lemma on
     s[1..] (the induction hypothesis). W1 is the same plan for Sum and any t.            R1, R2
  2. c starts at 0; one loop for i := 0 to a.Length. Invariant: c counts x in the part
     already scanned, c == Count(a[..i], x).                                               W2
  3. In the body: rewrite the prefix a[..i + 1] as a[..i] + [a[i]], call the lemma at a[..i]
     and a[i], then add 1 to c when a[i] == x.                                         R4, R3
  4. After the loop the invariant speaks about a[..a.Length]; one extensionality step
     makes that a[..], as at the end of W2.                                                W2
  Checkpoints. Without the R4 step, or without the lemma call: one error, "this invariant could
  not be proved to be maintained by the loop", on the invariant. Without the extensionality step
  inside the lemma: "a postcondition could not be proved on this return path", on the lemma's
  ensures. Without the step of 4: the same message, on the method's ensures. Without the lemma's
  recursive call it still verifies (Dafny inducts on s by itself); with {:induction false} on the
  lemma, it fails on the lemma's ensures, as R2 shows.
*/

// BEGIN SPEC
ghost function Count(s: seq<int>, x: int): nat
{
  if |s| == 0 then 0 else (if s[0] == x then 1 else 0) + Count(s[1..], x)
}

method CountOccurrences(a: array<int>, x: int) returns (c: nat)
  ensures c == Count(a[..], x)
// END SPEC
{
  c := 0;
  for i := 0 to a.Length
    invariant c == Count(a[..i], x)
  {
    assert a[..i + 1] == a[..i] + [a[i]];
    CountSnoc(a[..i], a[i], x);
    if a[i] == x { c := c + 1; }
  }
  assert a[..a.Length] == a[..];
}

lemma CountSnoc(s: seq<int>, y: int, x: int)
  ensures Count(s + [y], x) == Count(s, x) + (if y == x then 1 else 0)
{
  if |s| > 0 {
    assert (s + [y])[1..] == s[1..] + [y];
    CountSnoc(s[1..], y, x);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write the loop with invariant c == Count(a[..i], x), as in W2, and see which step fails: the
    body needs Count of a prefix grown at the BACK (R4), but Count unfolds at the FRONT.
H2. State a helper lemma about Count(s + [y], x) and prove it by induction on s, as W1 does for
    Sum: in the case |s| > 0, the R1 step with t = [y], then the recursive call on s[1..] (R2).
    In the loop body: the R4 step, then call the lemma at a[..i] and a[i] (R3).
H3. lemma CountSnoc(s: seq<int>, y: int, x: int)
      ensures Count(s + [y], x) == Count(s, x) + (if y == x then 1 else 0)
    (case |s| > 0: assert (s + [y])[1..] == s[1..] + [y]; then CountSnoc(s[1..], y, x);)
*/
