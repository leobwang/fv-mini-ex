// M033 | Map and filter | 10-15 min | higher-order functions, seq lemmas
// GOAL
//   MapSeq(f, s) applies f to every element of s; the given Filter(p, s) keeps the elements of s
//   that satisfy p, in order. Write MapSeq, then prove that Filter keeps only elements of s
//   satisfying p, and that it distributes over concatenation. Both lemmas are {:induction false}:
//   Dafny's automatic induction is off, so each proof calls the lemma itself on a shorter sequence.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

/* SKELETON · MapSeq
  1. The body is one seq comprehension: length |s|, element i is f applied to s[i]. Its lambda
     indexes s, so it needs a `requires` that puts i in range (as in R1). Both ensures then
     follow by themselves.                                                                    R1
  Checkpoint. Without the lambda's `requires`: one error, "index out of range", on s[i].
*/

// BEGIN SPEC
function MapSeq<T, U>(f: T -> U, s: seq<T>): seq<U>
  ensures |MapSeq(f, s)| == |s|
  ensures forall i :: 0 <= i < |s| ==> MapSeq(f, s)[i] == f(s[i])
// END SPEC
{
  seq(|s|, i requires 0 <= i < |s| => f(s[i]))
}

/* SKELETON · FilterSound
  1. Induction on s (R2, W1): if s is non-empty, call FilterSound on s[1..]. Filter(p, s)
     unfolds one step by itself; membership in [s[0]] + rest, and "in s[1..] implies in s", the
     verifier knows. What it lacks is the statement for s[1..].                               R2
  Checkpoint. Without the recursive call: one error, "a postcondition could not be proved on
  this return path", on the ensures.
*/

// BEGIN SPEC
function Filter<T>(p: T -> bool, s: seq<T>): seq<T>
{
  if |s| == 0 then []
  else if p(s[0]) then [s[0]] + Filter(p, s[1..])
  else Filter(p, s[1..])
}

lemma {:induction false} FilterSound<T>(p: T -> bool, s: seq<T>)
  ensures forall x :: x in Filter(p, s) ==> x in s && p(x)
// END SPEC
{
  if |s| > 0 {
    FilterSound(p, s[1..]);
  }
}

/* SKELETON · FilterConcat
  1. Induction on a, the argument Filter peels first: split on whether a is empty.            R2
  2. a empty: a + b is b, one extensionality assert (R4's shape).                             R4
  3. a non-empty: Filter(p, a + b) unfolds by itself to a step on (a + b)[0] and a recursive
     part on (a + b)[1..]. Rewrite that tail as "the tail of a, then b" with one
     extensionality assert (R3's shape), then call FilterConcat on a[1..] and b (as in W2).   R3, R2
  Checkpoints. Without the step 2 assert: one error, "a postcondition could not be proved on
  this return path", on the ensures (the then-branch). Without the step 3 assert, or without the
  step 3 call: the same error, on the else-branch.
*/

// BEGIN SPEC
lemma {:induction false} FilterConcat<T>(p: T -> bool, a: seq<T>, b: seq<T>)
  ensures Filter(p, a + b) == Filter(p, a) + Filter(p, b)
// END SPEC
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    FilterConcat(p, a[1..], b);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. MapSeq is a seq comprehension (R1). Both lemmas are inductions on the first seq argument
    (R2). What is (a + b)[1..] when a is non-empty (R3)? And a + b when a is empty (R4)?
H2. MapSeq: the R1 comprehension with f(s[i]) as the element. FilterSound: one recursive call on
    s[1..] when s is non-empty (R2, W1). FilterConcat: split on |a| == 0; empty: the R4 assert;
    non-empty: the R3 assert for a + b, then the recursive call on a[1..] (W2).
H3. The comprehension's lambda starts `i requires 0 <= i < |s| =>`.
    FilterConcat, a non-empty: assert (a + b)[1..] == a[1..] + b; FilterConcat(p, a[1..], b);
*/
