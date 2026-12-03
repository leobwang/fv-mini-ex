// M001 | Sum of a concatenation | 8-12 min | seq induction, extensionality
// GOAL
//   Sum recurses from the front. Prove Sum(a + b) == Sum(a) + Sum(b) (Sum of a concatenation),
//   then use that to peel the LAST element instead.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · SumConcat
  1. Induction on a, the argument Sum peels: split on |a| > 0 (an if with an else).            R1
  2. a non-empty: Sum(a + b) unfolds by itself to (a + b)[0] + Sum((a + b)[1..]). Rewrite that
     tail as "the tail of a, then b" with one extensionality assert (as in R2, W1).            R2
  3. Then the induction hypothesis: call SumConcat on the shorter first argument.              R1
  4. a empty: a + b is just b, one more extensionality assert (R3's shape, empty on the left,
     as in W1's n = 0 case).                                                                 R3, W1
  Checkpoints. Without the step 2 assert: one error, "a postcondition could not be proved on this
  return path", on the `if |a| > 0` branch (related location: the ensures). Without the step 4
  assert: the same error, on the else branch.
  Without the step 3 call: it still verifies. SumConcat has no {:induction false}, so Dafny's
  automatic induction supplies the hypothesis; the two asserts are what it cannot find.
*/

// BEGIN SPEC
function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }

lemma SumConcat(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
// END SPEC
{
  if |a| > 0 {
    assert (a + b)[1..] == a[1..] + b;
    SumConcat(a[1..], b);
  } else {
    assert a + b == b;
  }
}

/* SKELETON · SumLast
  1. Sum peels the FIRST element, but this statement peels the last. Write s as "all but the
     last element" + "a one-element sequence" with one extensionality assert (as in R4, W2).  R4
  2. Call SumConcat at those two pieces; Sum of a one-element sequence is known by itself.
  Checkpoints. Without the step 1 assert, or without the step 2 call: one error, "a
  postcondition could not be proved on this return path", on the ensures.
*/

// BEGIN SPEC
lemma SumLast(s: seq<int>)
  requires |s| > 0
  ensures Sum(s) == Sum(s[..|s| - 1]) + s[|s| - 1]
// END SPEC
{
  assert s == s[..|s| - 1] + [s[|s| - 1]];
  SumConcat(s[..|s| - 1], [s[|s| - 1]]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SumConcat is an induction on a (R1). What is (a + b)[1..] when a is non-empty (R2)? And
    what is a + b when a is empty (R3)?
H2. SumConcat: in the non-empty case the R2 assert for a + b, then the call on a[1..]; in the
    empty case the R3 assert. SumLast: the R4 assert that splits off the last element as a
    one-element sequence, then call SumConcat at the two pieces (as in W2).
H3. assert (a + b)[1..] == a[1..] + b; SumConcat(a[1..], b);   (else: assert a + b == b;)
    assert s == s[..|s| - 1] + [s[|s| - 1]];
*/
