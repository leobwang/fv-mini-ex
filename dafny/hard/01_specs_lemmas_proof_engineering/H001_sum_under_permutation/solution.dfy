// H001 | Sum is invariant under permutation | 40-75 min | multiset, such-that :|, seq lemma library, induction on two sequences, extensionality, milestones
// GOAL
//   Prove SumPerm: sequences with the same multiset (bag: each value counted, order forgotten)
//   have the same Sum (M001's, peeling s[0]); then SumSwap (swapping s[i], s[j] keeps Sum) from it.
//   {:induction false} on SumPerm turns automatic induction off: the recursive call is yours.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used.

/* SKELETON · SumPerm
  Induction on s. The second argument of the recursive call is NOT t[1..]: it is t with one
  copy of s[0] cut out, wherever in t it sits. The milestones below the lemma do the side work.
  1. s empty: nothing to write. Both bags are empty, so t is empty too, and the verifier sees it.
  2. s non-empty: s[0] occurs somewhere in t. The verifier does not get that from the bag
     equation until a membership in a bag is asked for (milestone HeadIn).               R1
  3. Give that position a name: var j :| 0 <= j < |t| && t[j] == s[0];                  R2
  4. Cut entry j out of t: r = t[..j] + t[j + 1..]. Its bag is t's bag minus one copy of
     t[j] (milestone MultisetRemove: write t as three pieces, R3's step with the element in
     the middle).                                                                       R3
  5. The tails have equal bags. s[1..]'s bag is s's bag minus one copy of s[0] once s is
     written as [s[0]] + s[1..] (R3's step at the front). Keep both bags in this difference
     form: for bags A, B, "A + multiset{x} == B + multiset{x}" does not give "A == B".  R3, R4
  6. The induction hypothesis: SumPerm at s[1..] and r (as in W1).                      W1
  7. Sum(t) is t[j] plus Sum(r) (milestone SumRemove, as in M001 W2: write t as three pieces
     RIGHT-associated, t[..j] + ([t[j]] + t[j + 1..]), then SumConcat twice; SumConcat is
     M001's lemma again). The left-associated split needs a third SumConcat call.
  Checkpoints. Without step 2: "cannot establish the existence of LHS values that satisfy the
  such-that predicate", at the var j :| line. Without step 4 or the assert of step 5: "a
  precondition for this call could not be proved", at the recursive call. Without step 6 or
  step 7: "a postcondition could not be proved on this return path", at the { of the if
  (related location: SumPerm's ensures). MultisetRemove stated as a sum (... + multiset{t[j]}
  == multiset(t)): the precondition error again, until an R4 step. SumRemove with the
  left-associated split t[..j] + [t[j]] + t[j + 1..] and only two SumConcat calls:
  "Verification out of resource (SumRemove)", at the lemma's name.
*/

// BEGIN SPEC
function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) }

lemma {:induction false} SumPerm(s: seq<int>, t: seq<int>)
  requires multiset(s) == multiset(t)
  ensures Sum(s) == Sum(t)
// END SPEC
{
  if |s| > 0 {
    HeadIn(s, t);
    var j :| 0 <= j < |t| && t[j] == s[0];
    MultisetRemove(t, j);
    assert s == [s[0]] + s[1..];
    SumPerm(s[1..], t[..j] + t[j + 1..]);
    SumRemove(t, j);
  }
}

// MILESTONE (optional: change or delete)
lemma HeadIn(s: seq<int>, t: seq<int>)
  requires |s| > 0 && multiset(s) == multiset(t)
  ensures exists j :: 0 <= j < |t| && t[j] == s[0]
{
  assert s[0] in multiset(s);
}

// MILESTONE (optional: change or delete)
lemma MultisetRemove(t: seq<int>, j: int)
  requires 0 <= j < |t|
  ensures multiset(t[..j] + t[j + 1..]) == multiset(t) - multiset{t[j]}
{
  assert t == t[..j] + [t[j]] + t[j + 1..];
}

// MILESTONE (optional: change or delete)
lemma SumRemove(t: seq<int>, j: int)
  requires 0 <= j < |t|
  ensures Sum(t) == t[j] + Sum(t[..j] + t[j + 1..])
{
  assert t == t[..j] + ([t[j]] + t[j + 1..]);
  SumConcat(t[..j], [t[j]] + t[j + 1..]);
  SumConcat(t[..j], t[j + 1..]);
}

// MILESTONE (optional: change or delete)
lemma SumConcat(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
{
  if |a| > 0 {
    assert (a + b)[1..] == a[1..] + b;
    SumConcat(a[1..], b);
  } else {
    assert a + b == b;
  }
}

/* SKELETON · SumSwap
  1. A corollary: call SumPerm at the swapped sequence and s (either order). Its requires,
     "the swap keeps the bag", the verifier knows by itself for a sequence update.    R5, W2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", at the {
  of SumSwap (related location: its ensures).
*/

// BEGIN SPEC
lemma SumSwap(s: seq<int>, i: int, j: int)
  requires 0 <= i < |s| && 0 <= j < |s|
  ensures Sum(s[i := s[j]][j := s[i]]) == Sum(s)
// END SPEC
{
  SumPerm(s[i := s[j]][j := s[i]], s);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on s, but let the second argument follow s[0]: where in t does s[0] sit, and what is
    left of t without it? (R1, R2.) SumSwap is one line once SumPerm holds (W2).
H2. HeadIn, then R2's :| to name the position j. Let r = t[..j] + t[j + 1..]. MultisetRemove gives
    r's bag in the difference form; R3's step at the front gives s[1..]'s bag in the same form, so
    the two are equal with no cancellation (R4). Recurse on s[1..] and r as in W1, then close with
    SumRemove(t, j). The milestones: HeadIn is R1's step, MultisetRemove R3's, SumRemove M001's W2.
H3. The key lines of SumPerm: var j :| 0 <= j < |t| && t[j] == s[0]; (after HeadIn) and the
    induction hypothesis SumPerm(s[1..], t[..j] + t[j + 1..]); (after the bags of both tails).
    SumRemove's split: assert t == t[..j] + ([t[j]] + t[j + 1..]);
*/
