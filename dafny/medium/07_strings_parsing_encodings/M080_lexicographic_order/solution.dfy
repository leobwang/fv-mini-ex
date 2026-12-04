// M080 | Lexicographic order on strings | 15-20 min | string, ghost predicate, induction on three strings, common-prefix loop
// GOAL
//   Lt(s, t) is the strict dictionary order: "" is below every non-empty string and nothing is
//   below ""; otherwise the first characters decide (x < y on chars compares their codes), and
//   when they are equal the rest does. Prove Trans (Lt is transitive). It carries
//   {:induction false}: Dafny's automatic induction would prove it alone, so here the induction
//   hypothesis is a call you write. Review rule (./check cannot enforce it): every lemma you add
//   carries {:induction false} too, and no other {:induction ...} attribute appears. Otherwise
//   automatic induction proves a copy of Trans, or a lemma about a recursive comparison
//   function, with an empty body, and both holes are skipped.
//   Then write Compare with one loop over the common prefix of s and t. r < 0, r == 0, r > 0
//   mean s below t, s equal to t, s above t; as exactly one of them holds, Compare also proves
//   that Lt is total and asymmetric. Lt is ghost: code cannot call it, so Compare compares
//   characters.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Trans
  1. Induction on all three strings at once, one character per step. Split on whether a, b and
     c start with the same character. Lt(a, b) and Lt(b, c) give |b| > 0 and |c| > 0, but a may
     be empty.                                                                                 R1
  2. When the first characters are not all equal, the first characters already decide Lt(a, c)
     (or a is empty). Dafny unfolds Lt one level by itself: nothing to write.                  R1
  3. When a[0] == b[0] == c[0]: the induction hypothesis, Trans called on the three tails
     a[1..], b[1..], c[1..]. Its requires hold there because Lt unfolds one level (as in W1). R2, W1
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location ensures Lt(a, c), and in Lt's body the last ||, the case of equal first
  characters, whose rest needs Lt on the tails.
  The call under `if |a| > 0` alone: four "a precondition for this call could not be proved"
  (when the first characters differ, the tails need not be ordered). With no if at all: the
  same four, plus "lower bound out of range" on a[1..].
*/

// BEGIN SPEC
ghost predicate Lt(s: string, t: string)
{
  |t| > 0 && (|s| == 0 || s[0] < t[0] || (s[0] == t[0] && Lt(s[1..], t[1..])))
}

lemma {:induction false} Trans(a: string, b: string, c: string)
  requires Lt(a, b) && Lt(b, c)
  ensures Lt(a, c)
// END SPEC
{
  if |a| > 0 && a[0] == b[0] && b[0] == c[0] {
    Trans(a[1..], b[1..], c[1..]);
  }
}

/* SKELETON · Compare
  1. One index i (start 0) and one while loop that moves it over the common prefix: it runs
     while i is inside both strings and s[i] == t[i]. Put the two bound tests first in the
     guard: && is checked left to right, so s[i] is read only when i < |s|.                   R3
  2. Four invariants:
       i stays inside both strings:        i <= |s| && i <= |t|                                R3
         (the slices s[..i] and s[i..] in the next ones need it)
       the part already passed is common:  s[..i] == t[..i]                                    R4
       the whole strings compare as the rest does, once per direction:
                                           Lt(s, t) <==> Lt(…, …), and the same for Lt(t, s)   R5
     The body is i := i + 1 and needs no step: Lt unfolds one level at equal first characters.
  3. After the loop, an if-chain in this order: both strings used up (r := 0); only s used up
     (r := -1); only t used up (r := 1); otherwise s[i] != t[i] and the smaller character
     decides. Each case is one unfolding of Lt at the suffixes from i: nothing to add.         R1, W2
  Checkpoints. Without the bound invariant: five errors on the slices in the other invariants
  ("upper bound below lower bound or above length of sequence", "lower bound out of range").
  Without the common-prefix invariant: "a postcondition could not be proved on this return
  path", related location ensures r == 0 <==> s == t. Without the Lt(s, t) invariant: the same
  error on ensures r < 0 <==> Lt(s, t); without the Lt(t, s) one: on ensures r > 0 <==> Lt(t, s).
  The guard written s[i] == t[i] && i < |s| && i < |t|: four "index out of range" on it.
*/

// BEGIN SPEC
method Compare(s: string, t: string) returns (r: int)
  ensures r < 0 <==> Lt(s, t)
  ensures r == 0 <==> s == t
  ensures r > 0 <==> Lt(t, s)
// END SPEC
{
  var i := 0;
  while i < |s| && i < |t| && s[i] == t[i]
    invariant i <= |s| && i <= |t|
    invariant s[..i] == t[..i]
    invariant Lt(s, t) <==> Lt(s[i..], t[i..])
    invariant Lt(t, s) <==> Lt(t[i..], s[i..])
  {
    i := i + 1;
  }
  if i == |s| && i == |t| {
    r := 0;
  } else if i == |s| {
    r := -1;
  } else if i == |t| {
    r := 1;
  } else if s[i] < t[i] {
    r := -1;
  } else {
    r := 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Trans is an induction on the three tails, needed only when all three first characters are
    equal (R1, R2, W1). Compare is one loop over the common prefix that carries the facts about
    the whole strings over to the suffixes that remain (R5, W2).
H2. Trans: one if, one recursive call. Compare: four invariants, a bound (R3), the common prefix
    (R4) and two "whole vs suffix" equivalences for Lt, one per direction (R5); then the if-chain
    of SKELETON step 3.
H3. Trans:    if |a| > 0 && a[0] == b[0] && b[0] == c[0] { Trans(a[1..], b[1..], c[1..]); }
    Compare:  while i < |s| && i < |t| && s[i] == t[i]
                invariant i <= |s| && i <= |t|
                invariant s[..i] == t[..i]
                invariant Lt(s, t) <==> Lt(s[i..], t[i..])
                invariant Lt(t, s) <==> Lt(t[i..], s[i..])
*/
