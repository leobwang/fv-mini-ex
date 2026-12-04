// E096 | Starts with | 2-3 min | sequence prefix <=, induction on a string, differing index
// GOAL
//   A string is a seq<char>. StartsWith(p, s) is the character-by-character test a library
//   writes: p is empty, or s is nonempty, both first characters agree and StartsWith holds of
//   the rests p[1..] and s[1..]. Prove that it agrees with Dafny's prefix operator p <= s
//   (|p| <= |s| and the first |p| characters of s are p), then refute one concrete prefix. The
//   first lemma carries {:induction false}, which stops Dafny from proving it by an induction of
//   its own (the empty body would already pass), so you write the recursive call yourself.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · StartsWithIsPrefix
  1. StartsWith recurses on the tails of BOTH strings, so the induction does too: when p and s
     are both nonempty, call this lemma on p[1..] and s[1..] (the induction hypothesis).       R2, W1
  2. Nothing else. When p or s is empty, StartsWith and <= are decided by the lengths alone.
     In the call's case the verifier knows by itself that p <= s means "first characters
     agree and p[1..] <= s[1..]", so the hypothesis closes the goal.                          R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", with the ensures as related location. The call guarded only by |p| > 0: "lower bound
  out of range" at s[1..]. The call on (p[1..], s): the same postcondition error. The call on
  (p, s): "cannot prove termination; try supplying a decreases clause".
*/

// BEGIN SPEC
predicate StartsWith(p: string, s: string)
{
  |p| == 0 || (|s| > 0 && p[0] == s[0] && StartsWith(p[1..], s[1..]))
}

lemma {:induction false} StartsWithIsPrefix(p: string, s: string)
  ensures StartsWith(p, s) <==> p <= s
// END SPEC
{
  if |p| > 0 && |s| > 0 {
    StartsWithIsPrefix(p[1..], s[1..]);
  }
}

/* SKELETON · NotPrefix
  1. The lengths do not rule it out (2 <= 3), so name a position where the two strings
     differ: one assert that compares the characters there.                                  R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", with the
  ensures as related location. Comparing at index 0 instead ('b' and 'b'): only "assertion might
  not hold". The failed assert is then assumed, so the postcondition is not reported.
*/

// BEGIN SPEC
lemma NotPrefix()
  ensures !("ba" <= "bca")
// END SPEC
{
  assert "ba"[1] != "bca"[1];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. StartsWith peels the first character off both strings; induct the same way (R2). For
    NotPrefix: where do "ba" and "bca" first differ (R3)?
H2. StartsWithIsPrefix: in the case where both strings are nonempty, one call of the lemma on
    both tails, as W1 does for Comparable. NotPrefix: one assert of a differing character (R3).
H3. if |p| > 0 && |s| > 0 { StartsWithIsPrefix(p[1..], s[1..]); }
    assert "ba"[1] != "bca"[1];
*/
