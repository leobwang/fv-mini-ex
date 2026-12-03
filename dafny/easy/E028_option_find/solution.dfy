// E028 | Find with Option | 2-3 min | generic datatype, Option
// GOAL
//   Return Some(i) with s[i] == x, or None when x does not occur in s.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Find
  1. One if-then-else expression with three cases on s. Empty s: the answer is None (nothing
     occurs in the empty sequence).                                                         R1
  2. The head s[0] is x: the answer is Some of the index 0.                                  R1
  3. Otherwise recurse on the tail s[1..] and match on its answer.                           R2
       case None:    the call's ensures give x !in s[1..]; with s[0] != x that is x !in s,
                     so the answer is None.                                                 R3
       case Some(i): i is an index into s[1..], and s[1..][i] is s[i + 1], so the answer
                     is Some of i shifted by one.                                           R3
     Inside each case, the recursive call's ensures are what you can rely on about its
     answer (the verifier unfolds the body only one level), as in W1.                       W1
  Checkpoints. The stub None: one error, "a postcondition could not be proved on this return
  path", at None, related location x !in s (the second ensures). Without step 2: the same
  error at the None of case None (s[0] may be x). Step 3 answering Some(i), unshifted: the
  same error at Some(i), related location s[Find(s, x).value] == x (the first ensures). Step
  3 written with .Some? and .value instead of match: still verifies.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

function Find(s: seq<int>, x: int): Option<nat>
  ensures Find(s, x).Some? ==> Find(s, x).value < |s| && s[Find(s, x).value] == x
  ensures Find(s, x).None? ==> x !in s
// END SPEC
{
  if |s| == 0 then None
  else if s[0] == x then Some(0)
  else match Find(s[1..], x)
    case None => None
    case Some(i) => Some(i + 1)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Recurse on the tail s[1..] (R3). An index into s[1..] is off by one from an index into s.
H2. Three cases: empty (None, R1), head is x (Some, R1), otherwise match on the tail's answer
    (R2, W1): None stays None (R3), a found index is shifted by one.
H3. ... else match Find(s[1..], x) case None => None case Some(i) => Some(i + 1)
*/
