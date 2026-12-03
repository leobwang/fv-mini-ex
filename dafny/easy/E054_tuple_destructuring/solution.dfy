// E054 | Split and rotate with a tuple | 2-3 min | tuple, tuple destructuring, let expression
// GOAL
//   SplitAt(s, k) returns a pair (l, r) of sequences: l is the first k elements of s and r is the
//   rest ("l + r == s and |l| == k"). Rotate(s, k) returns s with its first k elements moved to
//   the end. Write Rotate with one call to SplitAt, naming both parts at once: var (l, r) := ….
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · SplitAt
  1. The body is one expression: a tuple literal (first, second). The first component is the
     prefix of s of length k, the second is the rest of s.                                   R1
  Checkpoints. The stub ([], []): one error, "a postcondition could not be proved on this
  return path", pointing at l + r == s in the ensures. The two components swapped: that error
  twice, once at l + r == s and once at |l| == k.
*/

// BEGIN SPEC
function SplitAt(s: seq<int>, k: nat): (seq<int>, seq<int>)
  requires k <= |s|
  ensures var (l, r) := SplitAt(s, k); l + r == s && |l| == k
// END SPEC
{
  (s[..k], s[k..])
}

/* SKELETON · Rotate
  1. Call SplitAt(s, k) once and name both components: var (l, r) := SplitAt(s, k);.
     Afterwards the verifier knows SplitAt's ensures about l and r.                          R1, W1
  2. Assign t from the two parts, in the order the ensures asks for.                          W1
  Checkpoints. Only step 1: "out-parameter 't' … might be uninitialized at this return
  point", plus "a postcondition could not be proved on this return path" on the ensures.
  The parts joined in the wrong order, t := l + r;: only the postcondition error.
*/

// BEGIN SPEC
method Rotate(s: seq<int>, k: nat) returns (t: seq<int>)
  requires k <= |s|
  ensures t == s[k..] + s[..k]
// END SPEC
{
  var (l, r) := SplitAt(s, k);
  t := r + l;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SplitAt's body is a pair of two slices of s (R1). In Rotate's result, which part comes first?
H2. Rotate: call SplitAt once and destructure the pair into two names (R1), as W1 does with
    DivMod10; then join the two parts.
H3. var (l, r) := SplitAt(s, k);   and SplitAt's body is (s[..k], …).
*/
