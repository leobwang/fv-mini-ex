// H053 | KMP prefix function | 60-120 min | string, border, KMP prefix function, frozen code with lemma hooks, nested loops, restated invariant, candidate invariant, forall statement, trigger, milestones
// GOAL
//   A border of a string t is a string that is both a prefix and a suffix of t. IsBorder(t, k)
//   says t has one of length k: k <= |t| and t[..k] == t[|t| - k..] (as in M090). A proper
//   border is shorter than t. LongestProperBorder(t, v) says v is the length of the longest
//   proper border of t: v < |t|, v is a border, and no length strictly between v and |t| is one.
//   The prefix function of s is the array pi with pi[i] = the length of the longest proper
//   border of s[..i + 1], the first i + 1 characters (0-indexed, so pi[0] = 0). Example:
//   s = "aabaaab" gives pi = [0, 1, 0, 1, 2, 2, 3].
//   PrefixFunction's code is the Knuth-Morris-Pratt (KMP) algorithm, and it is frozen. For each
//   i >= 1 it starts from j = pi[i - 1], the longest proper border of s[..i], and falls back
//   with j := pi[j - 1] to shorter and shorter borders until the character after the border
//   matches the new one, s[j] == s[i], or j == 0. Then pi[i] is j + 1 on a match, else 0.
//   Your part: (1) the invariants of both loops, on the two open lines inside the frozen body;
//   (2) the HOOKs Fallback and Final, which the frozen code calls: keep their names and
//   parameters, and write their requires/ensures and their proofs; (3) the MILESTONEs
//   BorderOfBorder and Extend (Extend is M090's lemma: paste your proof).
//   Trigger: a forall over IsBorder(s[..i + 1], k) has no trigger, because a trigger may not
//   contain arithmetic such as i + 1, and Dafny's warning fails the file. Name the slice first
//   (ghost var t := s[..i + 1];) or write {:trigger IsBorder(s[..i + 1], k)}.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. The HOOKs and
//   MILESTONEs after it are holes too; the SKELETON says where each one is used.

// BEGIN SPEC
predicate IsBorder(t: string, k: nat) { k <= |t| && t[..k] == t[|t| - k..] }

predicate LongestProperBorder(t: string, v: nat)
{
  v < |t| && IsBorder(t, v) && forall k :: v < k < |t| ==> !IsBorder(t, k)
}
// END SPEC

/* SKELETON · PrefixFunction
  The frozen body has two open lines: the outer for loop's invariants and the inner while
  loop's. Nothing else in the method changes; all proof steps go into the hooks.
  1. Outer loop, one invariant: every entry already written is right (the second ensures, with
     the bound |s| replaced by i). It holds on entry from pi[0] := 0, with no step.         R2
  2. Inner loop, three invariants, by role:
       where j is:      j is a border of s[..i], and shorter than i;
       what failed:     every LONGER border of s[..i] (a length between j and i that is a
                        border) has been tried: the character after it is not s[i]. Only
                        borders count, as only even positions count in R3;                    R3
       the outer one:   step 1's invariant again. The inner loop calls a lemma, so it
                        forgets pi.                                                           R2
     Termination needs no decreases: Dafny guesses the measure j, and pi[j - 1] < j follows
     from the restated outer invariant at q = j - 1.
  3. The hook Fallback(s, i, j, j2) runs before the jump, with j2 = pi[j - 1]. Its requires:
     what the inner loop knows at the call (its invariants and its guard, and the outer
     invariant at q = j - 1 written with j2). Its ensures: what the first two inner invariants
     need after j := j2. The proof is the KMP insight: the jump skips no border of s[..i],
     because a border of s[..i] longer than j2 and shorter than j would be a border of s[..j]
     (BorderOfBorder), longer than its longest proper one. One forall statement over the
     skipped lengths, one BorderOfBorder call per length, and one prefix-of-a-prefix assert
     (M090's R1) before it.                                                               R1, R4
  4. The hook Final(s, i, j, r) runs after the inner loop, with r the new entry. Its
     requires: the first two inner invariants, the negated guard, and r's definition. Its
     ensures: the entry is right. The proof, with Extend (a border of s[..i + 1] of length
     k > 0 is a border of s[..i] of length k - 1 followed by s[i]): no length between r and
     i + 1 is a border of s[..i + 1] (a forall statement over a NAMED slice, one Extend call
     per length), and r is one (Extend at r, when r > 0).                                 R1, R4
  5. The MILESTONEs. BorderOfBorder: one prefix-of-a-prefix assert. Extend: M090's three.
  Checkpoints, measured on the solution. Without the outer invariant restated in the inner
  loop: "this invariant could not be proved to be maintained by the loop" on the outer
  invariant, and "a precondition for this call could not be proved" at the Fallback call,
  three times, each pointing at the requires that mentions j2. Without "where j is", or
  without "what failed": that precondition error at the Fallback call and at the Final call,
  pointing at the requires that the missing invariant supplied. Without the outer invariant:
  "a postcondition could not be proved on this return path" on the second ensures, and "this
  loop invariant could not be proved on entry" on every inner invariant (twice on the one
  with &&: Dafny splits an invariant at its top-level && and reports each half). In Fallback
  without the assert: "possible violation of postcondition of forall statement", and the
  postcondition error on the ensures that j2 is a border of s[..i]. Without the
  BorderOfBorder call: only the forall error. In Final without the Extend call in the forall:
  the forall error; without the Extend call at r: the postcondition error on ensures
  LongestProperBorder(s[..i + 1], r). The forall over s[..i + 1] instead of a named slice:
  "Warning: Could not find a trigger for this quantifier", and the file fails.
  BorderOfBorder without its assert: the postcondition error.
*/

// BEGIN SPEC
method PrefixFunction(s: string) returns (pi: array<nat>)
  ensures pi.Length == |s|
  ensures forall i :: 0 <= i < |s| ==> LongestProperBorder(s[..i + 1], pi[i])
{
  pi := new nat[|s|];
  if |s| == 0 { return; }
  pi[0] := 0;
  for i := 1 to |s|
// END SPEC
    invariant forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q])
// BEGIN SPEC
  {
    var j: nat := pi[i - 1];
    while j > 0 && s[j] != s[i]
// END SPEC
      invariant j < i && IsBorder(s[..i], j)
      invariant forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
      // WHY: the inner loop calls a lemma, so Dafny forgets pi's cells unless restated (R2).
      invariant forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q])
// BEGIN SPEC
    {
      Fallback(s, i, j, pi[j - 1]);
      j := pi[j - 1];
    }
    var r := if s[j] == s[i] then j + 1 else 0;
    Final(s, i, j, r);
    pi[i] := r;
  }
}
// END SPEC

// HOOK (required: the frozen code calls it; keep its name and parameters)
// Called just before the jump j := pi[j - 1], with j2 = pi[j - 1]. Write its contract and proof.
lemma Fallback(s: string, i: nat, j: nat, j2: nat)
  requires 0 < j < i < |s|
  requires IsBorder(s[..i], j) && LongestProperBorder(s[..j], j2)
  requires forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
  requires s[j] != s[i]
  ensures IsBorder(s[..i], j2)
  ensures forall k :: j2 < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
{
  assert s[..i][..j] == s[..j];
  forall k | j2 < k < j
    ensures !IsBorder(s[..i], k)
  {
    BorderOfBorder(s[..i], j, k);
  }
}

// HOOK (required: the frozen code calls it; keep its name and parameters)
// Called after the inner loop, with r the value about to be stored in pi[i]. Write its contract
// and proof.
lemma Final(s: string, i: nat, j: nat, r: nat)
  requires 0 <= j < i < |s|
  requires IsBorder(s[..i], j)
  requires forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
  requires j == 0 || s[j] == s[i]
  requires r == (if s[j] == s[i] then j + 1 else 0)
  ensures LongestProperBorder(s[..i + 1], r)
{
  // WHY: a quantifier over IsBorder(s[..i + 1], k) has no trigger (arithmetic); name the slice.
  ghost var t := s[..i + 1];
  forall k | r < k < |t|
    ensures !IsBorder(t, k)
  {
    Extend(s, i, k);
  }
  if r > 0 { Extend(s, i, r); }
}

// MILESTONE (optional: change or delete)
// A border of a border: for k <= j, where j is a border length of t, the length k is a border
// of t exactly when it is a border of t's first j characters.
lemma BorderOfBorder(t: string, j: nat, k: nat)
  requires IsBorder(t, j) && k <= j
  ensures IsBorder(t, k) <==> IsBorder(t[..j], k)
{
  assert t[..j][..k] == t[..k];
}

// MILESTONE (optional: change or delete)
// M090's Extend: a border of s[..i + 1] grows from a border of s[..i] by one matching character.
lemma Extend(s: string, i: nat, k: nat)
  requires 0 < k <= i < |s|
  ensures IsBorder(s[..i + 1], k) <==> IsBorder(s[..i], k - 1) && s[k - 1] == s[i]
{
  assert s[..i + 1][..k] == s[..k];
  assert s[..i][..k - 1] == s[..k - 1];
  assert s[..k][..k - 1] == s[..k - 1];
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two things to find: what the inner loop knows about j at every pass, and why the jump to
    pi[j - 1] skips no border worth trying. The second inner invariant has R3's shape (only
    candidates, here borders of s[..i], count). Fallback's proof is R4 with BorderOfBorder,
    Final's is R4 with Extend; each hook's contract is what its call site knows and needs (R1).
H2. Inner invariants: j < i and IsBorder(s[..i], j); every k with j < k < i and
    IsBorder(s[..i], k) has s[k] != s[i]; the outer invariant restated (R2). Fallback requires
    those at j, plus LongestProperBorder(s[..j], j2) and s[j] != s[i]; it ensures the first
    two at j2 (j2 < j itself comes from the restated invariant). Its proof: a border k of s[..i]
    with j2 < k < j is a border of s[..j] (BorderOfBorder at j, k), which
    LongestProperBorder(s[..j], j2) rules out. Final requires the first two at j,
    j == 0 || s[j] == s[i], and r's definition, and ensures LongestProperBorder(s[..i + 1], r):
    Extend(s, i, k) for each r < k <= i, and Extend(s, i, r).
H3. outer:  invariant forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q])
    inner:  invariant j < i && IsBorder(s[..i], j)
            invariant forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
            invariant forall q :: 0 <= q < i ==> LongestProperBorder(s[..q + 1], pi[q])
    Fallback:  requires 0 < j < i < |s|
               requires IsBorder(s[..i], j) && LongestProperBorder(s[..j], j2)
               requires forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
               requires s[j] != s[i]
               ensures IsBorder(s[..i], j2)
               ensures forall k :: j2 < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
      body:    assert s[..i][..j] == s[..j];
               forall k | j2 < k < j ensures !IsBorder(s[..i], k) { BorderOfBorder(s[..i], j, k); }
    Final:     requires 0 <= j < i < |s|   requires IsBorder(s[..i], j)
               requires forall k :: j < k < i && IsBorder(s[..i], k) ==> s[k] != s[i]
               requires j == 0 || s[j] == s[i]
               requires r == (if s[j] == s[i] then j + 1 else 0)
               ensures LongestProperBorder(s[..i + 1], r)
      body:    ghost var t := s[..i + 1];
               forall k | r < k < |t| ensures !IsBorder(t, k) { Extend(s, i, k); }
               if r > 0 { Extend(s, i, r); }
    BorderOfBorder:  assert t[..j][..k] == t[..k];
*/
