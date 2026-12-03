// E026 | Pick from a set | 1-3 min | assign such that
// GOAL
//   Take an arbitrary element out of a non-empty set; then pick an index of a positive element.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Extract
  1. Name some element of s with an assign-such-that: x :| x in s. s is not empty (the
     requires), so one exists, and afterwards the verifier knows x in s.                     R1
  2. rest is s without x (a set difference). The size fact |rest| == |s| - 1 then needs no
     help: x is in s, and the ensures itself mentions |rest|.                                R2
  Checkpoints. Without step 2: "a postcondition could not be proved on this return path" on
  ensures x in s && rest == s - {x}, plus "out-parameter 'rest' … might be uninitialized at this
  return point". rest := s instead: that postcondition error only.
*/

// BEGIN SPEC
method Extract(s: set<int>) returns (x: int, rest: set<int>)
  requires s != {}
  ensures x in s && rest == s - {x}
  ensures |rest| == |s| - 1
// END SPEC
{
  x :| x in s;
  rest := s - {x};
}

/* SKELETON · SomePositive
  1. No loop: one assign-such-that, i :| (i is an index of a, and a[i] is positive). The requires
     is exactly the existence proof it needs. Afterwards the verifier knows the predicate you
     wrote and nothing else about i, so the predicate must say all that the ensures says.      R1
  Checkpoints. The predicate without the positivity part: "a postcondition could not be proved
  on this return path" on ensures 0 <= i < a.Length && a[i] > 0. Without the bounds part:
  "index out of range" on the :| line, plus that postcondition error twice (on 0 <= i and on
  i < a.Length).
*/

// BEGIN SPEC
method SomePositive(a: array<int>) returns (i: int)
  requires exists k :: 0 <= k < a.Length && a[k] > 0
  ensures 0 <= i < a.Length && a[i] > 0
// END SPEC
{
  i :| 0 <= i < a.Length && a[i] > 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither method needs a loop: each is one pick with :| (R1); Extract adds a set difference (R2).
H2. The requires is the existence proof that :| needs: s != {} in Extract, the exists in
    SomePositive. After the pick the verifier knows exactly the predicate you wrote, so put into it
    everything the ensures needs (R1). |s - {x}| needs no help once x in s is known (R2).
H3. x :| x in s;      and      i :| 0 <= i < a.Length && a[i] > 0;
*/
