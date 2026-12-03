// M018 | Elements to set | 8-12 min | set accumulation, set comprehension, cardinality
// GOAL
//   Collect the elements of an array into a set, and show the set is no larger than the array.
//   Writing the comprehension directly meets the first ensures only: the size bound is the work.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ToSet
  1. Start with the empty set and one loop, for i := 0 to a.Length, whose body adds a[i]:
     s := s + {a[i]};                                                                        R2
  2. Two invariants:
       what s holds: the comprehension of the first ensures, with the bound a.Length
       replaced by i:                                s == set k | … :: …                     R1, R2
       how big s is: the verifier does not know the size of a comprehension, so carry
       a bound that grows by one per pass:           |s| <= …                                R3
     The body needs no extra step: sets are compared by members automatically (R2).
  3. After the loop, the invariants at i = a.Length are the two postconditions.              R2, R3
  Checkpoints. Without the contents invariant: one error, "a postcondition could not be proved
  on this return path", at the first ensures. Without the size invariant: the same error at
  `ensures |s| <= a.Length`. The one-liner s := set i | 0 <= i < a.Length :: a[i]; (no loop):
  the same error at `ensures |s| <= a.Length` only.
*/

// BEGIN SPEC
method ToSet(a: array<int>) returns (s: set<int>)
  ensures s == set i | 0 <= i < a.Length :: a[i]
  ensures |s| <= a.Length
// END SPEC
{
  s := {};
  for i := 0 to a.Length
    invariant s == set k | 0 <= k < i :: a[k]
    invariant |s| <= i
  {
    s := s + {a[i]};
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop that adds a[i] each pass (R2). The comprehension alone gives no size bound (the R3
    probe), so the loop must carry one.
H2. Two invariants, as in W1 without the filter: s is the comprehension over the indices already
    scanned (R2), and |s| is at most the number of passes so far (R3). No step in the body.
H3. invariant s == set k | 0 <= k < i :: a[k]    invariant |s| <= i
*/
