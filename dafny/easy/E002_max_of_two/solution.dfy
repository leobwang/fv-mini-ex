// E002 | Max of two | 1-3 min | method call, var [R02]
// GOAL
//   Implement Max, then implement Max3 by calling Max (twice).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The methods below have SKELETONs: the order in which those entries are used.

/* SKELETON · Max
  1. Split on which input is larger: if a >= b { … } else { … }.                (E001)
  2. Assign m in each branch. On each path both ensures must hold; the || needs one side.  (E001)
  Checkpoints. Only m := a, no split: one error, "a postcondition could not be proved on this
  return path", on m >= b. An empty body: that error on each conjunct of the first ensures and
  on the second, plus "out-parameter 'm' … might be uninitialized at this return point". Max3
  still verifies then (R1: it sees only Max's ensures).
*/

// BEGIN SPEC
method Max(a: int, b: int) returns (m: int)
  ensures m >= a && m >= b
  ensures m == a || m == b
// END SPEC
{
  if a >= b { m := a; } else { m := b; }
}

/* SKELETON · Max3
  1. Call Max on a and b; bind the result to a new local t.                                 R1
     Now known: t is at least a and b, and t is one of them.
  2. Call Max on t and c; assign the result to the out-parameter m.                         R1, R2
     Now known: m is at least t and c, and m is t or c. With step 1's facts about t, both
     ensures follow (m >= t >= a; m == t is a or b). No assert is needed.
  Checkpoints. Step 1 only, written as m := Max(a, b): one error, "a postcondition could not be
  proved on this return path", on m >= c. Step 2 called as Max(t, b): the same error. Nesting
  the calls, m := Max(Max(a, b), c): not verifier errors but two resolution errors, "expression
  is not allowed to invoke a method (Max)" and "method call is not allowed to be used in an
  expression context (Max)".
*/

// BEGIN SPEC
method Max3(a: int, b: int, c: int) returns (m: int)
  ensures m >= a && m >= b && m >= c
  ensures m == a || m == b || m == c
// END SPEC
{
  var t := Max(a, b);
  m := Max(t, c);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Max is E001 again with two inputs. For Max3, a method call is a statement, not an
    expression: each call gets its own line (R1).
H2. Store the max of a and b in a fresh local (R1), then take its max with c, assigning the
    out-parameter (R2). Max's ensures are all Max3 knows about each call, and they are enough.
H3. var t := Max(a, b);   then one more call, on t and c, whose result goes into m.
*/
