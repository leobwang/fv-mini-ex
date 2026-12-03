// E066 | Next value or own value | 1-2 min | class, nullable reference, null
// GOAL
//   A Node holds a number val and a reference next to the following Node, or null when there is
//   none: next has type Node?, "a Node or null". NextVal(n) returns the val of the node after n
//   if there is one, else n's own val. Read a field through next only after testing it for null.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · NextVal
  1. n has type Node, so n is never null and n.next needs no test. n.next has type Node?: split
     on it, if n.next != null { … } else { … }. Inside the first branch n.next != null is
     known, so reading n.next.val is allowed there.                                          R1, W1
  2. Assign v in each branch: the next node's val in the first, n's own val in the second.     R1
  Checkpoints. v := n.next.val; with no test: one error, "target object might be null", at
  n.next.val. The test reversed (n.next == null in front of the read): that error, plus "a
  postcondition could not be proved on this return path" on the first ensures. Only v := n.val;
  (no split): that postcondition error on the first ensures. No else branch: that postcondition
  error on the second ensures, plus "out-parameter 'v' … might be uninitialized at this return
  point".
*/

// BEGIN SPEC
class Node {
  var val: int
  var next: Node?
}

method NextVal(n: Node) returns (v: int)
  ensures n.next != null ==> v == n.next.val
  ensures n.next == null ==> v == n.val
// END SPEC
{
  if n.next != null { v := n.next.val; } else { v := n.val; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. n.next may be null. Reading n.next.val is allowed only where the verifier knows
    n.next != null (R1).
H2. if … else on n.next != null, as in R1 and W1; the read goes inside the branch where the test
    holds. Assign v in both branches, one per ensures.
H3. if n.next != null { v := n.next.val; } else { … }
*/
