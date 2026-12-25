// E062 | Leaves of a rose tree | 2-3 min | nested datatype, seq, mutual recursion, termination
// GOAL
//   A rose tree t is a Node with a value t.val and a sequence of children t.kids, each a rose
//   tree again (any number of them); a sequence of trees is a forest. Size(t) counts the nodes of
//   t and SizeAll(ts) those of a forest ts. A leaf is a node with no kids. Implement the mutually
//   recursive pair Leaves(t) (the leaves of t) and LeavesAll(ts) (the leaves of a forest) so that
//   the bounds, the frozen test Example and the frozen lemma Counts verify. Counts states what the
//   two functions give on a leaf, on a node with kids, on the empty forest, and on the forest
//   [t] + ts (the tree t followed by the forest ts). No `decreases` clause is needed.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The functions below have SKELETONs: the order in which those entries are used.

/* SKELETON · Leaves
  1. Split on whether t is a leaf: |t.kids| == 0.                                            R1
  2. A leaf counts 1. Any other tree has exactly the leaves of its forest: a call of
     LeavesAll on t.kids. t.kids is a part of t, so the call terminates with no `decreases`,
     and LeavesAll's ensures at t.kids (a nonempty forest) give both bounds.                R1
  Checkpoints. Without the leaf case (only the call on t.kids): one error, "a postcondition
  could not be proved on this return path", on 1 <= Leaves(t). The leaf counted 0: the same
  error. Counting the node itself too (1 + the call): Leaves verifies, but that error
  appears on the == 2 of Example and on the second ensures of Counts.
*/

// BEGIN SPEC
datatype Rose = Node(val: int, kids: seq<Rose>)

function Size(t: Rose): nat { 1 + SizeAll(t.kids) }

function SizeAll(ts: seq<Rose>): nat {
  if |ts| == 0 then 0 else Size(ts[0]) + SizeAll(ts[1..])
}

function Leaves(t: Rose): nat
  ensures 1 <= Leaves(t) <= Size(t)
// END SPEC
{
  if |t.kids| == 0 then 1 else LeavesAll(t.kids)
}

/* SKELETON · LeavesAll
  1. The shape of SizeAll: the empty forest has 0 leaves; otherwise the leaves of the first
     tree (a call of Leaves on ts[0]) plus those of the rest (a call on ts[1..]).            R1
  2. Nothing else: both bounds follow from the ensures of the two calls.                     R1
  Checkpoints. Without the first tree's term: "a postcondition could not be proved on this
  return path", on ts != [] ==> LeavesAll(ts) >= 1 and on the last ensures of Counts. A `decreases
  |ts|` added after END SPEC: "cannot prove termination" at the call LeavesAll(t.kids) in Leaves,
  and "decreases clause might not decrease" at the call Leaves(ts[0]).
*/

// BEGIN SPEC
function LeavesAll(ts: seq<Rose>): nat
  ensures LeavesAll(ts) <= SizeAll(ts)
  ensures ts != [] ==> LeavesAll(ts) >= 1
// END SPEC
{
  if |ts| == 0 then 0 else Leaves(ts[0]) + LeavesAll(ts[1..])
}

// BEGIN SPEC
lemma Example()
  ensures Leaves(Node(1, [Node(2, []), Node(3, [Node(4, [])])])) == 2
{
}

lemma Counts(v: int, t: Rose, ts: seq<Rose>)
  ensures Leaves(Node(v, [])) == 1
  ensures ts != [] ==> Leaves(Node(v, ts)) == LeavesAll(ts)
  ensures LeavesAll([]) == 0
  ensures LeavesAll([t] + ts) == Leaves(t) + LeavesAll(ts)
{
  assert ([t] + ts)[1..] == ts;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow Size and SizeAll: one function for a tree, one for a forest, each calling the
    other (R1).
H2. Leaves: a leaf counts 1, any other tree has the leaves of its forest t.kids. LeavesAll: 0 for
    the empty forest, else the first tree's leaves plus the rest's. Write no `decreases` (R1's
    `decreases |ds|` probe shows what one would break).
H3. if |t.kids| == 0 then 1 else LeavesAll(t.kids)    if |ts| == 0 then 0 else Leaves(ts[0]) + …
*/
