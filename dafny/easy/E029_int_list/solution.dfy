// E029 | Integer list length | 2-3 min | recursive datatype
// GOAL
//   Implement Length and Snoc (append one element at the end) on a cons list. The specs relate
//   them to the seq that the list represents.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The functions below have SKELETONs: the order in which those entries are used.

/* SKELETON · Length
  1. Match on l with one case per constructor, the shape of ToSeq.                           R1
  2. Nil: the empty list has length 0.                                                       R1
  3. Cons: the head does not matter (bind it as _). The length comes from a recursive call on
     the tail: the tail is a field of l, so the call terminates with no `decreases`, and
     Length's own ensures is known there for the tail.                                      R2
  Checkpoints. The Cons case returning the tail's length unchanged: one error, "a postcondition
  could not be proved on this return path", on the ensures. A case left out: "missing case in
  match expression: Nil" (or ": Cons(_, _)").
*/

// BEGIN SPEC
datatype IntList = Nil | Cons(head: int, tail: IntList)

function ToSeq(l: IntList): seq<int>
{
  match l
  case Nil => []
  case Cons(h, t) => [h] + ToSeq(t)
}

function Length(l: IntList): nat
  ensures Length(l) == |ToSeq(l)|
// END SPEC
{
  match l
  case Nil => 0
  case Cons(_, t) => 1 + Length(t)
}

/* SKELETON · Snoc
  1. Match on l, as in Length.                                                                R1
  2. Nil: appending x to the empty list gives the one-element list that holds x.              R1
  3. Cons(h, t): x goes at the END, so h stays in front. Rebuild the Cons cell around the result
     of a recursive call on the tail; that call's ensures says which seq the result
     represents, and the verifier does the seq arithmetic itself (as in W1).                 R2, W1
  Checkpoints. The Nil case returning Nil: one error, "a postcondition could not be proved on
  this return path", on the ensures. The Cons case without h (only the recursive call), or
  with x put in front (Cons(x, l)): the same error. The recursive call on l instead of t:
  "cannot prove termination; try supplying a decreases clause".
*/

// BEGIN SPEC
function Snoc(l: IntList, x: int): IntList
  ensures ToSeq(Snoc(l, x)) == ToSeq(l) + [x]
// END SPEC
{
  match l
  case Nil => Cons(x, Nil)
  case Cons(h, t) => Cons(h, Snoc(t, x))
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both functions follow the shape of ToSeq: a match on l with a Nil case and a Cons case (R1).
H2. Each Cons case makes one recursive call on the tail, whose ensures is known there (R2). Snoc
    walks to the end: it rebuilds each Cons cell around the recursive result, as W1 rebuilds
    each Node.
H3. case Cons(_, t) => 1 + Length(t)    case Cons(h, t) => Cons(h, Snoc(t, x))
*/
