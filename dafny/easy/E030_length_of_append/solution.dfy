// E030 | Length of append | 2-3 min | structural induction, match in lemma
// GOAL
//   IntList is a cons list: Nil, or Cons(head, tail). Length(l) counts its elements and
//   Append(a, b) puts b after a. Prove both lemmas by induction on the first list. Both carry
//   {:induction false}, which stops Dafny from proving them by an induction of its own (the empty
//   bodies would already pass), so you write the induction yourself.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

/* SKELETON · LengthAppend
  1. Split on the first list: `match a` with one case per constructor, Nil and Cons. Append
     recurses on a, so a is the argument to induct on; b is carried along unchanged.          R1
  2. case Nil: nothing to write. Append(Nil, b) and Length(Nil) unfold by themselves.         R1
  3. case Cons(_, t): the induction hypothesis for the tail, a call of this lemma on t with
     the same b. The verifier unfolds Append and Length one level and adds the 1.             R1, W1
  Checkpoints. Without the call in step 3 (an empty Cons case): one error, "a postcondition
  could not be proved on this return path", at the Cons case, with the ensures as related
  location. The call on a instead of t: "cannot prove termination; try supplying a decreases
  clause". The call on (t, Nil): the same postcondition error. Deleting the whole Cons case
  line: "missing case in match statement".
*/

// BEGIN SPEC
datatype IntList = Nil | Cons(head: int, tail: IntList)

function Length(l: IntList): nat
{
  match l
  case Nil => 0
  case Cons(_, t) => 1 + Length(t)
}

function Append(a: IntList, b: IntList): IntList
{
  match a
  case Nil => b
  case Cons(h, t) => Cons(h, Append(t, b))
}

lemma {:induction false} LengthAppend(a: IntList, b: IntList)
  ensures Length(Append(a, b)) == Length(a) + Length(b)
// END SPEC
{
  match a
  case Nil =>
  case Cons(_, t) => LengthAppend(t, b);
}

/* SKELETON · AppendNil
  1. The same induction on a: `match a`, an empty Nil case, and in case Cons(_, t) a call of
     this lemma on t. Append(Cons(h, t), Nil) unfolds to Cons(h, Append(t, Nil)), and the
     call gives Append(t, Nil) == t.                                                         R1
  Checkpoints. Without the call (an empty Cons case): "a postcondition could not be proved on
  this return path", at the Cons case, with the ensures as related location. The call on a
  instead of t: "cannot prove termination; try supplying a decreases clause".
*/

// BEGIN SPEC
lemma {:induction false} AppendNil(a: IntList)
  ensures Append(a, Nil) == a
// END SPEC
{
  match a
  case Nil =>
  case Cons(_, t) => AppendNil(t);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Append recurses on its first argument, so induct on a (R1), as W1 inducts on the first
    argument of Graft.
H2. `match a`; the Nil case is empty; in the Cons case call the lemma on the tail t, keeping b
    (R1's calls on the parts, W1's unchanged second argument).
H3. case Cons(_, t) => LengthAppend(t, b);     (in AppendNil: case Cons(_, t) => AppendNil(t);)
*/
