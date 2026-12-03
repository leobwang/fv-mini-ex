// M031 | Generic list append | 10-15 min | generic datatype, higher-order map, induction
// GOAL
//   Write Map for a generic list, then prove append is associative and Map distributes over it.
//   The lemmas carry {:induction false}: Dafny's automatic induction is off, so each recursive
//   call (the induction hypothesis) is yours to write.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Map and each lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Map
  1. One case per constructor of l: match l, as R1's TMap matches on the tree.                 R1
  2. Nil maps to Nil.                                                                          R1
  3. Cons(h, t): apply f to the head, and Map the tail with the same f (a recursive call; the
     type arguments are inferred).                                                             R1
  The two ensures are checked against this body: each describes one of its cases.              R1
  Checkpoints. The Cons case without the recursive call (Cons(f(h), Nil)): one error, "a
  postcondition could not be proved on this return path" on that case (related location: the
  second ensures). Keeping h instead of f(h): a type error, "incorrect argument type ...
  (expected List<T>, found List<U>)", and "Function body type mismatch". The first error points
  at the tail Map(f, t), but the cause is h: write f(h). Leaving out the Cons case: "missing
  case in match expression: Cons(_, _)".
*/

// BEGIN SPEC
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Append<T>(a: List<T>, b: List<T>): List<T>
{
  match a
  case Nil => b
  case Cons(h, t) => Cons(h, Append(t, b))
}

function Map<T, U>(f: T -> U, l: List<T>): List<U>
  ensures l.Nil? ==> Map(f, l) == Nil
  ensures l.Cons? ==> Map(f, l) == Cons(f(l.head), Map(f, l.tail))
// END SPEC
{
  match l
  case Nil => Nil
  case Cons(h, t) => Cons(f(h), Map(f, t))
}

/* SKELETON · AppendAssoc
  1. Induct on a, the argument Append matches on (as W1 inducts on Graft's first argument):
     match a, with one case for Nil and one for Cons(_, t).                                    R2, W1
  2. Nil: both sides unfold to Append(b, c) by themselves; the case body stays empty.          R2
  3. Cons(_, t): the induction hypothesis for the tail, with b and c passed along unchanged:
     one recursive call.                                                                       R2, W1
  Checkpoints. Without the recursive call: one error, "a postcondition could not be proved on
  this return path" at `case Cons(_, t) =>` (related location: the ensures). Without the Cons
  case at all: "missing case in match statement: Cons(_, _)".
*/

// BEGIN SPEC
lemma {:induction false} AppendAssoc<T>(a: List<T>, b: List<T>, c: List<T>)
  ensures Append(Append(a, b), c) == Append(a, Append(b, c))
// END SPEC
{
  match a
  case Nil =>
  case Cons(_, t) => AppendAssoc(t, b, c);
}

/* SKELETON · MapAppend
  Write Map first: while Map is still `Nil`, this lemma verifies with an empty body.
  1. Induct on a again: Append matches on a, and Map follows it (as W2 follows Mirror).        R2, W2
  2. Nil: empty body.                                                                          R2
  3. Cons(_, t): one recursive call on the tail, passing f and b along unchanged.              R2, W2
  Checkpoints. Without the recursive call: one error, "a postcondition could not be proved on
  this return path" at `case Cons(_, t) =>` (related location: the ensures).
*/

// BEGIN SPEC
lemma {:induction false} MapAppend<T, U>(f: T -> U, a: List<T>, b: List<T>)
  ensures Map(f, Append(a, b)) == Append(Map(f, a), Map(f, b))
// END SPEC
{
  match a
  case Nil =>
  case Cons(_, t) => MapAppend(f, t, b);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Map follows the list's shape, as R1's TMap follows the tree's. Both lemmas recurse on a,
    because Append does (W1).
H2. Map: match l, one case per constructor, f applied to the head (R1). Lemmas: match a; the
    Cons case calls the same lemma on the tail, the other arguments unchanged (R2, W1, W2).
H3. Map: match l  case Nil => Nil  case Cons(h, t) => … f(h) … Map(f, t) …
    AppendAssoc: match a  case Nil =>  case Cons(_, t) => AppendAssoc(t, b, c);   (MapAppend alike)
*/
