// M032 | List reverse involution | 15-20 min | helper lemmas, induction
// GOAL
//   Prove that reversing twice gives back the list. You will need helper lemmas; state them.
//   RevRev is {:induction false}: its induction hypothesis is a recursive call you write. Your
//   own helper lemmas may leave the attribute off and rely on Dafny's automatic induction.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · RevRev
  1. Induction on l: a match with one case per constructor. Case Nil: nothing to write.      R1
  2. Case Cons(h, t): Rev(Rev(l)) unfolds by itself to Rev(Append(Rev(t), Cons(h, Nil))),
     Rev of an APPEND, and nothing is known about that. A calc chain shows where it sticks.   R3
  3. State a helper lemma for that term: Rev of an Append of two lists, by induction on the
     first list; its right side is built from Rev of each list. Its own cases get stuck on two
     facts about Append alone: appending Nil, and regrouping three lists. State each as one
     more helper and call it at the arguments that appear (as in W1). The two Append-only
     helpers may have an empty body (automatic induction proves them); the Rev-of-Append
     helper needs those calls.                                                                R1, R2, W1
  4. Back in RevRev's Cons case: call the Rev-of-Append helper at the two lists of step 2,
     then the induction hypothesis on t (either order).                                       R2, R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" at the
  body's opening brace, with the ensures as related location. Without either call of step 4:
  the same error, at case Cons(h, t). In the reference Rev-of-Append helper: with an empty
  body, the same error at its opening brace; without the Append-Nil call, at its case Nil;
  without the associativity call, at its case Cons(h, t); without its own recursive call, it
  still verifies (automatic induction supplies it).
*/

// BEGIN SPEC
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Append<T>(a: List<T>, b: List<T>): List<T>
{
  match a
  case Nil => b
  case Cons(h, t) => Cons(h, Append(t, b))
}

function Rev<T>(l: List<T>): List<T>
{
  match l
  case Nil => Nil
  case Cons(h, t) => Append(Rev(t), Cons(h, Nil))
}

lemma {:induction false} RevRev<T>(l: List<T>)
  ensures Rev(Rev(l)) == l
// END SPEC
{
  match l
  case Nil =>
  case Cons(h, t) =>
    RevAppend(Rev(t), Cons(h, Nil));
    RevRev(t);
}

lemma AppendNil<T>(a: List<T>)
  ensures Append(a, Nil) == a
{}

lemma AppendAssoc<T>(a: List<T>, b: List<T>, c: List<T>)
  ensures Append(Append(a, b), c) == Append(a, Append(b, c))
{}

lemma RevAppend<T>(a: List<T>, b: List<T>)
  ensures Rev(Append(a, b)) == Append(Rev(b), Rev(a))
{
  match a
  case Nil => AppendNil(Rev(b));
  case Cons(h, t) =>
    RevAppend(t, b);
    AppendAssoc(Rev(b), Rev(t), Cons(h, Nil));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold Rev(Rev(Cons(h, t))) = Rev(Append(Rev(t), Cons(h, Nil))). What do you need to know
    about Rev of an Append? Writing the chain as a calc (R3) shows the step that sticks.
H2. Helper: Rev(Append(a, b)) == Append(Rev(b), Rev(a)), by induction on a (R1). Its Nil case
    needs Append(x, Nil) == x, its Cons case associativity of Append: one more helper each, called
    at the arguments that appear (R2, as in W1). RevRev's Cons case: that helper, then the
    hypothesis on t (R1).
H3. lemma RevAppend<T>(a: List<T>, b: List<T>) ensures Rev(Append(a, b)) == Append(Rev(b), Rev(a))
    lemma AppendNil<T>(a: List<T>) ensures Append(a, Nil) == a
    lemma AppendAssoc<T>(a: List<T>, b: List<T>, c: List<T>)
      ensures Append(Append(a, b), c) == Append(a, Append(b, c))
    RevAppend's cases: case Nil: AppendNil(Rev(b));
                       case Cons(h, t): RevAppend(t, b); AppendAssoc(Rev(b), Rev(t), Cons(h, Nil));
    RevRev's Cons case: RevAppend(Rev(t), Cons(h, Nil)); RevRev(t);
*/
