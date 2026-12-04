// M114 | Byte streams that may or may not close | 12-18 min | codatatype with an end, colist, greatest predicate, greatest lemma, induction vs coinduction, sequence extensionality
// GOAL
//   A connection delivers a byte stream that may close or stay open forever. It is a Colist<T>,
//   where T is the type of one byte (no lemma looks at the bytes, so T stays generic): Nil means
//   "the sender closed", and Cons(head, tail) is the byte head, then the stream tail. Unlike a
//   Stream (E104), a colist may end, or never end. Infinite(l), a greatest predicate, says that l
//   never closes. FromSeq(xs) sends the finite message xs (a seq) and closes. Repeat(x) is a line
//   that sends the fill byte x forever. Append(a, b) is b queued behind a on the same connection:
//   b's bytes go out once a closes. xs + ys is seq concatenation. Prove five lemmas. FinNotInf: a
//   finite message closes. AppFin: two finite messages back to back are one message, their
//   concatenation. RepInf: the fill line never closes. AppInf: behind a stream that never closes,
//   b is never delivered (Append(a, b) == a). AppInfR: if b never closes, neither does a followed
//   by b. FinNotInf and AppFin are about finite data: plain lemmas, proved by induction on xs. The
//   other three are greatest lemmas, proved by coinduction. Each carries {:induction false}, which
//   stops Dafny from trying the (co)induction by itself (it succeeds on four of the five), so the
//   recursive calls are yours to write. A lemma of your own without the attribute would get that
//   automatic (co)induction back, so the names Colist, Infinite, Append, FromSeq and Repeat are
//   banned outside the spec regions. No proof needs them (the bodies are recursive calls, case
//   tests and sequence facts), and no helper lemma about the colists can be stated without them.
// BANNED: Colist, Infinite, Append, FromSeq, Repeat
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//   Entries W1–W3 combine them on the guide's own objects.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
codatatype Colist<T> = Nil | Cons(head: T, tail: Colist<T>)

greatest predicate Infinite<T>(l: Colist<T>)
{
  l.Cons? && Infinite(l.tail)
}

function Append<T>(a: Colist<T>, b: Colist<T>): Colist<T>
{
  if a.Nil? then b else Cons(a.head, Append(a.tail, b))
}

function FromSeq<T>(xs: seq<T>): Colist<T>
{
  if |xs| == 0 then Nil else Cons(xs[0], FromSeq(xs[1..]))
}

function Repeat<T>(x: T): Colist<T>
{
  Cons(x, Repeat(x))
}
// END SPEC

/* SKELETON · FinNotInf
  1. FromSeq(xs) is finite, so this is an ordinary induction on xs, as R2 does on n. For empty
     xs the verifier unfolds Infinite(Nil) to false by itself (R1): nothing to write.        R1, R2
  2. For nonempty xs, FromSeq(xs) is Cons(xs[0], FromSeq(xs[1..])), and Infinite of it unfolds
     to Infinite(FromSeq(xs[1..])). Call the lemma at xs[1..], inside a case test that makes
     xs[1..] defined.                                                                          R2
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", at the body's opening { (related location: the ensures, !Infinite(FromSeq(xs))).
  The call without the case test: one error, "lower bound out of range", at xs[1..].
*/

// BEGIN SPEC
lemma {:induction false} FinNotInf<T>(xs: seq<T>)
  ensures !Infinite(FromSeq(xs))
// END SPEC
{
  if |xs| > 0 {
    FinNotInf(xs[1..]);
  }
}

/* SKELETON · AppFin
  1. Both sides are finite colists: an ordinary induction on xs, as W1 does on n. Two Cons
     values are equal when their heads are equal and their tails are; the recursive call
     supplies the tails.                                                                       W1
  2. Empty xs: the left side is FromSeq(ys) at once, but the right side FromSeq(xs + ys) is
     FromSeq(ys) only after the verifier sees that xs + ys and ys are the same sequence.          R3
  3. Nonempty xs: the call at xs[1..] is about FromSeq(xs[1..] + ys), while the right side's
     tail is FromSeq((xs + ys)[1..]). The R3 step that equates those two sequences connects
     them, as in W2.                                                                       R3, W2
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path" (related location: the ensures). The case split and the call, but neither R3
  step: the same single error, at the else branch; with the else branch fixed it moves to the
  empty case. The call without the case test: that error plus "lower bound out of range" at
  xs[1..].
*/

// BEGIN SPEC
lemma {:induction false} AppFin<T>(xs: seq<T>, ys: seq<T>)
  ensures Append(FromSeq(xs), FromSeq(ys)) == FromSeq(xs + ys)
// END SPEC
{
  if |xs| == 0 {
    assert xs + ys == ys;
  } else {
    AppFin(xs[1..], ys);
    // WHY: the call speaks of xs[1..] + ys, the unfolded right side of (xs + ys)[1..].
    assert (xs + ys)[1..] == xs[1..] + ys;
  }
}

/* SKELETON · RepInf
  1. A greatest lemma proves Infinite(Repeat(x)) to every depth at once (as in E075). The verifier unfolds
     Repeat(x) once and Infinite once; what is left is Infinite of the tail, one level less
     deep. Call the lemma at the argument the tail starts at, as R4 does with n + 1. No
     decreases.                                                                                R4
  Checkpoint. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with related locations the ensures and "this proposition could not be proved"
  at Infinite(l.tail) in the body of Infinite.
*/

// BEGIN SPEC
greatest lemma {:induction false} RepInf<T>(x: T)
  ensures Infinite(Repeat(x))
// END SPEC
{
  RepInf(x);
}

/* SKELETON · AppInf
  1. requires Infinite(a) is known in full. Unfolded, it gives a.Cons?, so Append(a, b) is
     Cons(a.head, Append(a.tail, b)), and Infinite(a.tail).                                    R5
  2. The heads agree. What is left is the equality of the tails, Append(a.tail, b) == a.tail:
     the lemma one level down, an equality of tails as in W3. Its requires is the second fact
     of step 1 (W3 needs none: there the tape never ends by construction). Call it there.  R5, W3
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with related locations the ensures and "this proposition could not be proved"
  at Cons(head: T, tail: Colist<T>) in the codatatype declaration (the tails are not shown
  equal). A call at the same arguments (a, b): the same error.
*/

// BEGIN SPEC
greatest lemma {:induction false} AppInf<T>(a: Colist<T>, b: Colist<T>)
  requires Infinite(a)
  ensures Append(a, b) == a
// END SPEC
{
  AppInf(a.tail, b);
}

/* SKELETON · AppInfR
  1. Here a may close. Split on it, as R6 does. If a is Nil, Append(a, b) is b, and the
     requires is the goal: nothing to write.                                                   R6
  2. If a is a Cons, Append(a, b) is Cons(a.head, Append(a.tail, b)): call the lemma at the
     arguments the tail starts at. a.tail exists only in this branch.                      R4, R6
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with related locations the ensures and "this proposition could not be proved"
  at Infinite(l.tail). The call without the case test: one error, "destructor 'tail' can only
  be applied to datatype values constructed by 'Cons'".
*/

// BEGIN SPEC
greatest lemma {:induction false} AppInfR<T>(a: Colist<T>, b: Colist<T>)
  requires Infinite(b)
  ensures Infinite(Append(a, b))
// END SPEC
{
  if a.Cons? {
    AppInfR(a.tail, b);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Finite side (FromSeq): an ordinary induction on xs with a case test, like R2 and W1; AppFin
    also needs the two sequence facts of R3, as W2 does. Infinite side: in a greatest lemma, one
    recursive call at the arguments the tails start at (R4). In AppInf the requires gives the
    call's requires (R5); in AppInfR, split on whether a has closed (R6).
H2. FinNotInf and AppFin recurse on xs[1..] when xs is nonempty. AppFin's empty case needs
    xs + ys == ys, its other case (xs + ys)[1..] == xs[1..] + ys. RepInf: the tail of Repeat(x)
    is Repeat(x) again. AppInf: the tail of a is a.tail, and Infinite(a.tail) is known.
    AppInfR: only when a.Cons?, the call at a.tail.
H3. FinNotInf: if |xs| > 0 { FinNotInf(xs[1..]); }
    AppFin:    if |xs| == 0 { assert xs + ys == ys; }
               else { AppFin(xs[1..], ys); assert (xs + ys)[1..] == xs[1..] + ys; }
    RepInf: RepInf(x);   AppInf: AppInf(a.tail, b);   AppInfR: if a.Cons? { AppInfR(a.tail, b); }
*/
