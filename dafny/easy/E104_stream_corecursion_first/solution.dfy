// E104 | A first infinite stream | 2-3 min | codatatype, generic stream, corecursion, greatest lemma, stream equality
// GOAL
//   A signal is a Stream<T>: a codatatype value Cons(head, tail) that never ends. Its value at
//   clock cycle n is Nth(s, n), and Map(f, s) is the signal s passed through a gate f, which is
//   applied at every cycle. Implement Alternate(a, b), the output of a register that toggles
//   between a and b: a, b, a, b, … (a at even cycles, b at odd ones); AlternateFacts pins it down.
//   Then prove the greatest lemma MapAlternate: a gate after the toggle gives the toggle between
//   f(a) and f(b), an equality of two infinite streams. It carries {:induction false}, which stops
//   Dafny from trying the coinduction by itself, so the recursive call is yours to write.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have SKELETONs: the order in which those entries are used.

/* SKELETON · Alternate
  1. The body is one constructor call: the value at this cycle, then the rest of the signal as a
     call of Alternate itself. The call sits directly inside Cons (guarded), so it may go on
     forever and needs no termination measure.                                               R1
  2. The arguments of that call are the register's NEXT state: the signal from cycle 1 on is
     again a toggle, so ask which value it starts with and which comes after.                 R1
  Checkpoints. The stub's body Cons(a, Alternate(a, b)), with MapAlternate proved: two errors,
  "a postcondition could not be proved on this return path", one in AlternateFacts on its first
  ensures and one in MapAlternate. The call without Cons around it: "cannot prove termination;
  try supplying a decreases clause (note that the call is not sufficiently guarded to be used
  co-recursively)", plus postcondition errors in both lemmas.
*/

// BEGIN SPEC
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Nth<T>(s: Stream<T>, n: nat): T
{
  if n == 0 then s.head else Nth(s.tail, n - 1)
}

function Map<T, U>(f: T -> U, s: Stream<T>): Stream<U>
{
  Cons(f(s.head), Map(f, s.tail))
}

function Alternate<T>(a: T, b: T): Stream<T>
// END SPEC
{
  Cons(a, Alternate(b, a))
}

// BEGIN SPEC
lemma AlternateFacts<T>(a: T, b: T)
  ensures Alternate(a, b).head == a && Alternate(a, b).tail == Alternate(b, a)
  ensures Nth(Alternate(a, b), 3) == b
{
}
// END SPEC

/* SKELETON · MapAlternate
  1. Unfold both sides once (the verifier does it): the heads are f(a) and f(a), and the tails
     are Map(f, Alternate(b, a)) and Alternate(f(b), f(a)): the same statement with a and b
     swapped.                                                                                 R1
  2. One recursive call gives that tail equality, one level down: call the lemma at the
     arguments the tails start at. No decreases clause.                                        R2
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related locations the ensures and "this proposition could not be
  proved" at Cons(head: T, tail: Stream<T>) in the codatatype declaration (the tails are not
  shown equal).
*/

// BEGIN SPEC
greatest lemma {:induction false} MapAlternate<T, U>(f: T -> U, a: T, b: T)
  ensures Map(f, Alternate(a, b)) == Alternate(f(a), f(b))
// END SPEC
{
  MapAlternate(f, b, a);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. From cycle 1 on, the toggle is again a toggle, starting with b (R1). In MapAlternate the
    heads agree; what is left is the tails' equality, which is the lemma again (R2).
H2. Alternate: Cons(value now, Alternate(next state)), like the guide's Rot. MapAlternate: one
    recursive call at the arguments with a and b swapped, as W1 calls itself at the next state.
H3. Alternate: Cons(a, Alternate(b, a))   MapAlternate: MapAlternate(f, b, a);
*/
