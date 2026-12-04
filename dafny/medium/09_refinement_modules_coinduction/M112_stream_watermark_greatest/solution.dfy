// M112 | Watermarks are monotone | 5-10 min | greatest predicate, greatest lemma, generalized coinduction hypothesis, stream equality
// GOAL
//   A stream processor (Flink, Beam) reads events whose timestamps arrive out of order. Its input
//   is a Stream<int>, a codatatype value Cons(head, tail) that never ends; the timestamp read at
//   clock cycle n is Nth(s, n). Max(a, b) is the larger of a and b. The event-time watermark
//   Watermark(w, s) outputs, at cycle n, the largest of w and the timestamps of cycles 0..n: a
//   running max that starts from the value w. (Flink's watermark is this running max minus a fixed
//   out-of-orderness bound; here the bound is 0.) Three greatest predicates say something about
//   every cycle at once: Monotone(s) (each value is <= the next one), Dominates(a, b) (at every
//   cycle n, a's value is >= b's value at the same cycle n) and AllGe(x, s) (every value is >= x).
//   Prove four greatest lemmas: the watermark is monotone, is at every cycle at least the timestamp
//   read at that cycle, never drops below its start w, and applying it twice changes nothing. Each
//   carries {:induction false}, which stops Dafny from trying the coinduction by itself (it
//   succeeds on three of the four), so the calls are yours. RULE: every greatest lemma you add
//   carries {:induction false} too; ./check cannot see a missing attribute, and without it Dafny
//   proves a helper copy of each statement with an empty body.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Nth<T>(s: Stream<T>, n: nat): T
{
  if n == 0 then s.head else Nth(s.tail, n - 1)
}

function Max(a: int, b: int): int { if a < b then b else a }

function Watermark(w: int, s: Stream<int>): Stream<int>
{
  Cons(Max(w, s.head), Watermark(Max(w, s.head), s.tail))
}

greatest predicate Monotone(s: Stream<int>)
{
  s.head <= s.tail.head && Monotone(s.tail)
}

greatest predicate Dominates(a: Stream<int>, b: Stream<int>)
{
  a.head >= b.head && Dominates(a.tail, b.tail)
}

greatest predicate AllGe(x: int, s: Stream<int>)
{
  x <= s.head && AllGe(x, s.tail)
}
// END SPEC

/* SKELETON · WatermarkMonotone
  1. Monotone unfolds once: the head part, Watermark(w, s).head <= Watermark(w, s).tail.head,
     the verifier proves by itself from Watermark's body. What it cannot prove is the rest,
     Monotone of the tail.                                                                     R1
  2. The tail of Watermark(w, s) is Watermark again, at the watermark's NEXT state: the value it
     holds after cycle 0, and the input from cycle 1 on. One recursive call at that state gives
     Monotone of the tail. No decreases clause.                                               R2
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related locations the ensures and "this proposition could not be
  proved" at Monotone(s.tail) in the predicate's body. A call at the same arguments (w, s), or
  at (w, s.tail): the same error.
*/

// BEGIN SPEC
greatest lemma {:induction false} WatermarkMonotone(w: int, s: Stream<int>)
  ensures Monotone(Watermark(w, s))
// END SPEC
{
  WatermarkMonotone(Max(w, s.head), s.tail);
}

/* SKELETON · WatermarkDominates
  1. Dominates is about two streams. Unfold it once: the heads compare by themselves, and what
     is left is Dominates of the two tails: Watermark at its next state, and s.tail.           R1
  2. One recursive call whose arguments make its two streams exactly those tails.               R2
  Checkpoint. Empty body: one error, "a postcondition could not be proved on this return path",
  with the related locations the ensures and "this proposition could not be proved" at
  Dominates(a.tail, b.tail) in the predicate's body.
*/

// BEGIN SPEC
greatest lemma {:induction false} WatermarkDominates(w: int, s: Stream<int>)
  ensures Dominates(Watermark(w, s), s)
// END SPEC
{
  WatermarkDominates(Max(w, s.head), s.tail);
}

/* SKELETON · WatermarkAboveStart
  1. Unfold AllGe(w, ·) once: the head is >= w by itself. The tail is Watermark at the next
     state m = Max(w, s.head), so what is left is AllGe(w, Watermark(m, s.tail)). The lemma's
     own statement at (m, s.tail) is AllGe(m, …): the wrong bound. No call of this lemma
     gives the tail.                                                                         R3
  2. Write a helper greatest lemma (above or below this one, with {:induction false}: RULE) whose
     statement keeps the bound x separate from the state w, with a requires that relates the
     two. Its recursive call is at the next state, with the same x.                          R3
  3. The lemma's body is one call of the helper.                                              R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return path",
  with the related locations the ensures and "this proposition could not be proved" at
  AllGe(x, s.tail) in the predicate's body. The call WatermarkAboveStart(Max(w, s.head), s.tail):
  the same error. A helper without its requires: one error in the helper, the same message, with
  the related locations the helper's ensures and "this proposition could not be proved" at
  x <= s.head.
*/

// BEGIN SPEC
greatest lemma {:induction false} WatermarkAboveStart(w: int, s: Stream<int>)
  ensures AllGe(w, Watermark(w, s))
// END SPEC
{
  AllGeFrom(w, w, s);
}

// WHY: AllGe(w, ·) of the tail is not the lemma at the next state (that would be AllGe(m, ·)),
// so the coinduction hypothesis is generalized: the bound x stays fixed while the state moves.
greatest lemma {:induction false} AllGeFrom(x: int, w: int, s: Stream<int>)
  requires x <= w
  ensures AllGe(x, Watermark(w, s))
{
  AllGeFrom(x, Max(w, s.head), s.tail);
}

/* SKELETON · WatermarkIdempotent
  1. An equality of two streams, as in E104 (the verifier unfolds both sides once). The heads
     are Max(w, Max(w, s.head)) and Max(w, s.head), equal by themselves. The tails are both
     Watermark calls at the next state m = Max(w, s.head): the outer one at m and the inner
     tail, the right side at m and s.tail.                                                   W2
  2. One recursive call at that state.                                                       W2
  Checkpoint. Empty body: one error, "a postcondition could not be proved on this return path",
  with the related locations the ensures and "this proposition could not be proved" at
  Cons(head: T, tail: Stream<T>) in the codatatype declaration.
*/

// BEGIN SPEC
greatest lemma {:induction false} WatermarkIdempotent(w: int, s: Stream<int>)
  ensures Watermark(w, Watermark(w, s)) == Watermark(w, s)
// END SPEC
{
  WatermarkIdempotent(Max(w, s.head), s.tail);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In every lemma the head part holds by itself; what is left is the same kind of statement
    about the tails, which start at the watermark's next state Max(w, s.head) and at s.tail
    (R1, R2). In WatermarkAboveStart that next state is not w, so the lemma's own statement does
    not fit the tail (R3).
H2. Monotone, Dominates and Idempotent: one recursive call at (Max(w, s.head), s.tail), as
    R2_rising and W2 call themselves at the next state. AboveStart: a helper with a separate
    bound x and requires x <= w, like R3_floor_from; the lemma calls it with x = w.
H3. WatermarkMonotone(Max(w, s.head), s.tail);   (the same shape for Dominates and Idempotent)
    greatest lemma {:induction false} AllGeFrom(x: int, w: int, s: Stream<int>)
      requires x <= w ensures AllGe(x, Watermark(w, s))
    { AllGeFrom(x, Max(w, s.head), s.tail); }          and in WatermarkAboveStart: AllGeFrom(w, w, s);
*/
