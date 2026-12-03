// E073 | Stream of evens | 2-3 min | codatatype, corecursion, guarded call, induction on an index, decreases
// GOAL
//   Stream is a codatatype: its values are infinite, Cons(head, tail) forever, with no empty
//   stream. Nth(s, k) is the element of s at index k (counting from 0). Implement Evens(n), the
//   stream 2n, 2n + 2, 2n + 4, … (its element at index k is 2 * (n + k)), then prove NthEvens.
//   NthEvens carries {:induction false}, which stops Dafny from proving it by an induction of its
//   own, so the proof must call the lemma itself; write its termination measure in the gap below
//   its spec region.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have SKELETONs: the order in which those entries are used.

/* SKELETON · Evens
  1. The body is one constructor call: the first element, then the rest of the stream as a
     call of Evens itself. The self-call sits directly inside Cons (guarded), so it may go on
     forever and needs no termination measure.                                                R1
  2. Choose the first element and the argument of the self-call so that element k of the
     result is 2 * (n + k): the rest of Evens(n) is Evens of the next n.                       R1
  Checkpoints. The stub's body Cons(0, Evens(n + 1)) with NthEvens proved: one error, "a
  postcondition could not be proved on this return path", reported in NthEvens on its ensures
  (Evens has no ensures of its own; the lemma is what pins it down).
*/

// BEGIN SPEC
codatatype Stream = Cons(head: int, tail: Stream)

function Nth(s: Stream, k: nat): int
{
  if k == 0 then s.head else Nth(s.tail, k - 1)
}

function Evens(n: int): Stream
// END SPEC
{
  Cons(2 * n, Evens(n + 1))
}

/* SKELETON · NthEvens
  1. In the gap, a termination measure on the index: the lemma will call itself with k - 1. R2
  2. For k > 0, call the lemma on the tail: Evens(n).tail is Evens(n + 1), and element k of
     Evens(n) is element k - 1 of that tail. For k == 0 nothing is needed.                     R2
  Checkpoints. Step 2 without step 1: two errors at the recursive call, "cannot prove
  termination; try supplying a decreases clause" and "decreases expression at index 0 must be
  bounded below by 0" (the default measure is the first parameter, the int n, which goes up).
  Step 1 without step 2 (an empty body): "a postcondition could not be proved on this return
  path" on the ensures.
*/

// BEGIN SPEC
lemma {:induction false} NthEvens(n: int, k: nat)
  ensures Nth(Evens(n), k) == 2 * (n + k)
// END SPEC
  decreases k  // WHY: the default measure is the first parameter, the int n, which goes up
{
  if k > 0 { NthEvens(n + 1, k - 1); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Evens(n) starts with 2 * n, and its tail is again a stream of evens (R1). NthEvens walks k
    tails down, so induct on k, not on the stream (R2).
H2. Evens: Cons(first element, Evens(…)) with a guarded self-call, like the guide's Down. NthEvens:
    `decreases` on the index in the gap, then for k > 0 the lemma at the tail's start and k - 1,
    as R2_get_down does.
H3. Evens: Cons(2 * n, Evens(n + 1))   NthEvens: decreases k   and   if k > 0 { NthEvens(n + 1, k - 1); }
*/
