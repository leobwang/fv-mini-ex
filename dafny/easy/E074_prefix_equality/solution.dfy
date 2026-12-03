// E074 | Increment equals shift, up to depth k | 2-3 min | prefix equality, codatatype, induction on k, decreases
// GOAL
//   Stream is a codatatype (an infinite list): From(n) is n, n + 1, n + 2, …, and Inc(s) adds 1 to
//   every element of s. For k: nat, `s ==#[k] t` (prefix equality) says that the first k elements
//   of s and t agree. Prove IncFromK: Inc(From(n)) and From(n + 1) agree up to every depth k. The
//   lemma carries {:induction false}, which turns off Dafny's automatic induction (it proves some
//   lemmas of this shape by itself, guide W1), so you write the induction on k yourself.
//
// GUIDE
//   Entry R1 (the one new construct) and W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · IncFromK
  1. Between END SPEC and the body, a termination measure. With no clause the measure is the
     parameters in order, n first, and n goes UP at the recursive call; k goes down.          W1
  2. In the body, for k > 0: a recursive call that gives the TAILS' prefix equality at depth
     k - 1. The tail of From(n) is From(n + 1), and the tail of Inc(From(n)) is
     Inc(From(n + 1)). The verifier then unfolds ==#[k] one level and finishes (k = 0 is
     automatic).                                                                             R1, W1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", on the ensures. The call without the measure: two errors at the call, "cannot
  prove termination; try supplying a decreases clause" and "decreases expression at index 0 must
  be bounded below by 0". The measure without the call: the postcondition error again. The call
  without the k > 0 test: "value does not satisfy the subset constraints of 'nat'" at k - 1.
*/

// BEGIN SPEC
codatatype Stream = Cons(head: int, tail: Stream)

function From(n: int): Stream { Cons(n, From(n + 1)) }

function Inc(s: Stream): Stream { Cons(s.head + 1, Inc(s.tail)) }

lemma {:induction false} IncFromK(n: int, k: nat)
  ensures Inc(From(n)) ==#[k] From(n + 1)
// END SPEC
  decreases k
{
  if k > 0 { IncFromK(n + 1, k - 1); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. At depth k > 0, `==#[k]` asks for equal heads and tails equal up to depth k - 1 (R1). What
    are the tails of the two streams?
H2. Induction on k: a recursive call on the tails, one level shallower, guarded by k > 0. n goes
    up at that call, so the default measure fails: measure k (W1).
H3. decreases k   and the body   if k > 0 { IncFromK(n + 1, k - 1); }
*/
