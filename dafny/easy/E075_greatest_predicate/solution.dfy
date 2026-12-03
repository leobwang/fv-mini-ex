// E075 | Every element at least m | 1-3 min | greatest predicate, greatest lemma, coinduction, codatatype
// GOAL
//   Stream is an infinite list of ints (a codatatype: Cons(head, tail), never empty, never ending),
//   and From(n) is the stream n, n + 1, n + 2, … AllAtLeast(s, m) says that every element of s is at
//   least m: it is a greatest predicate, "s.head >= m, and the same for s.tail", unfolded forever.
//   Prove the greatest lemma FromAtLeast: if n >= m, every element of From(n) is at least m. The
//   lemma carries {:induction false}: without it Dafny finds the coinduction by itself and the
//   empty body would already pass.
//
// GUIDE
//   Entry R1 (the one new construct) and W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · FromAtLeast
  1. Unfold the goal once: AllAtLeast(From(n), m) is "From(n).head >= m", which is the requires
     n >= m, and "AllAtLeast(From(n).tail, m)", where the tail of From(n) is From(n + 1).    R1
  2. The tail's fact comes from the lemma itself: one recursive call, on the stream the tail
     starts at. In a greatest lemma that call is the coinduction hypothesis, one level down
     (depth _k - 1), so it needs no decreases clause.                                        R1
  Checkpoints. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", with the related location "this proposition could not be proved" at
  AllAtLeast(s.tail, m) in the predicate's body: the head is known, the tail is not. The
  recursive call on n itself, or on n + 2: the same error. On n - 1: that error plus "a
  precondition for this call could not be proved" (n - 1 >= m).
*/

// BEGIN SPEC
codatatype Stream = Cons(head: int, tail: Stream)

function From(n: int): Stream { Cons(n, From(n + 1)) }

greatest predicate AllAtLeast(s: Stream, m: int) {
  s.head >= m && AllAtLeast(s.tail, m)
}

greatest lemma {:induction false} FromAtLeast(n: int, m: int)
  requires n >= m
  ensures AllAtLeast(From(n), m)
// END SPEC
{
  FromAtLeast(n + 1, m);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The predicate's body has two conjuncts. The requires gives the head; where can the fact about
    the tail come from (R1)?
H2. Call the lemma itself on the stream the tail starts at, as R1_evens calls itself on n + 1.
    No decreases clause: in a greatest lemma the call is one level down, depth _k - 1 (R1, W2).
H3. FromAtLeast(n + 1, m);
*/
