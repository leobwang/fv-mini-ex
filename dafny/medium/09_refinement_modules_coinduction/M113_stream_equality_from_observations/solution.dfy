// M113 | Stream equality from finite observations | 12-18 min | prefix equality ==#[k], induction on a cycle index, forall statement, stream equality from prefixes, lambda
// GOAL
//   A signal is a Stream<T>: a codatatype value Cons(head, tail) that never ends (E104). Its value
//   at clock cycle n is Nth(s, n), and Map(f, s) is s passed through a gate f, a function T -> U
//   applied at every cycle. Each observation of a signal sees one cycle, or a finite prefix of
//   cycles; prove that agreement on all of them is enough for equality. s ==#[k] t (prefix
//   equality, k: nat) says s and t agree on cycles 0 .. k - 1.
//   NthMap: the gate acts cycle by cycle. PrefixEq: two signals equal at every cycle agree on the
//   first k cycles, for any k. EqFromNth: so they are equal. MapFusion: gate g then gate f is the
//   single gate x => f(g(x)) (a lambda). All four lemmas carry {:induction false}, which stops
//   Dafny from inducting by itself, so the recursive calls are yours. greatest (with its old
//   spellings colemma and copredicate) and ORDINAL (the type of a greatest lemma's hidden prefix
//   depth, E075) are banned: the proof is by finite observations, not by E104's coinduction.
// BANNED: greatest, colemma, copredicate, ORDINAL
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · NthMap
  1. Induction on the cycle n. For n == 0 the verifier unfolds Nth and Map by itself.          R1
  2. For n > 0, Nth(Map(f, s), n) unfolds to Nth(Map(f, s.tail), n - 1): the statement for the
     tail, one cycle earlier. Call the lemma there, inside `if n > 0`.                         R1
  Checkpoint. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", at the body's opening `{`, with the related location the ensures
  Nth(Map(f, s), n) == f(Nth(s, n)).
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

lemma {:induction false} NthMap<T, U>(f: T -> U, s: Stream<T>, n: nat)
  ensures Nth(Map(f, s), n) == f(Nth(s, n))
// END SPEC
{
  if n > 0 {
    NthMap(f, s.tail, n - 1);
  }
}

/* SKELETON · PrefixEq
  1. Induction on k. For k == 0 the goal s ==#[0] t holds by itself; for k > 0 it is "the heads
     are equal" and "s.tail ==#[k - 1] t.tail". Work inside `if k > 0`.                      R2
  2. The heads: make the hypothesis fire at cycle 0 with one assert.                          R3
  3. The tails: the recursive call needs the hypothesis for s.tail and t.tail. A forall
     statement over n proves it, with the hypothesis at cycle n + 1 asserted in its body.     R4
  4. The recursive call at the tails and k - 1. No decreases clause: streams do not count in
     the default one, which is k.                                                              R2
  Checkpoints. Without step 2, or without step 4: one error, "a postcondition could not be
  proved on this return path" at `if k > 0 {`, with the related locations ensures s ==#[k] t
  and "this proposition could not be proved" at Cons(head: T, tail: Stream<T>). Without the
  assert inside step 3's forall: "possible violation of postcondition of forall statement" at
  its ensures. Without the whole forall: "a precondition for this call could not be proved" at
  the recursive call, related location the requires forall n: nat :: Nth(s, n) == Nth(t, n).
*/

// BEGIN SPEC
lemma {:induction false} PrefixEq<T>(s: Stream<T>, t: Stream<T>, k: nat)
  requires forall n: nat :: Nth(s, n) == Nth(t, n)
  ensures s ==#[k] t
// END SPEC
{
  if k > 0 {
    assert Nth(s, 0) == Nth(t, 0);
    // WHY: the hypothesis fires only at terms Nth(s, _); Nth(s, n + 1) unfolds to Nth(s.tail, n).
    forall n: nat ensures Nth(s.tail, n) == Nth(t.tail, n) {
      assert Nth(s, n + 1) == Nth(t, n + 1);
    }
    PrefixEq(s.tail, t.tail, k - 1);
  }
}

/* SKELETON · EqFromNth
  1. One forall statement over k: nat whose ensures is s ==#[k] t and whose body calls PrefixEq
     at k. After it Dafny knows s == t.                                                       R5
  Checkpoint. Empty body (the stub): one error, "a postcondition could not be proved on this
  return path", at the body's opening `{`, with the related location the ensures s == t.
*/

// BEGIN SPEC
lemma {:induction false} EqFromNth<T>(s: Stream<T>, t: Stream<T>)
  requires forall n: nat :: Nth(s, n) == Nth(t, n)
  ensures s == t
// END SPEC
{
  forall k: nat ensures s ==#[k] t { PrefixEq(s, t, k); }
}

/* SKELETON · MapFusion
  1. The two sides agree at every cycle n: a forall statement over n whose ensures compares
     Nth of the two sides, and whose body calls NthMap three times: for f on Map(g, s), for g
     on s, and for the lambda on s.                                                           R1, W3
  2. Then EqFromNth on the two sides.                                                          R5, W3
  Checkpoints. Without any one of the three NthMap calls: one error, "possible violation of
  postcondition of forall statement", at the forall's ensures. Without the EqFromNth call:
  "a postcondition could not be proved on this return path" at the body's opening `{`, with the
  related location the ensures of MapFusion.
  Without the forall: "a precondition for this call could not be proved" at the EqFromNth call.
*/

// BEGIN SPEC
lemma {:induction false} MapFusion<T, U, V>(f: U -> V, g: T -> U, s: Stream<T>)
  ensures Map(f, Map(g, s)) == Map(x => f(g(x)), s)
// END SPEC
{
  forall n: nat ensures Nth(Map(f, Map(g, s)), n) == Nth(Map(x => f(g(x)), s), n) {
    NthMap(f, Map(g, s), n);
    NthMap(g, s, n);
    NthMap(x => f(g(x)), s, n);
  }
  EqFromNth(Map(f, Map(g, s)), Map(x => f(g(x)), s));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. NthMap and PrefixEq are inductions on a nat (the cycle n, the depth k): call the lemma at
    the tails, one smaller (R1, R2). EqFromNth is R5 in one line. MapFusion has W3's shape:
    agree at every cycle, then conclude equality.
H2. PrefixEq for k > 0: the heads by an assert at cycle 0 (R3), the tails' hypothesis by a
    forall statement shifting n to n + 1 (R4), then the call (W1). MapFusion: a forall over n
    with three NthMap calls, then EqFromNth (W3).
H3. NthMap:    if n > 0 { NthMap(f, s.tail, n - 1); }
    PrefixEq:  if k > 0 { assert Nth(s, 0) == Nth(t, 0);
                 forall n: nat ensures Nth(s.tail, n) == Nth(t.tail, n) { assert Nth(s, n + 1) == Nth(t, n + 1); }
                 PrefixEq(s.tail, t.tail, k - 1); }
    EqFromNth: forall k: nat ensures s ==#[k] t { PrefixEq(s, t, k); }
    MapFusion: forall n: nat ensures Nth(Map(f, Map(g, s)), n) == Nth(Map(x => f(g(x)), s), n)
                 { NthMap(f, Map(g, s), n); NthMap(g, s, n); NthMap(x => f(g(x)), s, n); }
               EqFromNth(Map(f, Map(g, s)), Map(x => f(g(x)), s));
*/
