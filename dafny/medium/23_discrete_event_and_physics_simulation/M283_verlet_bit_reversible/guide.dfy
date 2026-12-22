/* Guide for M283 (Integer position Verlet is bit-exactly time-reversible).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M283_verlet_bit_reversible/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M283` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sequences, no particles).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences and slices).
*/
module M283Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rep(c, n): the number c written n times. The recursion peels off the LAST copy.
  function Rep(c: int, n: nat): seq<int> { if n == 0 then [] else Rep(c, n - 1) + [c] }

  // Rev(s): s back to front. It takes the LAST element first.
  function Rev(s: seq<int>): seq<int>
  {
    if s == [] then [] else [s[|s| - 1]] + Rev(s[..|s| - 1])
  }

  // A price, and the same price rounded up to whole pounds (100 pence are a pound).
  datatype Price = Price(pounds: int, pence: int)
  function RoundUp(p: Price): Price { Price(p.pounds + (p.pence + 99) / 100, 0) }

  // ==== Part R ===============================================================================

  // R1 · a function-typed parameter (`f: int -> int`) changes the CONTEXT: f is a function from
  // int to int, and f(x) applies it. About an arbitrary f the verifier knows one thing: equal
  // arguments give equal results. That is enough to cancel f(x) against f(z) once x == z is
  // known, and also when the argument is an expression that equals x (the first probe).
  lemma R1_cancel(f: int -> int, x: int, z: int, y: int)
    requires x == z                                    // ◀ R1
    ensures y + f(x) - f(z) == y
  {
    // ? assert f(2 * x - z) == f(x);
    // ? assert f(x) == x;
  }

  // R2 · a lemma that peels the other end changes the CONTEXT. Rep is defined by its last copy,
  // so the first probe is just its definition. That the FIRST copy can be split off as well (the
  // second probe) is a fact about all n - 1 copies in between, and needs an induction. The
  // recursive call is the induction hypothesis: the same fact for n - 1.
  // (Dafny often makes such a call by itself, its automatic induction. Here it does not manage
  // to; in the exercise it does. So try an empty body first, and write the call if that fails.)
  lemma R2_other_end(c: int, n: nat)
    ensures Rep(c, n + 1) == [c] + Rep(c, n)
  {
    // ? assert Rep(c, n + 1) == Rep(c, n) + [c];
    // ? assert Rep(c, n + 1) == [c] + Rep(c, n);
    if n > 0 { R2_other_end(c, n - 1); }               // ◀ R2
  }

  // R3 · a lemma call `L(e1, e2);` changes the CONTEXT: L's ensures with e1 and e2 in place of its
  // parameters becomes known, and nothing else. The verifier never calls a lemma that you proved
  // earlier by itself. So choose the arguments by matching: L's left side, Rep(c, n + 1), must
  // become the term in your goal, here Rep(c + d, n + 2). That gives c + d for c and n + 1 for n.
  lemma R3_call(c: int, d: int, n: nat)
    ensures Rep(c + d, n + 2) == [c + d] + Rep(c + d, n + 1)
  {
    // ? assert Rep(c + d, n + 2) == [c + d] + Rep(c + d, n + 1);
    R2_other_end(c + d, n + 1);                        // ◀ R3
  }

  // R4 · two witnesses for `exists a, b` change the CONTEXT. Two prices that round up to the same
  // one show that rounding cannot be undone. The verifier does not search for them. It tries only
  // terms already in the proof, so naming two prices is not enough: the assert has to apply
  // RoundUp to both. Everything about the concrete values is then computed (the probes).
  lemma R4_pair()
    ensures exists a: Price, b: Price :: a != b && RoundUp(a) == RoundUp(b)
  {
    var a, b := Price(2, 40), Price(2, 70);
    // ? assert a != b;
    // ? assert (40 + 99) / 100 == 1;
    assert RoundUp(a) == RoundUp(b);                   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: reversing a sequence twice gives the sequence back. Induction on |s|, with
  // k = |s| - 1. The inner Rev puts the last element s[k] in FRONT; the outer Rev is defined by
  // the last element of its argument, and cannot get at the front. W1_rev_front supplies that
  // end (R2). Its own body needs one step about slices before the recursive call.
  // ({:induction false} turns off Dafny's automatic induction, which would make the recursive
  // calls of both lemmas for us.)
  lemma {:induction false} W1_rev_front(x: int, s: seq<int>)
    ensures Rev([x] + s) == Rev(s) + [x]
  {
    if s != [] {
      var k := |s| - 1;
      assert ([x] + s)[..k + 1] == [x] + s[..k];       // ◀ W1
      W1_rev_front(x, s[..k]);                         // ◀ W1
    }
  }

  // Two calls: the lemma about the other end, at the argument of the outer Rev without its front
  // element (R3), then the induction hypothesis. What each one adds: the second probe fails and
  // the third, after the call, is known.
  lemma {:induction false} W1_rev_twice(s: seq<int>)
    ensures Rev(Rev(s)) == s
  {
    if s != [] {
      var k := |s| - 1;
      // ? assert Rev(s) == [s[k]] + Rev(s[..k]);
      // ? assert Rev([s[k]] + Rev(s[..k])) == Rev(Rev(s[..k])) + [s[k]];
      W1_rev_front(s[k], Rev(s[..k]));                 // ◀ W1
      // ? assert Rev(Rev(s)) == Rev(Rev(s[..k])) + [s[k]];
      W1_rev_twice(s[..k]);                            // ◀ W1
    }
  }
}
