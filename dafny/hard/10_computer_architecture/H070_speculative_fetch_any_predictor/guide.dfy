/* Guide for H070 (Speculative fetch with any branch predictor).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. Some steps are one conjunct of a predicate (a line starting
    `&&`): commenting it out leaves a weaker predicate, and the lemmas that use it show what goes
    wrong.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H070_speculative_fetch_any_predictor/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H070` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined on a digit reader with ONE prefetch latch filled by an arbitrary guesser,
  not on the exercise's pipeline: no registers, no branches, no second latch.
Assumed: Dafny basics (functions, lemmas, datatypes, `match`) and M121 (Option latches, Burch-Dill
flushing, the commuting diagram, narrowing a copy of a test lemma, induction over cycles with
`{:induction false}` and `decreases n`).
*/
module H070Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  datatype Option<A> = None | Some(v: A)

  // The spec machine: a serial number reader. Digits ds arrive most significant first; each step
  // shifts the value left and adds the next digit. At i >= |ds| it halts (changes nothing).
  datatype Num = Num(i: nat, val: int)

  function NStep(ds: seq<int>, s: Num): Num {
    if s.i < |ds| then Num(s.i + 1, 2 * s.val + ds[s.i]) else s
  }

  // k steps, the FIRST step innermost: step once, then run k - 1 more. (The exercise's runs are
  // the other way round.)
  function NRun(ds: seq<int>, s: Num, k: nat): Num
    decreases k
  {
    if k == 0 then s else NRun(ds, NStep(ds, s), k - 1)
  }

  // The implementation: the same reader with one prefetch latch q. A Guess(j, dig) is the digit
  // dig read from position j, BEFORE the reader knows that j is the next position it needs. The
  // position comes from g, an arbitrary guesser (any function at all). One cycle, PStep:
  //   latch empty: guess j := g(i) and, if j is a position of ds, load ds[j] into the latch;
  //   latch holds position i (the guess was right): consume it, val := 2 * val + dig;
  //   latch holds another position (wrong guess): squash it (empty the latch).
  datatype Guess = Guess(j: nat, dig: int)
  datatype Pre = Pre(i: nat, val: int, q: Option<Guess>)

  function PStep(ds: seq<int>, g: nat -> nat, m: Pre): Pre {
    match m.q
    case None => if g(m.i) < |ds| then m.(q := Some(Guess(g(m.i), ds[g(m.i)]))) else m
    case Some(t) => if t.j == m.i then Pre(m.i + 1, 2 * m.val + t.dig, None) else m.(q := None)
  }

  function PRun(ds: seq<int>, g: nat -> nat, m: Pre, n: nat): Pre
    decreases n
  {
    if n == 0 then m else PRun(ds, g, PStep(ds, g, m), n - 1)
  }

  // The abstraction: a latch that holds the right position will be consumed, so the spec state
  // already counts it, computed with the spec's own step from ds (not from the latch's copy). A
  // latch with a wrong guess will be squashed, so the spec state ignores it.
  function Abs(ds: seq<int>, m: Pre): Num {
    if m.q.Some? && m.q.v.j == m.i then NStep(ds, Num(m.i, m.val)) else Num(m.i, m.val)
  }

  // The guide's invariant: the latch's digit is ds at the latch's position.
  ghost predicate Ok(ds: seq<int>, m: Pre) {
    m.q.Some? ==>
      && m.q.v.j < |ds|                                        // ◀ W1
      && m.q.v.dig == ds[m.q.v.j]                              // ◀ W1
  }

  // A pair of counters, for R5.
  ghost predicate Mono(a: int, b: int) {
    && 0 <= a                                                  // ◀ R5
    && a <= b
  }

  // ==== Part R ===============================================================================

  // R1 · a parameter of function type, `g: nat -> nat`, changes the CONTEXT very little: the
  // lemma must hold for EVERY function g, so all the verifier knows is that g gives equal results
  // on equal arguments. Nothing about any particular value g(a).
  lemma R1_any(g: nat -> nat, a: nat, b: nat)
    requires a == b                                            // ◀ R1
    ensures g(a) == g(b)
  {
    // ? assert g(0) == 0;
  }

  // R2 · `assert P(e);` before an `exists` goal changes the CONTEXT: P(e) becomes a known fact
  // that mentions the term e, and the verifier tries such terms as witnesses for `exists k ::
  // P(k)`. It never invents a witness by itself.
  lemma R2_witness(ds: seq<int>, s: Num, n: nat)
    ensures exists k: nat :: k <= n && NRun(ds, s, k) == s
  {
    assert NRun(ds, s, 0) == s;                                // ◀ R2
  }

  // R3 · `var k :| P(k);` (let such that) changes the CONTEXT: from a known `exists k :: P(k)` it
  // introduces a name k with P(k). With the name you can build the next witness (k + 1 here).
  lemma R3_pick(ds: seq<int>, s: Num, t: Num, n: nat)
    requires exists k: nat :: k <= n && NRun(ds, NStep(ds, s), k) == t
    ensures exists k: nat :: k <= n + 1 && NRun(ds, s, k) == t
  {
    var k: nat :| k <= n && NRun(ds, NStep(ds, s), k) == t;
    // ? assert NRun(ds, s, k + 1) == NRun(ds, NStep(ds, s), k);
    assert NRun(ds, s, k + 1) == t;                            // ◀ R3
  }

  // R4 · `if A { … } else { … }` on a known disjunction A || B changes the CONTEXT: the then-branch
  // knows A, the else-branch knows not A, hence B. Give each branch its own witness.
  lemma R4_or(ds: seq<int>, s: Num, t: Num)
    requires t == s || t == NStep(ds, s)
    ensures exists k: nat :: k <= 1 && NRun(ds, s, k) == t
  {
    if t == s {
      assert NRun(ds, s, 0) == t;                              // ◀ R4
    } else {
      // ? assert t == NStep(ds, s);
      assert NRun(ds, s, 1) == t;                              // ◀ R4
    }
  }

  // R5 · a missing conjunct in an invariant changes the GOAL LIST of the step lemma: the error
  // says which conjunct the step does not keep ("this proposition could not be proved"), and the
  // fix is a conjunct that the step needs and keeps. Here a <= b alone is not kept by
  // (a, b) := (b, a + b): it needs 0 <= a, the line marked R5 in Mono.
  lemma R5_keep(a: int, b: int)
    requires Mono(a, b)
    ensures Mono(b, a + b)
  {}

  // ==== Part W ===============================================================================

  // W1 · R5 on the reader: one cycle, seen through Abs, is a spec step or no step at all (a
  // stutter). The body is empty: the verifier unfolds PStep, Abs and NStep. Turn off the
  // invariant (the step in Ok) and the case "latch holds position i" fails: Abs counted ds[i],
  // the reader adds the latch's copy dig.
  lemma W1_commute(ds: seq<int>, g: nat -> nat, m: Pre)
    requires Ok(ds, m)
    ensures Ok(ds, PStep(ds, g, m))
    ensures Abs(ds, PStep(ds, g, m)) == Abs(ds, m) || Abs(ds, PStep(ds, g, m)) == NStep(ds, Abs(ds, m))
  {
    // ? assert Abs(ds, PStep(ds, g, m)) == NStep(ds, Abs(ds, m));
  }

  // W2 · R2 + R3 + R4: n cycles are at most n spec steps, from every state with Ok. The runs put
  // the FIRST cycle innermost, so the induction hypothesis is about the state after one cycle,
  // PStep(ds, g, m), with decreases n. W1 says the first cycle was a stutter or a step; R4 splits
  // on it, and R3 shifts the witness by one in the step case. Two lines are not steps: the W1
  // call (the verifier unfolds the first cycle by itself) and the stutter branch's assert (the
  // :| line already put k's equation in the context). The recursive call is needed, but turning
  // it off breaks the :| line instead ("cannot establish the existence of LHS values …").
  lemma {:induction false} W2_runs(ds: seq<int>, g: nat -> nat, m: Pre, n: nat)
    requires Ok(ds, m)
    ensures exists k: nat :: k <= n && Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k)
    decreases n
  {
    if n == 0 {
      assert Abs(ds, PRun(ds, g, m, 0)) == NRun(ds, Abs(ds, m), 0);                    // ◀ W2
    } else {
      var m1 := PStep(ds, g, m);
      W1_commute(ds, g, m);
      W2_runs(ds, g, m1, n - 1);
      var k: nat :| k <= n - 1 && Abs(ds, PRun(ds, g, m1, n - 1)) == NRun(ds, Abs(ds, m1), k);
      if Abs(ds, m1) == Abs(ds, m) {
        assert Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k);
      } else {
        assert Abs(ds, PRun(ds, g, m, n)) == NRun(ds, Abs(ds, m), k + 1);              // ◀ W2
      }
    }
  }
}
