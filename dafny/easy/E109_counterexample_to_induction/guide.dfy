/* Guide for E109 (Safety is not inductive).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E109_counterexample_to_induction/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E109` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (an id allocator).
Assumed: Dafny basics (lemmas with `ensures`, `assert`, datatypes, sequences, `ghost predicate`,
`exists` and `forall`).
*/
module E109Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An id allocator, written as a state machine. A Pool holds next, a counter, and used, the ids
  // handed out so far. Init: nothing handed out yet. One step, Grab(p, p', x), hands out any id x
  // at or above the counter and moves the counter past it. Step(p, p') says some Grab leads from
  // p to p': like the exercise's Next, it hides an `exists` over the step's parameter.
  // Distinct(p): no id was handed out twice (the safety property).
  datatype Pool = Pool(next: nat, used: seq<nat>)

  ghost predicate Init(p: Pool) { p.next == 0 && p.used == [] }

  ghost predicate Grab(p: Pool, p': Pool, x: nat) {
    x >= p.next && p' == p.(next := x + 1, used := p.used + [x])
  }

  ghost predicate Step(p: Pool, p': Pool) { exists x: nat :: Grab(p, p', x) }

  ghost predicate Distinct(p: Pool) {
    forall i, j :: 0 <= i < j < |p.used| ==> p.used[i] != p.used[j]
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT. The verifier never
  // invents a witness: it tries only terms already in the proof. Asserting P at a concrete t
  // proves P(t), and from it `exists x :: P(x)` follows. Step(p, p') is such a goal: it holds
  // only once a Grab with the right x is asserted. The witness must fit exactly: x = 4 would make
  // the counter 5, not 6. A datatype literal such as Pool(6, [5, 5]) is compared field by field
  // with no step, so it equals the update p.(next := 6, used := p.used + [5]).
  lemma R1_witness()
    ensures Step(Pool(0, [5]), Pool(6, [5, 5]))
  {
    var p, p' := Pool(0, [5]), Pool(6, [5, 5]);
    // ? assert Step(p, p');
    // ? assert Grab(p, p', 4);
    // ? assert p' == p.(next := 6, used := p.used + [5]);
    assert Grab(p, p', 5);                // ◀ R1
  }

  // R2 · `assert t[a] == t[b];` (mentioning the terms that break a `forall`) changes the CONTEXT.
  // !Distinct(p) is `exists i, j :: 0 <= i < j < |p.used| && p.used[i] == p.used[j]`: a goal
  // with a witness again, the pair (i, j). The verifier tries only index terms already in the
  // proof, so it does not find the pair (0, 1) by itself, even on a literal. Asserting the
  // offending entries puts p.used[0] and p.used[1] into the proof, and the `forall` fails there.
  lemma R2_refute()
    ensures !Distinct(Pool(6, [5, 5]))
  {
    var p := Pool(6, [5, 5]);
    // ? assert !Distinct(p);
    assert p.used[0] == p.used[1];        // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R1: Distinct is not inductive. A counterexample to induction (CTI) is a pair
  // p, p' with Distinct(p), Step(p, p') and !Distinct(p'). p need not be reachable: here the
  // counter is 0 while id 5 is already used, which no run from Init produces, since every
  // reachable pool has all used ids below next. Distinct alone does not say that, so Grab may
  // hand out 5 again. The fix, in later problems, is a stronger invariant that adds the missing
  // fact (here: every used id is below next).
  //   name the step (R1), show the repeated id (R2), then assert the whole goal at p, p' (R1).
  lemma W1_not_inductive()
    ensures exists p, p' :: Distinct(p) && Step(p, p') && !Distinct(p')
  {
    var p := Pool(0, [5]);
    var p' := Pool(6, [5, 5]);
    // ? assert Distinct(p);
    // ? assert Init(p);
    assert Grab(p, p', 5);                                    // ◀ W1
    assert p'.used[0] == p'.used[1];                          // ◀ W1
    assert Distinct(p) && Step(p, p') && !Distinct(p');       // ◀ W1
  }
}
