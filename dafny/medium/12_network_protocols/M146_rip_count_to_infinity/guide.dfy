/* Guide for M146 (RIP counts to infinity through a routing loop).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M146_rip_count_to_infinity/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M146` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (two counters).
Assumed: Dafny basics (methods with `ensures`, `while` loops with invariants, `assert`, datatypes
and record updates `g.(f := e)`, sequences, `ghost predicate`, `exists` and `forall`), and a
trace of a ghost state machine built from literals with one witness `assert` per step that
takes a parameter (E111).
*/
module M146Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A toy state machine with two counters c[0] and c[1] behind a lock. Init: locked, both 0.
  // Unlock(g, g') has no parameter. Add(g, g', i, k) adds k (1 or 2) to counter i, once
  // unlocked; it names TWO parameters, so GNext, "some step leads from g to g'", hides an
  // `exists i, k` for it. GTrace(t): t starts at GInit and every two consecutive states are one
  // GNext step apart. Even(g) and Five(g) are the targets the methods below reach.
  type Slot = i: int | 0 <= i < 2
  datatype G = G(locked: bool, c: seq<int>)

  ghost predicate GInit(g: G) { g == G(true, [0, 0]) }

  ghost predicate Unlock(g: G, g': G) {
    |g.c| == 2 && g.locked && g' == g.(locked := false)
  }

  ghost predicate Add(g: G, g': G, i: Slot, k: int) {
    |g.c| == 2 && !g.locked && 1 <= k <= 2 && g' == g.(c := g.c[i := g.c[i] + k])
  }

  ghost predicate GNext(g: G, g': G) {
    || Unlock(g, g')
    || (exists i: Slot, k: int :: Add(g, g', i, k))
  }

  ghost predicate GTrace(t: seq<G>) {
    |t| >= 1 && GInit(t[0]) && forall i :: 0 <= i < |t| - 1 ==> GNext(t[i], t[i + 1])
  }

  predicate Six(g: G) { |g.c| == 2 && g.c[0] == 6 }

  ghost predicate Five(g: G) { |g.c| == 2 && g.c[0] == 5 && g.c[1] == 5 }

  // ==== Part R ===============================================================================

  // R1 · `t + [g']` (appending to a trace) changes the CONTEXT: the verifier knows by itself
  // that t + [g'] is one longer, ends in g', and agrees with t at every old index. So GTrace(t)
  // and one GNext step from the last state t[|t| - 1] to g' give GTrace(t + [g']) with no step:
  // the old pairs are t's pairs, and the one new pair is the step. A state at a fixed index,
  // such as t[1], is also unchanged by the append.
  lemma R1_append(t: seq<G>, g': G)
    requires GTrace(t) && GNext(t[|t| - 1], g')
    ensures GTrace(t + [g'])
  {
    // ? assert (t + [g'])[|t|] == g';
    // ? assert |t| >= 2 ==> (t + [g'])[1] == t[1];
    // ? assert GTrace(t + [g', g']);
  }

  // R2 · `assert Add(g, g', i, k);` with BOTH parameters changes the CONTEXT. GNext hides
  // `exists i: Slot, k: int :: Add(g, g', i, k)`, and the verifier never picks a witness: it
  // tries only terms already in the proof. Asserting the step at the right pair (i, k) proves
  // the `exists`. A wrong pair is simply false. Write g' with the step's own update
  // g.(c := g.c[i := …]) and the `g' == …` part holds by itself.
  lemma R2_two_witness()
    ensures GNext(G(false, [0, 0]), G(false, [0, 2]))
  {
    var g, g' := G(false, [0, 0]), G(false, [0, 2]);
    // ? assert GNext(g, g');
    // ? assert Add(g, g', 0, 2);
    assert Add(g, g', 1, 2);                     // ◀ R2
  }

  // R3 · a loop that grows a trace changes the GOAL LIST: after the loop, the verifier knows only
  // the invariants and the negated guard. Two invariants carry the trace: `GTrace(t)` (what has
  // been built is a run) and `g == t[|t| - 1]` (the variable g is its last state, so a step
  // from g extends it, R1). Each pass builds the next state g', asserts the step (R2), appends.
  method R3_loop() returns (t: seq<G>)
    ensures GTrace(t) && Six(t[|t| - 1])
  {
    var g := G(false, [0, 0]);
    t := [G(true, [0, 0]), g];
    while g.c[0] < 6
      invariant GTrace(t)                        // ◀ R3
      invariant g == t[|t| - 1]                  // ◀ R3
      invariant |g.c| == 2 && !g.locked && g.c[0] <= 6 && g.c[0] % 2 == 0
    {
      var g' := g.(c := g.c[0 := g.c[0] + 2]);
      assert Add(g, g', 0, 2);
      t := t + [g'];
      g := g';
    }
  }

  // R4 · an invariant that keeps the step ENABLED changes the CONTEXT inside the loop. The
  // witness assert at the top of a pass proves the step's guard (here !g.locked) about g, and
  // inside the loop the verifier knows about g only the invariants and the guard. A fact true
  // of every state the loop builds (the lock stays open; Add never touches it) must be an
  // invariant, or the step's assert fails on the guard.
  method R4_enabled() returns (t: seq<G>)
    ensures GTrace(t) && Six(t[|t| - 1])
  {
    var g := G(false, [0, 0]);
    t := [G(true, [0, 0]), g];
    while g.c[0] < 6
      invariant GTrace(t) && g == t[|t| - 1]
      invariant |g.c| == 2 && g.c[0] <= 6 && g.c[0] % 2 == 0
      invariant !g.locked                        // ◀ R4
    {
      var g' := g.(c := g.c[0 := g.c[0] + 2]);
      // ? assert !g.locked;
      assert Add(g, g', 0, 2);
      t := t + [g'];
      g := g';
    }
  }

  // R5 · `decreases e` on a loop changes the GOAL LIST: every pass must make e smaller, and e
  // must stay >= 0. For a guard x < hi Dafny guesses hi - x by itself. For a guard that is not
  // a comparison (a predicate such as !Six(g), or A || B) it guesses nothing and reports
  // "cannot prove termination". Your e is proved from the invariants: here the bound
  // g.c[0] <= 6 is what keeps 6 - g.c[0] from going below 0.
  method R5_measure() returns (t: seq<G>)
    ensures GTrace(t) && Six(t[|t| - 1])
  {
    var g := G(false, [0, 0]);
    t := [G(true, [0, 0]), g];
    while !Six(g)
      invariant GTrace(t) && g == t[|t| - 1]
      invariant |g.c| == 2 && !g.locked && g.c[0] % 2 == 0
      invariant g.c[0] <= 6                      // ◀ R5
      decreases 6 - g.c[0]                       // ◀ R5
    {
      var g' := g.(c := g.c[0 := g.c[0] + 2]);
      assert Add(g, g', 0, 2);
      t := t + [g'];
      g := g';
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2 + R2 + R4: two steps per pass. From the unlocked state, each pass adds 1 to
  // c[0], then 1 to c[1], until both are 5.
  //   name the middle state m and assert both steps, each at its own (i, k) (R2);
  //   append both states at once, t + [m, g'], and continue from the last (R1, R3);
  //   the guard reads c[0] only, so c[1] at the end comes from an invariant that RELATES the
  //   two counters; without it the loop proves c[0] == 5 and nothing about c[1].
  method W1_two_steps() returns (t: seq<G>)
    ensures GTrace(t) && Five(t[|t| - 1])
  {
    var g := G(false, [0, 0]);
    t := [G(true, [0, 0]), g];
    while g.c[0] < 5
      invariant GTrace(t) && g == t[|t| - 1]
      invariant |g.c| == 2 && !g.locked && g.c[0] <= 5
      invariant g.c[1] == g.c[0]                 // ◀ W1
    {
      var m := g.(c := g.c[0 := g.c[0] + 1]);
      assert Add(g, m, 0, 1);                    // ◀ W1
      var g' := m.(c := m.c[1 := m.c[1] + 1]);
      // ? assert GTrace(t + [m, g']);
      assert Add(m, g', 1, 1);                   // ◀ W1
      t := t + [m, g'];
      g := g';
    }
  }
}
