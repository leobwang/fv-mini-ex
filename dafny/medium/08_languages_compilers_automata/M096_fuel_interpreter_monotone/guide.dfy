/* Guide for M096 (More fuel never changes a result).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M096_fuel_interpreter_monotone/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M096` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a counter machine with three
  kinds of job and no branching, and a different theorem: two runs that both finish agree).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`).
*/
module M096Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe<T>: a result that may be missing. Nothing = no result, Just(v) = the result v.
  datatype Maybe<T> = Nothing | Just(get: T)

  // A counter machine. A job works on one counter n: nat:
  //   Tick         adds 1 to the counter;
  //   Then(a, b)   runs a, then b from where a stopped;
  //   Loop(body)   runs body again and again while the counter is below 10.
  // Go(j, n, fuel) runs j from counter n. A pass through a Loop needs fuel > 0 and runs the body
  // and the rest of the loop each with fuel - 1; Then gives both parts the same fuel. So fuel
  // bounds the passes of each loop, not the whole run. Nothing means the fuel was too small.
  // (Every job here does stop with enough fuel, but Dafny cannot see that from the definition;
  // the fuel is what makes Go a total function it accepts.)
  datatype Job = Tick | Then(fst: Job, snd: Job) | Loop(body: Job)

  function Go(j: Job, n: nat, fuel: nat): Maybe<nat>
    decreases fuel, j
  {
    match j
    case Tick => Just(n + 1)
    case Then(a, b) =>
      var r := Go(a, n, fuel);
      if r.Nothing? then Nothing else Go(b, r.get, fuel)
    case Loop(body) =>
      if n >= 10 then Just(n)
      else if fuel == 0 then Nothing
      else
        var r := Go(body, n, fuel - 1);
        if r.Nothing? then Nothing else Go(j, r.get, fuel - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `requires Go(Then(a, b), n, fuel) == Just(m)` changes the CONTEXT: Go(Then(a, b), ..)
  // unfolds one level, and the unfolded body can be Just only if the first run is Just. So the
  // verifier knows Go(a, n, fuel).Just? by itself, and `.get` may be read: Go(a, n, fuel).get is
  // the counter where a stopped, the middle point of the run. Nothing is known about a run that
  // does not occur in the hypothesis (the second probe).
  lemma R1_ThenMid(a: Job, b: Job, n: nat, fuel: nat, m: nat)
    requires Go(Then(a, b), n, fuel) == Just(m)
    ensures Go(a, n, fuel).Just?
    ensures Go(b, Go(a, n, fuel).get, fuel) == Just(m)
  {
    // ? assert Go(a, n, fuel) != Nothing;
    // ? assert Go(a, n + 1, fuel).Just?;
  }

  // R2 · `decreases fuel, j` on a lemma changes the GOAL LIST: every recursive call must lower
  // the pair (fuel, j) lexicographically. An induction over a fuel interpreter calls itself on a
  // part of the job with the same fuel (Then), and on the SAME Loop from a new counter with one
  // unit less fuel. The default measure, the parameters in order (j, n, fuel, m), fails at that
  // second kind of call: j stays, and the new counter is not smaller than n.
  // The lemma: the counter never goes down. Each call is an induction hypothesis on a sub-run;
  // {:induction false} makes them necessary (Dafny would otherwise try some by itself).
  lemma {:induction false} R2_GoUp(j: Job, n: nat, fuel: nat, m: nat)
    requires Go(j, n, fuel) == Just(m)
    ensures n <= m
    decreases fuel, j                                           // ◀ R2
  {
    match j
    case Tick =>
    case Then(a, b) =>
      R2_GoUp(a, n, fuel, Go(a, n, fuel).get);                  // ◀ R2
      R2_GoUp(b, Go(a, n, fuel).get, fuel, m);                  // ◀ R2
    case Loop(body) =>
      if n < 10 {
        // ? assert fuel > 0;
        R2_GoUp(body, n, fuel - 1, Go(body, n, fuel - 1).get);  // ◀ R2
        R2_GoUp(j, Go(body, n, fuel - 1).get, fuel - 1, m);     // ◀ R2
      }
  }

  // R3 · two fuels, f <= g, and an `if` on the loop's test. Inside `if n < 10` the CONTEXT has
  // the loop's own case of Go: the f-run finished, so f > 0, and f <= g gives g > 0. Both runs
  // take one pass with one unit less fuel: the g-run from n IS the g - 1 run from n + 1 (the
  // second probe). So the induction hypothesis is called at f - 1 and g - 1, and its ensures is
  // exactly the rest of the g-run. A call at g instead is allowed (f - 1 <= g), but its ensures
  // is about another run, and the postcondition still fails.
  // Outside the `if` the call's requires would not hold: when n >= 10 the loop has stopped.
  // The lemma: Loop(Tick) with more fuel stops at the same counter.
  lemma {:induction false} R3_TicksMore(f: nat, g: nat, n: nat, m: nat)
    requires f <= g && Go(Loop(Tick), n, f) == Just(m)
    ensures Go(Loop(Tick), n, g) == Just(m)
  {
    if n < 10 {
      // ? assert f > 0 && g > 0;
      // ? assert Go(Loop(Tick), n, g) == Go(Loop(Tick), n + 1, g - 1);
      R3_TicksMore(f - 1, g - 1, n + 1, m);   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: two runs of the same job from the same counter, with ANY two fuels, that
  // both finish, finish at the same counter. Induction on the first run, measure (f, j) (R2).
  // Then: R1 names both middle points; the first call makes them equal, the second continues
  // from that one middle point. Loop with a true test: both runs spent fuel (R3), so both
  // calls use f - 1 and g - 1.
  lemma {:induction false} W1_GoSame(j: Job, n: nat, f: nat, g: nat, m1: nat, m2: nat)
    requires Go(j, n, f) == Just(m1) && Go(j, n, g) == Just(m2)
    ensures m1 == m2
    decreases f, j                                                    // ◀ W1
  {
    match j
    case Tick =>
    case Then(a, b) =>
      W1_GoSame(a, n, f, g, Go(a, n, f).get, Go(a, n, g).get);        // ◀ W1
      W1_GoSame(b, Go(a, n, f).get, f, g, m1, m2);                    // ◀ W1
    case Loop(body) =>
      if n < 10 {
        W1_GoSame(body, n, f - 1, g - 1, Go(body, n, f - 1).get, Go(body, n, g - 1).get);  // ◀ W1
        W1_GoSame(j, Go(body, n, f - 1).get, f - 1, g - 1, m1, m2);                        // ◀ W1
      }
  }
}
