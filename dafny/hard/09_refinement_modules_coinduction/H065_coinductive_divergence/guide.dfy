/* Guide for H065 (Diverging loops by coinduction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole declaration shows an alternative on purpose, broken or not.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/09_refinement_modules_coinduction/H065_coinductive_divergence/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H065` runs every experiment and prints what it says.
    To try an idea on a scratch copy outside the repo:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (other programs of the guide's
language, no counter loops of the exercise).
Assumed: M112 and M115 (a greatest predicate, a greatest lemma that calls itself at the next
state, `{:induction false}`), H003 (a lemma with a lexicographic `decreases`) and Dafny basics
(datatypes, `match`, functions, lemmas, `requires`/`ensures`).
*/
module H065Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A second tiny language with one integer register x. Add(k) adds k; Then(p, q) runs p, then
  // q; Rep(body) runs body as long as x > 0. Run(p, x, f) runs p from x with fuel f: Just(y)
  // when p stops at y, Nothing when the fuel runs out first. f bounds the passes of any single
  // Rep, not the passes in total: a Then gives both of its parts the same f (R1_shared).
  // Stops(p, x, y): with some fuel, p stops at y. Spins(p, x), a greatest predicate: p started at
  // x never stops.
  datatype Opt = Nothing | Just(v: int)

  datatype Prog = Add(k: int) | Then(p: Prog, q: Prog) | Rep(body: Prog)

  function Run(p: Prog, x: int, f: nat): Opt
    decreases f, p
  {
    match p
    case Add(k) => Just(x + k)
    case Then(p1, q) =>
      (match Run(p1, x, f)
       case Nothing => Nothing
       case Just(z) => Run(q, z, f))
    case Rep(b) =>
      if x <= 0 then Just(x)
      else if f == 0 then Nothing
      else
        (match Run(b, x, f - 1)
         case Nothing => Nothing
         case Just(z) => Run(p, z, f - 1))
  }

  ghost predicate Stops(p: Prog, x: int, y: int)
  {
    exists f: nat :: Run(p, x, f) == Just(y)
  }

  greatest predicate Spins(p: Prog, x: int)
  {
    match p
    case Add(_) => false
    case Then(p1, q) => Spins(p1, x) || exists z :: Stops(p1, x, z) && Spins(q, z)
    case Rep(b) => x > 0 && (Spins(b, x) || exists z :: Stops(b, x, z) && Spins(p, z))
  }

  // ==== Part R ===============================================================================

  // R1 · `assert Run(p, x, F) == Just(y);` before a goal `exists f :: Run(p, x, f) == Just(y)`
  // (here Stops) changes the CONTEXT: the verifier never invents a fuel, it tries only terms
  // already in the proof. The assert puts the term Run(p, x, F) in, Run unfolds at the literal
  // fuel F, and the exists follows. Too little fuel gives Nothing (the probe in R1_loop), more
  // than enough gives the same Just. One fuel that is enough in every case covers a case split
  // (R1_cases: x = 0 needs no pass of the loop, x = 1 needs one). The fuel is not a total
  // budget: in R1_shared two loops of two passes each stop with fuel 2, because Then gives both
  // of its parts the same fuel.
  lemma R1_witness(x: int)
    ensures Stops(Then(Add(1), Add(1)), x, x + 2)
  {
    assert Run(Then(Add(1), Add(1)), x, 0) == Just(x + 2);   // ◀ R1
  }

  lemma R1_loop()
    ensures Stops(Rep(Add(-1)), 2, 0)
  {
    // ? assert Run(Rep(Add(-1)), 2, 1) == Just(0);
    assert Run(Rep(Add(-1)), 2, 2) == Just(0);                // ◀ R1
  }

  lemma R1_cases(x: int)
    requires 0 <= x <= 1
    ensures Stops(Rep(Add(-1)), x, 0)
  {
    // ? assert Run(Rep(Add(-1)), x, 0) == Just(0);
    assert Run(Rep(Add(-1)), x, 1) == Just(0);                // ◀ R1
  }

  lemma R1_shared()
  {
    // ? assert Run(Then(Rep(Add(-1)), Then(Add(2), Rep(Add(-1)))), 2, 2) == Just(0);
    // ? assert Run(Then(Rep(Add(-1)), Then(Add(2), Rep(Add(-1)))), 2, 1) == Just(0);
  }

  // R2 · `greatest predicate Spins(p, x)` whose body has an `exists z :: Stops(…, z) && Spins(…, z)`
  // changes the CONTEXT where Spins is known and the GOAL where it must be proved. Spins is the
  // greatest solution of its equation: p spins from x unless finitely many unfoldings show it
  // stops. A known Spins(Rep(b), x) unfolds to the guard and the disjunction (first lemma). A
  // negated Spins is often known by unfolding alone: Add never spins, a Rep whose guard fails
  // does not, and neither does a Then of two Adds (the exists has nothing left to spin). A
  // positive Spins is an infinite claim: not even Spins(Rep(Add(1)), 1) follows by itself.
  lemma R2_known(b: Prog, x: int)
    requires Spins(Rep(b), x)                                 // ◀ R2
    ensures x > 0
  {
    // ? assert Spins(b, x) || exists z :: Stops(b, x, z) && Spins(Rep(b), z);
  }

  lemma R2_goal(k: int, x: int)
  {
    // ? assert !Spins(Add(k), x);
    // ? assert !Spins(Rep(Add(k)), 0);
    // ? assert !Spins(Then(Add(-1), Add(1)), x);
    // ? assert Spins(Rep(Add(1)), 1);
  }

  // R3 · a greatest lemma for a loop that spins, `{ assert <body stops at z>; L(z); }`, changes the
  // GOAL LIST. As in M115 it proves Spins up to a hidden depth, for every depth at once. Unfolded
  // once, the goal is the guard (the requires) and a disjunction; prove the side
  // "exists z :: Stops(b, x, z) && Spins(Rep(b), z)". Its two halves come from two steps: the
  // body's stopping fact at the next value z (R1's fuel witness, or a lemma call that ensures it),
  // and the recursive call at z, which gives Spins(Rep(b), z) one level shallower and also puts the
  // term z in for the exists. A call at the same x proves the wrong thing (first declaration probe).
  // Without {:induction false} Dafny tries the coinduction by itself and still fails here, because
  // it never invents the next value (second declaration probe); the attribute keeps every such
  // lemma honest anyway.
  greatest lemma {:induction false} R3_up(x: int)
    requires x > 0
    ensures Spins(Rep(Add(3)), x)
  {
    assert Run(Add(3), x, 0) == Just(x + 3);                  // ◀ R3
    R3_up(x + 3);                                             // ◀ R3
  }
  // ? greatest lemma {:induction false} R3_same(x: int) requires x > 0 ensures Spins(Rep(Add(3)), x) { assert Run(Add(3), x, 0) == Just(x + 3); R3_same(x); }
  // ? greatest lemma R3_auto(x: int) requires x > 0 ensures Spins(Rep(Add(3)), x) { assert Run(Add(3), x, 0) == Just(x + 3); }

  // R4 · `decreases f, p` on a lemma that follows Run's recursion changes the GOAL LIST: every
  // recursive call must lower (fuel, program) lexicographically, as Run's own calls do. The body
  // repeats Run's case split and calls the lemma once at each place where Run calls itself, at
  // the same arguments (in a Rep whose guard holds: at f - 1, for the body and for the loop from
  // the body's result). The call for the loop keeps the program and changes x, so the default
  // measure (p, x, f) fails there. Grows(p): every Add in p adds k >= 0; the fact proved is that
  // a run of such a program never ends below where it started. Without {:induction false}
  // Dafny would supply all four calls itself (the declaration probe).
  predicate Grows(p: Prog)
  {
    match p
    case Add(k) => k >= 0
    case Then(p1, q) => Grows(p1) && Grows(q)
    case Rep(b) => Grows(b)
  }

  lemma {:induction false} R4_grows(p: Prog, x: int, f: nat)
    requires Grows(p) && Run(p, x, f).Just?
    ensures Run(p, x, f).v >= x
    decreases f, p                                            // ◀ R4
  {
    match p
    case Add(k) =>
    case Then(p1, q) =>
      R4_grows(p1, x, f);                                     // ◀ R4
      R4_grows(q, Run(p1, x, f).v, f);                        // ◀ R4
    case Rep(b) =>
      if x > 0 {
        R4_grows(b, x, f - 1);                                // ◀ R4
        R4_grows(p, Run(b, x, f - 1).v, f - 1);               // ◀ R4
      }
  }
  // ? lemma R4_auto(p: Prog, x: int, f: nat) requires Grows(p) && Run(p, x, f).Just? ensures Run(p, x, f).v >= x decreases f, p { }

  // R5 · `forall y | Stops(p, x, y) ensures Q(y) { var f: nat :| Run(p, x, f) == Just(y); … }`
  // changes the GOAL LIST: it proves Q for EVERY value y the program can stop at, one arbitrary y
  // at a time. Inside, Stops(p, x, y) is known, and the `:|` turns its exists into a fuel f you
  // can pass to a lemma about Run. RepEnd (a guide object, by induction on f): when a Rep stops,
  // the register is <= 0.
  lemma {:induction false} RepEnd(b: Prog, x: int, f: nat)
    requires Run(Rep(b), x, f).Just?
    ensures Run(Rep(b), x, f).v <= 0
    decreases f
  {
    if x > 0 { RepEnd(b, Run(b, x, f - 1).v, f - 1); }
  }

  lemma R5_every(b: Prog, x: int)
    ensures forall y | Stops(Rep(b), x, y) :: y <= 0
  {
    forall y | Stops(Rep(b), x, y) ensures y <= 0 {
      // ? assert exists f: nat :: Run(Rep(b), x, f) == Just(y);
      var f: nat :| Run(Rep(b), x, f) == Just(y); RepEnd(b, x, f);   // ◀ R5
    }
  }

  // R6 · proving a NEGATED greatest predicate, !Spins(p, x), changes the GOAL: Spins(p, x) equals
  // its body, so the goal is the negated body, every disjunct false, for every witness z of the
  // exists. When that needs !Spins somewhere else, that is an ordinary induction (not a greatest
  // lemma): a negated gfp is a finite fact, "it stops". Here the countdown loop from x needs
  // !Spins from x - 1, the induction hypothesis. Dafny's own induction would find it (the
  // declaration probe), so the lemma carries {:induction false}.
  lemma {:induction false} R6_down(x: int)
    ensures !Spins(Rep(Add(-1)), x)
  {
    if x > 0 {
      // ? assert !Spins(Rep(Add(-1)), x - 1);
      R6_down(x - 1);                                         // ◀ R6
    }
  }
  // ? lemma R6_auto(x: int) ensures !Spins(Rep(Add(-1)), x) { }

  // R7 · one fuel for two runs, `var m := if g <= h then h else g;` plus a monotonicity lemma at
  // both, changes the CONTEXT: two runs that stop with their own fuels g and h stop with the same
  // results at the larger fuel m. That is how two stopping facts are joined into one run that
  // contains both. The object here is Down(x, f), a countdown from x to 0 that spends one unit of
  // fuel per step, with DownMono (more fuel never changes its result), an induction on f.
  function Down(x: int, f: nat): Opt
  {
    if x <= 0 then Just(x) else if f == 0 then Nothing else Down(x - 1, f - 1)
  }

  lemma {:induction false} DownMono(x: int, f: nat, f': nat)
    requires f <= f' && Down(x, f).Just?
    ensures Down(x, f') == Down(x, f)
    decreases f
  {
    if x > 0 { DownMono(x - 1, f - 1, f' - 1); }
  }

  lemma R7_common(x1: int, x2: int, g: nat, h: nat)
    requires Down(x1, g).Just? && Down(x2, h).Just?
    ensures exists m: nat :: Down(x1, m).Just? && Down(x2, m).Just?
  {
    var m := if g <= h then h else g;
    // ? assert Down(x1, m).Just?;
    DownMono(x1, g, m);                                       // ◀ R7
    DownMono(x2, h, m);                                       // ◀ R7
  }

  // R8 · `if y :| Stops(p, x, y) { … } else { … }` changes the CONTEXT of each branch: in the
  // first, y is a value p stops at; in the second, no such value exists. To use the second fact
  // at a fuel f, the verifier needs the term Stops(p, x, <value>): if Run(p, x, f) were Just, its
  // value would be a y that the branch rules out, so assert Stops at that value. Every program
  // either stops from x, or runs out of every fuel.
  lemma R8_split(p: Prog, x: int)
    ensures (exists y :: Stops(p, x, y)) || forall f: nat :: Run(p, x, f).Nothing?
  {
    if y :| Stops(p, x, y) {
    } else {
      forall f: nat ensures Run(p, x, f).Nothing? {
        if Run(p, x, f).Just? { assert Stops(p, x, Run(p, x, f).v); }   // ◀ R8
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: an outer loop whose body contains an inner loop. From x = 1 or x = 2, the body
  // Then(Rep(Add(-1)), Add(1)) counts down to 0 and adds 1, so it stops at 1 with fuel 2 (an upper
  // bound for both cases, R1). The stopping fact is a lemma of its own, and the greatest lemma
  // calls it, then calls itself at the value the body stops at, 1 (R3). From x = 1 that is the
  // same argument, and correct there: the next value equals x. A call at x is wrong when x = 2
  // (the declaration probe).
  lemma W1_body(x: int)
    requires 1 <= x <= 2
    ensures Stops(Then(Rep(Add(-1)), Add(1)), x, 1)
  {
    assert Run(Then(Rep(Add(-1)), Add(1)), x, 2) == Just(1);  // ◀ W1
  }

  greatest lemma {:induction false} W1_spin(x: int)
    requires 1 <= x <= 2
    ensures Spins(Rep(Then(Rep(Add(-1)), Add(1))), x)
  {
    W1_body(x);                                               // ◀ W1
    W1_spin(1);                                               // ◀ W1
  }
  // ? greatest lemma {:induction false} W1_same(x: int) requires 1 <= x <= 2 ensures Spins(Rep(Then(Rep(Add(-1)), Add(1))), x) { W1_body(x); W1_same(x); }

  // W2 · R6 by structural induction, with a forall statement over the witnesses: a program with
  // no Rep never spins. Flat(p): p has no Rep. For Then(p1, q), !Spins needs !Spins(p1, x) (the
  // induction hypothesis at p1) AND !Spins(q, z) for every z where p1 might stop: a forall
  // statement whose body is one call, `forall z { W2_flat(q, z); }`. A single call at x covers
  // only z = x.
  predicate Flat(p: Prog)
  {
    match p
    case Add(_) => true
    case Then(p1, q) => Flat(p1) && Flat(q)
    case Rep(_) => false
  }

  lemma {:induction false} W2_flat(p: Prog, x: int)
    requires Flat(p)
    ensures !Spins(p, x)
  {
    match p
    case Add(_) =>
    case Then(p1, q) =>
      W2_flat(p1, x);                                         // ◀ W2
      forall z { W2_flat(q, z); }                             // ◀ W2
  }
  // ? lemma {:induction false} W2_one(p: Prog, x: int) requires Flat(p) ensures !Spins(p, x) { match p case Add(_) => case Then(p1, q) => W2_one(p1, x); W2_one(q, x); }
}
