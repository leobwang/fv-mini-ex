/* Guide for M269 (Simplex monitor: recoverable set by braking).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows a statement that does not verify, on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M269_simplex_braking_monitor/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M269` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cooling oven, not a vehicle).
Assumed: Dafny basics (datatypes, functions and lemmas with `requires`/`ensures`, `if`, sequences
and slices, `forall` in specs, calling a lemma).
*/
module M269Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An oven Oven(heat, time): heat is the temperature above the room's (degrees, never below
  // 0), time counts the fan's ticks so far. Fan(o) is one tick of the cooling fan: heat drops
  // by 2 (but not below 0) and time advances by 1. Fans(o, n) (entry R1) is n ticks of the fan.
  // StaysBelow(o, cap): however long the fan runs from o, the heat is never above cap. It
  // quantifies over every n: nat, so it is a ghost predicate (specs, asserts and lemmas only).
  // Log(o, ks) goes through the slots of ks in order and runs one fan tick in slot k exactly
  // when ks[k] is true (a false slot leaves the oven as it is); like the exercise's Run, it
  // peels off the LAST slot.
  datatype Oven = Oven(heat: nat, time: int)

  function Fan(o: Oven): Oven
  {
    Oven(if o.heat < 2 then 0 else o.heat - 2, o.time + 1)
  }

  ghost predicate StaysBelow(o: Oven, cap: int)
  {
    forall n: nat :: Fans(o, n).heat <= cap
  }

  function Log(o: Oven, ks: seq<bool>): Oven
  {
    if |ks| == 0 then o
    else
      var p := Log(o, ks[..|ks| - 1]);
      if ks[|ks| - 1] then Fan(p) else p
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases n` on a recursive function changes the GOAL LIST: every recursive call must
  // make n smaller, and nothing else. Without it Dafny compares the parameters in order, o first:
  // Fan(o) is a new oven, not a part of o, so the call Fans(Fan(o), n - 1) does not get smaller
  // and termination fails. The probe shows that on literal arguments the verifier computes
  // Fans to the end by itself.
  function Fans(o: Oven, n: nat): Oven
    decreases n                                                 // ◀ R1
  {
    if n == 0 then o else Fans(Fan(o), n - 1)
  }

  lemma R1_compute()
  {
    // ? assert Fans(Oven(5, 0), 3) == Oven(0, 3);
  }

  // R2 · automatic induction follows the lemma's `decreases`, and changes the CONTEXT: a lemma
  // with no attribute may assume its own ensures at every argument tuple that is smaller under
  // its decreases. With `decreases n` that is every oven at n - 1, including Fan(o), which is
  // exactly what Fans(o, n) unfolds to; the empty body verifies. Without it the measure is the
  // parameters in order, Fan(o) is not smaller than o, and the hypothesis is missing.
  lemma R2_cooler(o: Oven, n: nat)
    ensures Fans(o, n).heat <= o.heat
    decreases n                                                 // ◀ R2
  {
  }

  // R3 · generalising the statement (`requires n >= o.heat`, not n == o.heat) changes the
  // CONTEXT of the induction: the hypothesis is used at Fan(o) and n - 1, and its requires must
  // hold there. "n >= heat" survives one tick (heat drops by 2, n by 1); "n == heat" does not
  // (heat - 2 is not n - 1), so the probe's exact statement fails even though it is true.
  lemma R3_ambient(o: Oven, n: nat)
    requires n >= o.heat                                        // ◀ R3
    ensures Fans(o, n).heat == 0
    decreases n
  {
  }
  // ? lemma R3_exact(o: Oven) ensures Fans(o, o.heat).heat == 0 decreases o.heat { }

  // R4 · `forall n: nat ensures Q(n) { L(n); }` (a forall statement) changes the CONTEXT: it
  // proves Q(n) for an arbitrary n, here by one lemma call at that n, and afterwards
  // `forall n: nat :: Q(n)` is known. That is how to prove a ghost predicate whose body is a
  // forall over all times, such as StaysBelow. A lemma call alone is about one n only. The probe,
  // before the statement, shows that not even the instance at one time k is known there.
  lemma R4_below(o: Oven, k: nat)
    ensures StaysBelow(o, o.heat)
  {
    // ? assert Fans(o, k).heat <= o.heat;
    forall n: nat ensures Fans(o, n).heat <= o.heat { R2_cooler(o, n); }   // ◀ R4
  }

  // R5 · asserting one instance of a known forall changes the CONTEXT. A forall fact (here
  // StaysBelow(o, cap)) is used only at terms already in the proof. The goal mentions
  // Fans(Fan(o), n); the fact needs Fans(o, n + 1), which is the same oven, one tick shifted.
  // Asserting that instance puts the term in the proof: the verifier instantiates the fact at
  // n + 1 and unfolds Fans one step, and the forall statement's goal follows.
  lemma R5_shift(o: Oven, cap: int)
    requires StaysBelow(o, cap)
    ensures StaysBelow(Fan(o), cap)
  {
    forall n: nat ensures Fans(Fan(o), n).heat <= cap {
      // ? assert Fans(Fan(o), n) == Fans(o, n + 1);
      assert Fans(o, n + 1).heat <= cap;                        // ◀ R5
    }
  }

  // R6 · a recursive lemma call on the prefix, `L(ks[..|ks| - 1]);`, changes the CONTEXT: it is
  // the induction hypothesis for a fold that peels off the last element (Log here, Run in the
  // exercise): L's ensures for the prefix, the state before the last tick. `{:induction false}`
  // turns Dafny's automatic induction off, so the call is yours to write.
  lemma {:induction false} R6_cools(o: Oven, ks: seq<bool>)
    ensures Log(o, ks).heat <= o.heat
  {
    if |ks| > 0 {
      R6_cools(o, ks[..|ks| - 1]);                              // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4 + R5: an iff between an infinite-horizon property and a finite test. For the
  // oven the heat is highest at the start (R2), so the finite test is o.heat <= cap. One `if` per
  // direction:
  //   test ==> property: a forall statement, one R2 call per n (R4);
  //   property ==> test: assert the instance at the time where the test is decided, n = 0 (R5).
  lemma W1_iff(o: Oven, cap: int)
    ensures StaysBelow(o, cap) <==> o.heat <= cap
  {
    if o.heat <= cap {
      forall n: nat ensures Fans(o, n).heat <= cap { R2_cooler(o, n); }    // ◀ W1
    }
    if StaysBelow(o, cap) {
      // ? assert o.heat <= cap;
      assert Fans(o, 0).heat <= cap;                                         // ◀ W1
    }
  }

  // W2 · R6 + R5: StaysBelow is kept along the whole log, for every ks. Induction on the prefix
  // (R6), then the one-tick fact at the state p before the last slot: a fan tick keeps StaysBelow
  // (R5's lemma at p); an idle slot leaves p as it is.
  lemma {:induction false} W2_logged(o: Oven, ks: seq<bool>, cap: int)
    requires StaysBelow(o, cap)
    ensures StaysBelow(Log(o, ks), cap)
  {
    if |ks| > 0 {
      var p := Log(o, ks[..|ks| - 1]);
      W2_logged(o, ks[..|ks| - 1], cap);                         // ◀ W2
      // ? assert StaysBelow(p, cap);
      R5_shift(p, cap);                                          // ◀ W2
    }
  }
}
