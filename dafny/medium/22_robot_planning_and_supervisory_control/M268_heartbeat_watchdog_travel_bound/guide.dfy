/* Guide for M268 (A heartbeat watchdog bounds unsupervised travel).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M268_heartbeat_watchdog_travel_bound/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M268` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a rechargeable torch, not a
robot, a watchdog or heartbeats).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes and `match`,
sequences and slices).
*/
module M268Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A rechargeable torch whose battery holds Cap = 6 units. Each event is Shine(n) (the torch is
  // asked to shine for n units; it spends n, but never less than 0 nor more than the charge
  // left) or Charge (the battery is full again, and the meter of units used since the last
  // charge restarts). Torch(charge, used) is the battery's charge and the meter. Life(us) is the
  // torch after the events us, from a full battery. Like the exercise's fold, it peels off the
  // LAST event: Life(us) is Act applied to Life(us[..|us| - 1]) and the last event.
  const Cap := 6

  datatype Use = Shine(n: int) | Charge

  datatype Torch = Torch(charge: int, used: int)

  function Spend(t: Torch, n: int): int
  {
    if n < 0 then 0 else if n > t.charge then t.charge else n
  }

  function Act(t: Torch, u: Use): Torch
  {
    match u
    case Shine(n) => Torch(t.charge - Spend(t, n), t.used + Spend(t, n))
    case Charge => Torch(Cap, 0)
  }

  function Life(us: seq<Use>): Torch
  {
    if |us| == 0 then Torch(Cap, 0) else Act(Life(us[..|us| - 1]), us[|us| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix, `R1_charge(us[..|us| - 1]);`, changes the CONTEXT: the
  // lemma's own `ensures` for the events without the last one becomes known (the induction
  // hypothesis). Life(us) unfolds one event by itself, so with the hypothesis about the torch
  // before the last event, Dafny gets the torch after it. `{:induction false}` keeps Dafny from
  // finding the hypothesis on its own, so the call is visibly the step. The probe before the
  // call is that hypothesis, not yet known.
  lemma {:induction false} R1_charge(us: seq<Use>)
    ensures 0 <= Life(us).charge
  {
    if |us| > 0 {
      // ? assert 0 <= Life(us[..|us| - 1]).charge;
      R1_charge(us[..|us| - 1]);   // ◀ R1
    }
  }

  // R2 · a STRONGER statement changes the GOAL. "The meter never shows more than Cap" is true of
  // every torch Life(us), but an induction on it alone fails: one Act from a torch with
  // used == Cap and a full charge goes past Cap. No reachable torch is like that, but the bound
  // alone does not say so (first probe: the bound is not kept by one event). Prove more
  // instead: also that what has been used plus what is left is Cap. The two together ARE kept
  // by one event (second probe), so the same induction as R1 proves both. The step is the
  // second `ensures`: without it, the lemma states only the bound, and the induction fails.
  lemma {:induction false} R2_sum(us: seq<Use>)
    ensures Life(us).used <= Cap
    ensures Life(us).used + Life(us).charge == Cap   // ◀ R2
  {
    // ? assert forall t: Torch, u: Use :: t.used <= Cap ==> Act(t, u).used <= Cap;
    // ? assert forall t: Torch, u: Use :: t.used <= Cap && t.used + t.charge == Cap ==> Act(t, u).used <= Cap && Act(t, u).used + Act(t, u).charge == Cap;
    if |us| > 0 {
      R2_sum(us[..|us| - 1]);
    }
  }

  // R3 · a capped quantity, written with a function you define (there is no standard library):
  // `Least(a, b)`. A call of a non-recursive function changes the CONTEXT: Dafny unfolds its
  // body where it appears and splits on its `if` by itself. So a capped count grows by one per
  // step until it reaches its cap, then stays: the three ensures below need no proof step. The
  // probes show what is known about Least(d, 4) and what is not.
  function Least(a: int, b: int): int
  {
    if a <= b then a else b
  }

  lemma R3_least(d: int)
    ensures Least(d, 4) <= 4
    ensures d < 4 ==> Least(d + 1, 4) == Least(d, 4) + 1
    ensures 4 <= d ==> Least(d + 1, 4) == Least(d, 4)
  {
    // ? assert Least(d, 4) <= d;
    // ? assert Least(d, 4) == d;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the meter never shows more than Cap. Good(t) names the stronger statement: the
  // charge is not negative (R1) and used plus charge is Cap (R2). W1_good proves Good of every
  // torch Life(us) by the induction of R1. W1_used then calls it: Good gives used <= Cap with
  // no further step. The probe before the call is the bound, not yet known.
  ghost predicate Good(t: Torch)
  {
    0 <= t.charge && t.used + t.charge == Cap
  }

  lemma {:induction false} W1_good(us: seq<Use>)
    ensures Good(Life(us))
  {
    if |us| > 0 {
      W1_good(us[..|us| - 1]);   // ◀ W1
    }
  }

  lemma W1_used(us: seq<Use>)
    ensures Life(us).used <= Cap
  {
    // ? assert Life(us).used <= Cap;
    W1_good(us);   // ◀ W1
  }
}
