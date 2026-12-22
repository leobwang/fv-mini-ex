/* Guide for M266 (First conflict between two agents' plans).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M266_mapf_first_conflict/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M266` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (one heater's setpoint schedule,
not two robots' plans).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, datatypes, sequences, `for` loops
with invariants, `forall` in specs).
*/
module M266Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A heater follows a schedule of setpoints s: seq<int>, one per hour; after the schedule ends
  // it keeps the last setpoint forever. Hold(s, t) is the setpoint at hour t (t: nat, any hour,
  // also past the end). Hot(s, t, cap): at hour t the setpoint is above cap. Both are ordinary
  // functions, so code may call them. Maybe<T> is an optional result: Nothing, or Just(v).
  datatype Maybe<T> = Nothing | Just(v: T)

  function Hold(s: seq<int>, t: nat): int
    requires |s| >= 1
  {
    if t < |s| then s[t] else s[|s| - 1]
  }

  predicate Hot(s: seq<int>, t: nat, cap: int)
    requires |s| >= 1
  {
    Hold(s, t) > cap
  }

  // ==== Part R ===============================================================================

  // R1 · an invariant over the hours already scanned, `forall u: nat :: u < i ==> !Hot(…)`,
  // changes the GOAL LIST: it is the "nothing bad before k" postcondition with k replaced by i.
  // At `return i` every postcondition is a goal: the invariant gives the hours before i, and
  // the test that just failed gives hour i. Bind the hour as `u: nat`: Hot takes a nat, and an
  // untyped `u` would be an int.
  method R1_firstHotBefore(s: seq<int>, cap: int, n: nat) returns (k: nat)
    requires |s| >= 1
    ensures k <= n
    ensures forall u: nat :: u < k ==> !Hot(s, u, cap)
    ensures k < n ==> Hot(s, k, cap)
  {
    for i := 0 to n
      invariant forall u: nat :: u < i ==> !Hot(s, u, cap)   // ◀ R1
    {
      // ? assert !Hot(s, i, cap);
      if Hot(s, i, cap) { return i; }
      // ? assert forall u: nat :: u < i + 1 ==> !Hot(s, u, cap);
    }
    return n;
  }

  // R2 · `assert !Hot(s, |s| - 1, cap);` (the horizon hour) changes the CONTEXT. From hour
  // |s| - 1 on the setpoint is held, so every later hour looks the same: the verifier knows
  // that by itself (Hold's body unfolds). It does not know "hour |s| - 1 is not hot": the
  // requires is a `forall`, used only at hours already mentioned in the proof. The assert
  // mentions the horizon hour; then every hour u: nat is covered, u < |s| by the requires and
  // u >= |s| by the held setpoint.
  lemma R2_horizon(s: seq<int>, cap: int)
    requires |s| >= 1
    requires forall u: nat :: u < |s| ==> !Hot(s, u, cap)
    ensures forall u: nat :: !Hot(s, u, cap)
  {
    // ? assert Hot(s, |s| - 1, cap) == Hot(s, |s| + 7, cap);
    // ? assert !Hot(s, |s| + 7, cap);
    assert !Hot(s, |s| - 1, cap);   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the first hour, ever, at which the setpoint is above cap.
  //   scan the hours 0 .. |s| - 1, return Just(i) at the first hot one (R1);
  //   invariant: no hot hour before i (R1);
  //   after the loop: the horizon step turns "every u < |s|" into "every u" (R2).
  method W1_firstHot(s: seq<int>, cap: int) returns (r: Maybe<nat>)
    requires |s| >= 1
    ensures r.Nothing? ==> forall u: nat :: !Hot(s, u, cap)
    ensures r.Just? ==> Hot(s, r.v, cap) && forall u: nat :: u < r.v ==> !Hot(s, u, cap)
  {
    for i := 0 to |s|
      invariant forall u: nat :: u < i ==> !Hot(s, u, cap)   // ◀ W1
    {
      if Hot(s, i, cap) { return Just(i); }
    }
    // ? assert forall u: nat :: u < |s| ==> !Hot(s, u, cap);
    // ? assert forall u: nat :: !Hot(s, u, cap);
    assert !Hot(s, |s| - 1, cap);   // ◀ W1
    return Nothing;
  }
}
