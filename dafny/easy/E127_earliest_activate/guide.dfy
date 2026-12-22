/* Guide for E127 (Earliest legal ACT).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` (`t := t + 1;`) is a broken alternative: uncomment it to see what it breaks.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E127_earliest_activate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E127` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a crossing light, not a DRAM bank).
Assumed: E046 (ghost predicates) and Dafny basics (methods with out-parameters, `requires`/`ensures`,
`if` statements, datatypes, `const`).
*/
module E127Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Ok(a, x, t): t is at or above both lower bounds a and x. A pedestrian light: the walk
  // signal may start at tick t when t is not before the current tick now and at least CLEAR
  // ticks after the car light last turned red (lastRed).
  ghost predicate Ok(a: nat, x: nat, t: nat) { t >= a && t >= x }

  const CLEAR := 5
  datatype Light = Light(lastRed: nat)
  ghost predicate CanWalk(l: Light, now: nat, t: nat) { t >= now && t >= l.lastRed + CLEAR }

  // ==== Part R ===============================================================================

  // R1 · `if t < x { t := x; }` changes the CONTEXT: after it the verifier knows t >= x, that
  // t is still at least its old value, and that t is either its old value or x. Started at
  // t := a, it leaves t = the larger of a and x: a running maximum, one bound at a time.
  method R1_raise(a: int, x: int) returns (t: int)
    ensures t >= a && t >= x
  {
    t := a;
    if t < x { t := x; }          // ◀ R1
    // ? assert t == a || t == x;
    // ? assert t == x;
  }

  // R2 · a minimality postcondition `forall u: nat :: u < t ==> !Ok(a, x, u)` changes the GOAL
  // LIST: one more goal, "no earlier value works". The verifier takes an arbitrary u < t and
  // must find a rule of Ok that u breaks. Being at or above every bound is not enough (a + x is
  // legal too, and late). What makes it work: t EQUALS one of the bounds, so u is below that one.
  lemma R2_least(a: nat, x: nat, t: nat)
    requires Ok(a, x, t)
    requires t == a || t == x     // ◀ R2
    ensures forall u: nat :: u < t ==> !Ok(a, x, u)
  {
    // ? assert Ok(a, x, a + x);
    // ? assert t > 0 ==> !Ok(a, x, t - 1);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the first tick the walk signal may start. Start at now and raise t to the one
  // timing bound (R1). Then t is legal and equal to one of the two bounds, so no earlier tick
  // u >= now is legal (R2): the verifier proves both postconditions with no further step.
  method W1_first_walk(l: Light, now: nat) returns (t: nat)
    ensures CanWalk(l, now, t)
    ensures forall u: nat :: now <= u < t ==> !CanWalk(l, now, u)
  {
    t := now;
    if t < l.lastRed + CLEAR { t := l.lastRed + CLEAR; }   // ◀ W1
    // ? t := t + 1;
  }
}
