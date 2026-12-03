// M042 | Counter class | 8-12 min | class, constructor, this, modifies, fresh
// GOAL
//   Implement the class Counter, whose field count is a nat: the constructor sets count to its
//   argument, Inc adds one to count, Dec subtracts one. Transfer moves one unit from the counter
//   `from` to the counter `to`. MakeTwo is a factory (a method that returns new objects): it
//   returns two new counters, at 0 and at 10.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · ? (the constructor: it has no name)
  1. Assign the field from the parameter: count := … (short for this.count := …).         R1
  Checkpoint. An empty body: one error, "a postcondition could not be proved on this return
  path", on ensures count == start (an unassigned field has an arbitrary value). Before `new;`
  (this problem never needs one), a constructor body may only assign fields: reading count there
  (count := 0; count := count + start;) is a resolution error (rejected before verification,
  like a type error): "in the first division of the constructor body (before 'new;'), 'this'
  can only be used to assign to its fields".
*/

// BEGIN SPEC
class Counter {
  var count: nat

  constructor (start: nat)
    ensures count == start
// END SPEC
  {
    count := start;
  }

  /* SKELETON · Inc
    1. One assignment: the new count from the current one. The spec's modifies this allows
       it; in the ensures, old(count) is the count when Inc started.                       R3
    Checkpoint. An empty body: "a postcondition could not be proved on this return path" on
    ensures count == old(count) + 1.
  */

// BEGIN SPEC
  method Inc()
    modifies this
    ensures count == old(count) + 1
// END SPEC
  {
    count := count + 1;
  }

  /* SKELETON · Dec
    1. The same shape as Inc. count is a nat: the requires count > 0 is what keeps the new
       value a nat.                                                                        R3
    Checkpoints. An empty body: "a postcondition could not be proved on this return path" on
    ensures count == old(count) - 1. Were the requires absent, the assignment would fail "value
    does not satisfy the subset constraints of 'nat'".
  */

// BEGIN SPEC
  method Dec()
    requires count > 0
    modifies this
    ensures count == old(count) - 1
// END SPEC
  {
    count := count - 1;
  }
}

/* SKELETON · Transfer
  1. Call the class methods, one on each counter: decrement from, increment to. At the call
     from.Dec(), Dec's requires (from.count > 0) must be known: Transfer's requires gives it.  R4
  2. The second call changes only its own object. from != to (in the requires) is what tells
     the verifier that it leaves the first counter alone.                                  R5
  Checkpoints. Without the call on from: "a postcondition could not be proved on this return
  path" on ensures from.count == old(from.count) - 1. Without the call on to: the same error on
  ensures to.count == old(to.count) + 1. The two calls in the other order also verify.
*/

// BEGIN SPEC
method Transfer(from: Counter, to: Counter)
  requires from != to && from.count > 0
  modifies from, to
  ensures from.count == old(from.count) - 1
  ensures to.count == old(to.count) + 1
// END SPEC
{
  from.Dec();
  to.Inc();
}

/* SKELETON · MakeTwo
  1. Two new expressions with the right start values. Each result is fresh, and two objects
     allocated separately differ, so the first ensures needs no extra step.                R2, R6
  Checkpoints. b := a instead of a second new: "a postcondition could not be proved on this
  return path" on ensures fresh(a) && fresh(b) && a != b. b := new Counter(0): the same error
  on ensures a.count == 0 && b.count == 10.
*/

// BEGIN SPEC
method MakeTwo() returns (a: Counter, b: Counter)
  ensures fresh(a) && fresh(b) && a != b
  ensures a.count == 0 && b.count == 10
// END SPEC
{
  a := new Counter(0);
  b := new Counter(10);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor and the two class methods are one assignment to count each (R1, R3). Transfer
    and MakeTwo only call class members: methods (R4) and the constructor (R2).
H2. Transfer: Dec's requires must be known at the call (R4); why would the transfer be wrong without
    "from != to" (R5)? MakeTwo: two "new" expressions; separately allocated objects are fresh and
    differ (R2, R6).
H3. from.Dec(); to.Inc();      a := new Counter(0); b := new Counter(10);
*/
