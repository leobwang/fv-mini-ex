/* Guide for E135 (Process state transitions).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe inside a
    function body is a different line of code on purpose: uncomment it and see where the error
    lands.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E135_process_state_transitions/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny E135` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a door, not a process).
Assumed: Dafny basics (datatypes, functions with `ensures`, lemmas, sets and `in`); `match` on a
pair with wildcard cases (E055); tuples `(a, b, c)` (E058).
*/
module E135Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A door. Shut: closed, not locked. Ajar: open. Locked: closed and locked. Actions: Open,
  // Close, Lock, Unlock. Moves is the door's transition table: a triple (d, a, t) in Moves says
  // "in state d, action a takes the door to state t". There are four legal moves; any other
  // action in any state is not a move (opening a locked door, locking an open one).
  datatype Door = Shut | Ajar | Locked
  datatype Act = Open | Close | Lock | Unlock

  const Moves: set<(Door, Act, Door)> := {
    (Shut, Open, Ajar),
    (Ajar, Close, Shut),
    (Shut, Lock, Locked),
    (Locked, Unlock, Shut)
  }

  // ==== Part R ===============================================================================

  // R1 · a transition table `const Moves: set<(Door, Act, Door)> := { … }` and the membership
  // test `(d, a, t) in Moves` change the CONTEXT: `(d, a, t) in Moves` is known to mean "equals
  // one of the listed triples", and two triples are equal exactly when all three parts are. So
  // from a membership the verifier reads off which row it is, and a triple that matches no row
  // is known not to be a member, even for every t at once. R1_FromLocked: the only move out of
  // Locked is Unlock, to Shut.
  lemma R1_FromLocked(a: Act, t: Door)
    requires (Locked, a, t) in Moves      // ◀ R1
    ensures a == Unlock
    ensures t == Shut
  {
    // ? assert (Shut, Lock, Locked) in Moves;
    // ? assert (Locked, Open, Ajar) in Moves;
    // ? assert forall u :: (Ajar, Lock, u) !in Moves;
  }

  // R2 · `match (d, a) { case (Shut, Open) => … case _ => … }` with the wildcard LAST changes
  // the GOAL LIST: the value at (d, a) is the first case whose pattern fits, so each listed pair
  // gets its own value and `case _` gives every pair not listed above it. One case per row of a
  // table: the row (d, a, t) becomes `case (d, a) => t`. The wildcard placed FIRST fits every
  // pair, so the cases below it are never reached (Dafny warns "this branch is redundant" on
  // them, and warnings fail the checker). R2_Next is part of the door's step function.
  function R2_Next(d: Door, a: Act): Door {
    match (d, a)
    // ? case _ => d
    case (Shut, Open) => Ajar             // ◀ R2
    case (Ajar, Close) => Shut
    case _ => d
  }

  lemma R2_Test()
    ensures R2_Next(Shut, Open) == Ajar
    ensures R2_Next(Locked, Open) == Locked
  {
  }

  // R3 · an "a legal move, or ignored" ensures,
  //   ensures (d, Lock, F(d)) in Moves || (F(d) == d && forall t :: (d, Lock, t) !in Moves)
  // changes the GOAL LIST: every branch of F's body must give one of the two. Where a move
  // exists, the answer must be its target (the left side). Where none exists, the answer must be
  // d itself (the right side, whose forall the verifier proves from the table, R1). An error is
  // reported at the value of the branch that breaks it. R3_Lock: what Lock does to the door.
  function R3_Lock(d: Door): Door
    ensures (d, Lock, R3_Lock(d)) in Moves || (R3_Lock(d) == d && forall t :: (d, Lock, t) !in Moves)
  {
    // ? if d == Ajar then Locked else
    if d == Shut then Locked else         // ◀ R3
    d
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the whole door. One case per row of Moves (R1, R2), the wildcard last for
  // every pair that is not a move, and the "legal or ignored" ensures checked case by case (R3).
  // The probe is a wrong row: `(Locked, _)`, a wildcard inside the pair, sends every other action
  // on a locked door to Ajar.
  function W1_Step(d: Door, a: Act): Door
    ensures (d, a, W1_Step(d, a)) in Moves || (W1_Step(d, a) == d && forall t :: (d, a, t) !in Moves)
  {
    match (d, a)
    case (Shut, Open) => Ajar
    case (Ajar, Close) => Shut
    case (Shut, Lock) => Locked
    case (Locked, Unlock) => Shut         // ◀ W1
    // ? case (Locked, _) => Ajar
    case _ => d
  }
}
