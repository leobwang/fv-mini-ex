/* Guide for E117 (Conflicting operations).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E117_conflicting_operations/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E117` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a parking garage's log).
Assumed: Dafny basics (predicates, lemmas with `requires`/`ensures`, datatypes and their
constructors, `&&`, `||`, `==>`).
*/
module E117Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A parking garage's event log. An Ev is one event: Park(car, spot) (the car parks in that
  // spot), Leave(car, spot) (it leaves the spot), or Honk(car) (it honks: no spot involved).
  // The field car is declared in all three constructors; spot only in Park and Leave.
  datatype Ev = Park(car: nat, spot: nat) | Leave(car: nat, spot: nat) | Honk(car: nat)

  // ==== Part R ===============================================================================

  // R1 · `e.spot` (a field that only some constructors declare) changes the GOAL: it adds
  // `e.Park? || e.Leave?` (e was built by a constructor that has the field) where it is written.
  // A field that every constructor declares, with one name and one type (`e.car`), adds no goal.
  // A test written before the read supplies the goal: `e.Park? || e.Leave?` in front of `&&`, or
  // as the condition of an `if`. Behind the read it is too late: `&&` checks its right side
  // knowing the left side, never the other way round.
  lemma R1_fields(e: Ev) {
    // ? var c := e.car;
    // ? var s := e.spot;
    // ? var s := if e.Park? || e.Leave? then e.spot else 0;
    // ? var b := (e.Park? || e.Leave?) && e.spot == 0;
    // ? var b := e.spot == 0 && (e.Park? || e.Leave?);
    // ? var s := if !e.Honk? then e.spot else 0;
  }

  // R2 · a test lemma (a lemma whose `ensures` rows are instances of a predicate) changes the
  // GOAL LIST: one goal per row. The predicate is not recursive, so the verifier replaces it by
  // its body at the row's arguments, symbolic ones included, and decides the row. Every clause of
  // the body is there for some row: drop one and the row that needs it is the error.
  // R2_DoubleBooked(e, f): two different cars parked in one spot.
  predicate R2_DoubleBooked(e: Ev, f: Ev) {
    && e.Park? && f.Park?
    && e.car != f.car                 // ◀ R2
    && e.spot == f.spot
  }

  lemma R2_Table(c: nat, d: nat, s: nat, r: nat)
    requires c != d && s != r
    ensures R2_DoubleBooked(Park(c, s), Park(d, s))
    ensures !R2_DoubleBooked(Park(c, s), Park(c, s))     // one car, logged twice
    ensures !R2_DoubleBooked(Park(c, s), Park(d, r))
    ensures !R2_DoubleBooked(Park(c, s), Leave(d, s))
  {
    // ? assert R2_DoubleBooked(Park(1, 7), Park(2, 7));
    // ? assert R2_DoubleBooked(Park(c, s), Park(d, r));
  }

  // R3 · a symmetry lemma `ensures P(e, f) == P(f, e)`, for ALL e and f, changes the GOAL: the
  // two sides unfold to the body with e and f swapped, and they must agree on every pair. A
  // condition stated for both sides ("at least one of the two honks") passes with an empty body;
  // the same condition stated for one side only ("e honks") fails.
  // R3_Noisy(e, f): the same car, and at least one of the two events is a honk.
  predicate R3_AnyHonk(e: Ev, f: Ev) {
    || e.Honk?
    || f.Honk?                        // ◀ R3
  }

  predicate R3_Noisy(e: Ev, f: Ev) {
    e.car == f.car && R3_AnyHonk(e, f)
  }

  lemma R3_Sym(e: Ev, f: Ev)
    ensures R3_Noisy(e, f) == R3_Noisy(f, e)
  {
    // ? assert (e.Honk? && e.car == f.car) == (f.Honk? && f.car == e.car);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the spot changes hands. Handover(e, f): e is a Leave and f a Park of the same
  // spot, by a different car. The constructor tests come first, so the two .spot reads are
  // legal (R1); the test lemma pins every clause (R2).
  predicate W1_Handover(e: Ev, f: Ev) {
    && e.Leave? && f.Park?
    && e.car != f.car                 // ◀ W1
    && e.spot == f.spot
  }

  lemma W1_Table(c: nat, d: nat, s: nat, r: nat)
    requires c != d && s != r
    ensures W1_Handover(Leave(c, s), Park(d, s))
    ensures !W1_Handover(Leave(c, s), Park(c, s))        // the same car comes back
    ensures !W1_Handover(Leave(c, s), Park(d, r))
    ensures !W1_Handover(Park(d, s), Leave(c, s))        // the order matters here
    ensures !W1_Handover(Honk(c), Park(d, s))
  {
  }
}
