/* Guide for E125 (Order status transition).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe inside a
    function body is a different line of code on purpose: uncomment it and see which lemma breaks.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E125_order_status_transition/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E125` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a truck, not an order).
Assumed: Dafny basics (datatypes, functions and predicates, `if-then-else` expressions, lemmas
with `requires`/`ensures`).
*/
module E125Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A truck at a loading dock. Truck(cap, load, st): cap is its space in pallets, load the pallets
  // already on it, st where it is: Loading (at the dock, room left), Full (at the dock, no room)
  // or Departed (gone; nothing changes it any more). Actions: Load(k) puts k more pallets on,
  // Depart sends it off, Inspect looks at it and changes nothing.
  datatype Dock = Loading | Full | Departed
  datatype Truck = Truck(cap: nat, load: nat, st: Dock)
  datatype Act = Load(k: nat) | Depart | Inspect

  // ==== Part R ===============================================================================

  // R1 · `match a { case Load(k) => … case _ => … }` in a function body changes the GOAL LIST:
  // the body is one expression per case, and the function's value at an action is the first case
  // whose pattern fits it. In `case Load(k)` the name k stands for that action's field, in that
  // case only. A last `case _` catches every constructor not listed above it, so a missing case
  // is not an error: it silently gets the catch-all value. R1_Pallets(a): the pallets an action
  // puts on the truck.
  function R1_Pallets(a: Act): nat {
    match a
    case Load(k) => k                     // ◀ R1
    case _ => 0
  }

  lemma R1_Test()
    ensures R1_Pallets(Load(3)) == 3
    ensures R1_Pallets(Depart) == 0
  {
  }

  // R2 · `t.(st := Full)` (datatype update) changes the CONTEXT: it is the truck t with field st
  // replaced, and every field not named keeps t's value. `t.(load := v, st := w)` replaces two
  // fields at once, both computed from the OLD t. An update that writes a field's current value
  // gives t back, equal to it: R2_Same says so for a truck already Loading.
  lemma R2_Same(t: Truck, k: nat)
    requires t.st == Loading              // ◀ R2
    ensures t.(st := Loading) == t
  {
    // ? assert t.(st := Full).cap == t.cap && t.(st := Full).load == t.load;
    // ? assert t.(st := Full) == t;
    // ? assert t.(load := t.load + k, st := Full).load == t.load + k;
  }

  // R3 · a no-op guard `if <not allowed> then t else <change>` changes the GOAL LIST: the
  // change is checked only where it is allowed, and where it is not the answer is t itself, so
  // every fact about t is still true of the result. An event the rules forbid is ignored, not a
  // precondition. R3_Load puts k pallets on only if they fit; R3_Fits says the load never passes
  // the space. `t.cap - t.load` is an int (it may be negative); comparing it is fine.
  function R3_Load(t: Truck, k: nat): Truck {
    if k > t.cap - t.load then t else     // ◀ R3
    t.(load := t.load + k)
  }

  lemma R3_Fits(t: Truck, k: nat)
    requires t.load <= t.cap
    ensures R3_Load(t, k).load <= t.cap
  {
  }

  // R4 · lemmas with frozen empty proofs as the specification change the GOAL LIST. A test lemma
  // `ensures F(<constructor values>) == <value>` is checked by computing F there. A lemma over
  // every truck and action (`requires t.st == Departed ensures R4_Act(t, a) == t`) is checked by
  // trying every action and status by itself. When F is wrong, the error is on the lemma, at its
  // `{}`, never inside F. R4_Act: Depart sends the truck off, everything else changes nothing.
  // R4_Gone: a departed truck ignores every action. The probes are concrete cases.
  function R4_Act(t: Truck, a: Act): Truck {
    match a
    case Depart => t.(st := Departed)
    case _ => t
  }

  lemma R4_Gone(t: Truck, a: Act)
    requires t.st == Departed             // ◀ R4
    ensures R4_Act(t, a) == t
  {
    // ? assert R4_Act(Truck(5, 2, Loading), Inspect) == Truck(5, 2, Loading);
    // ? assert R4_Act(Truck(5, 2, Loading), Depart) == Truck(5, 2, Loading);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: the whole dock. Load(k) on a Loading truck with 0 < k <= cap - load
  // adds k pallets, and the truck becomes Full exactly when the NEW load is cap. Depart only from
  // Full (a truck with room left waits). Inspect and every other action change nothing. Each
  // case: the no-op guard (R3), then an update (R2). The lemmas are the specification (R4). The
  // probe is a wrong guard: refusing the load that fills the truck exactly.
  function W1_Step(t: Truck, a: Act): Truck {
    match a
    case Load(k) =>
      // ? if k == t.cap - t.load then t else
      if t.st != Loading || k == 0 || k > t.cap - t.load then t else        // ◀ W1
      t.(load := t.load + k, st := if t.load + k == t.cap then Full else Loading)
    case Depart =>
      if t.st != Full then t else         // ◀ W1
      t.(st := Departed)
    case Inspect => t
  }

  lemma W1_Tests()
    ensures W1_Step(Truck(5, 2, Loading), Load(1)) == Truck(5, 3, Loading)
    ensures W1_Step(Truck(5, 2, Loading), Load(3)) == Truck(5, 5, Full)
    ensures W1_Step(Truck(5, 2, Loading), Depart) == Truck(5, 2, Loading)
    ensures W1_Step(Truck(5, 5, Full), Depart) == Truck(5, 5, Departed)
  {
  }

  lemma W1_Gone(t: Truck, a: Act)
    requires t.st == Departed
    ensures W1_Step(t, a) == t
  {
  }

  lemma W1_Fits(t: Truck, a: Act)
    requires t.load <= t.cap
    ensures W1_Step(t, a).load <= t.cap
  {
  }
}
