/* Guide for M052 (Shapes trait).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M052_shapes_trait/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M052` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no shapes, no perimeters).
Assumed: Dafny basics (methods, `requires`/`ensures`, classes with fields, `new`, `modifies`,
`reads`, `old`).
*/
module M052Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Meter: anything with a reading that Tick(d) raises by exactly 2 * d. A trait declares members;
  // the ones without a body must get one in every class that `extends Meter`.
  trait Meter {
    function Reading(): nat
      reads this

    method Tick(d: nat)
      modifies this
      ensures Reading() == old(Reading()) + 2 * d
  }

  // ==== Part R ===============================================================================

  // R1 · a constructor's body changes the CONTEXT at its end: each field holds what the body
  // assigned. A field the body never assigns holds an arbitrary value of its type (not 0, not
  // false), so an `ensures` about it cannot be proved. Callers of `new` know only the `ensures`.
  class R1_Lamp {
    var watts: nat
    var on: bool

    constructor (w: nat)
      ensures watts == w && !on
    {
      watts := w;     // ◀ R1
      on := false;    // ◀ R1
    }
  }

  method R1_use() {
    var l := new R1_Lamp(60);
    // ? assert l.watts == 60;
  }

  // R2 · `class C extends T` with a body for T's function changes the CONTEXT: inside C, and for
  // any receiver the verifier knows is a C, `Reading()` unfolds to C's body. So the trait's
  // `ensures` on Tick becomes a plain fact about C's fields, and the body's assignments prove it.
  class R2_Odometer extends Meter {
    var km: nat

    constructor ()
      ensures km == 0
    {
      km := 0;
    }

    function Reading(): nat
      reads this
    {
      2 * km
    }

    method Tick(d: nat)
      modifies this
      ensures Reading() == old(Reading()) + 2 * d
    {
      // ? assert Reading() == 2 * km;
      km := km + d;     // ◀ R2
    }
  }

  // R3 · the override's `ensures` changes the GOAL LIST: besides proving its own body, a class
  // method must show that its `ensures` imply the trait's `ensures` (the override check). Restating
  // the trait's `ensures` passes it; an override may add more `ensures` (here, the calls counter).
  class R3_Pedometer extends Meter {
    var steps: nat
    var calls: nat

    constructor ()
      ensures steps == 0 && calls == 0
    {
      steps, calls := 0, 0;
    }

    function Reading(): nat
      reads this
    {
      2 * steps
    }

    method Tick(d: nat)
      modifies this
      ensures Reading() == old(Reading()) + 2 * d   // ◀ R3
      ensures calls == old(calls) + 1
    {
      steps, calls := steps + d, calls + 1;
    }
  }

  // R4 · a call through the trait (`m.Tick(1)` with `m: Meter`) changes the CONTEXT by the TRAIT's
  // `ensures` only. Which class runs is decided at run time, so an extra `ensures` of the class is
  // not known after it; a direct call `p.Tick(1)` with `p: R3_Pedometer` knows both.
  method R4_dispatch(p: R3_Pedometer)
    modifies p
    ensures p.Reading() == old(p.Reading()) + 2
  {
    var m: Meter := p;
    m.Tick(1);     // ◀ R4
    // ? assert p.calls == old(p.calls) + 1;
  }

  method R4_direct(p: R3_Pedometer)
    modifies p
  {
    p.Tick(1);
    // ? assert old(p.calls) + 1 == p.calls;
  }

  // R5 · `modifies this` on the trait's method with `reads this` on its function changes the
  // CONTEXT after a call on a: every object other than a keeps its fields, so b.Reading() keeps its
  // value. This needs a != b to be known: say so for parameters; objects from two `new`s differ.
  method R5_frame(a: Meter, b: Meter)
    requires a != b     // ◀ R5
    modifies a
    ensures b.Reading() == old(b.Reading())
  {
    a.Tick(1);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a class with two fields where Tick moves only one of them. The constructor
  // sets both (R1); Reading is written from the fields (R2); the override restates the trait's
  // `ensures` and its body makes it true (R2, R3).
  class W1_Taxi extends Meter {
    var base: nat
    var km: nat

    constructor (b: nat)
      ensures base == b && km == 0
    {
      base := b;     // ◀ W1
      km := 0;
    }

    function Reading(): nat
      reads this
    {
      base + 2 * km
    }

    method Tick(d: nat)
      modifies this
      ensures Reading() == old(Reading()) + 2 * d
    {
      km := km + d;     // ◀ W1
    }
  }

  // W2 · R4 + R5: class objects put in a seq<Meter> with an upcast `x as Meter`, one of them
  // ticked through the seq. Only the trait's `ensures` is used at that call (R4); the other object
  // keeps its reading because the two come from different `new`s (R5).
  method W2_client() returns (t: W1_Taxi, o: R2_Odometer)
    ensures t.Reading() == 5 && o.Reading() == 8
  {
    t := new W1_Taxi(5);
    o := new R2_Odometer();
    var ms: seq<Meter> := [t as Meter, o as Meter];
    // ? assert ms[1] == o;
    // ? assert ms[0] != ms[1];
    ms[1].Tick(4);     // ◀ W2
    // ? assert o.km == 4;
  }
}
