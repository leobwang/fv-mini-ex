/* Guide for E065 (A cell object).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E065_cell_class/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E065` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries seen from a caller: which objects a call may change, and which it may not.
Assumed: Dafny basics (methods, `requires`/`ensures`, assignment), and `old(e)` in an `ensures`.
*/
module E065Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Meter: an object with one field, `reading`. R1 is its constructor, R2 its method Double; the
  // methods after the class are the callers that use them.

  // ==== Part R ===============================================================================

  // R1 · `class C { var f: int  constructor (…) ensures … { f := e; } }` and `new C(args)`.
  // A class declares a type of OBJECTS: each object made from it has its own copy of every field
  // (`var f: int`), which can change over time. A constructor makes one: its `ensures` are the
  // GOAL LIST about the new object's fields, and its body assigns them, `f := e` (short for
  // `this.f := e`; `this` is the object being made). A field not yet assigned has no known value.
  // The body may only ASSIGN fields: reading one (`reading := reading + 1;`) or calling a method
  // of `this` is a resolution error ("in the first division of the constructor body (before
  // 'new;'), 'this' can only be used to assign to its fields"), so it cannot be a probe here.
  // In a caller, `var a := new C(args);` runs the constructor and changes the CONTEXT: the
  // constructor's `ensures` hold of `a`, and `a` is fresh, so it differs from every older object.
  class Meter {
    var reading: int

    constructor (start: int)
      ensures reading == start
    {
      reading := start;               // ◀ R1
    }

    // R2 · a method that writes a field: `modifies this` and `old(f)`. A method of the class runs
    // on an object `this` (the `m` in a call `m.Double()`), and `reading` in its body means
    // `this.reading`. Its `ensures` are the GOAL LIST, as for any method. `modifies this` lets the
    // body assign the fields of `this` (comment it out to see "assignment might update an object
    // not in the enclosing context's modifies clause"), and tells every caller that no OTHER
    // object changed. `old(reading)` is the field's value when the call started; plain `reading`
    // is its value now (at the end, in an `ensures`).
    method Double()
      modifies this
      ensures reading == 2 * old(reading)
    {
      // ? assert reading == old(reading);
      reading := 2 * reading;         // ◀ R2
      // ? assert reading == old(reading) + old(reading);
    }
  }

  method R1_new() {
    var a := new Meter(3);
    // ? assert a.reading == 3;
    var b := new Meter(3);
    // ? assert a != b;
    // ? assert a.reading == b.reading;
  }

  method R2_call() {
    var m := new Meter(3);
    m.Double();
    // ? assert m.reading == 6;
    // ? assert m.reading == 3;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 seen from a caller with two objects. `modifies a` lets this method change a; the call
  // a.Double() changes only `this`, which is a. So b keeps its value, but only if b is a different
  // object: for two parameters, `requires a != b` says so. (Two objects from `new` are different
  // without saying so, R1.)
  method W1_frame(a: Meter, b: Meter)
    requires a != b                   // ◀ W1
    modifies a
    ensures a.reading == 2 * old(a.reading)
    ensures b.reading == old(b.reading)
  {
    a.Double();
    // ? assert a.reading == 2 * old(a.reading);
  }

  // W2 · R1 + R2 on fresh objects: no `requires`, no `modifies` needed. The caller allocated both
  // objects, so it may change them (a method may always change objects it allocated), and they
  // are different (both fresh), so a call on one leaves the other alone.
  method W2_fresh() {
    var a := new Meter(1);
    var b := new Meter(5);
    a.Double();
    // ? assert b.reading == 5;
    // ? assert a.reading + b.reading == 7;
  }
}
