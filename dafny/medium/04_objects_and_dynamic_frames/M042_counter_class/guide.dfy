/* Guide for M042 (Counter class).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M042_counter_class/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tanks, not counters).
Assumed: Dafny basics (methods, `requires`/`ensures`, assignment, `nat`).
*/
module M042Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Clock: an object with two fields (R1, R2).
  // Tank: a water tank with a level and a capacity. Fill adds water (R3); the methods after the
  // class are callers that use tanks (R4–R6, W1, W2).

  // ==== Part R ===============================================================================

  // R1 · `class C { var f: T  constructor (…) ensures … { f := e; } }`. A class declares a type of
  // OBJECTS: each object has its own copy of every field, and a field can change over time. A
  // constructor makes one object: its `ensures` are the GOAL LIST about the new object's fields,
  // and its body assigns them (`f := e` is short for `this.f := e`; `this` is the object being
  // made). A field the body does not assign has an arbitrary value.
  //
  // R2 · `var c := new C(args);` changes the CONTEXT of the caller: the constructor's `ensures`
  // hold of c (at args), and fresh(c): c was allocated after the current method started, so it
  // differs from every object that existed before. The caller sees only the `ensures`, never the
  // constructor's body.
  class Clock {
    var hours: nat
    var minutes: nat

    constructor (h: nat, m: nat)
      ensures hours == h
      ensures minutes == m                // ◀ R2
    {
      hours := h;
      minutes := m;                       // ◀ R1
    }
  }

  method R2_new(t: Clock) returns (u: Clock)
    ensures u.minutes == 30
  {
    u := new Clock(9, 30);
    // ? assert u.hours == 9;
    // ? assert fresh(u);
    // ? assert u != t;
    // ? assert t.hours == 9;
  }

  // R3 · a method that writes a field: `modifies this` and `old(f)`. A method of a class runs on
  // an object `this` (the `t` in a call `t.Fill(2)`), and `level` in its body means `this.level`.
  // `modifies this` is on the GOAL LIST: the body may assign the fields of `this`, and no other
  // existing object may change. Without it, assigning a field is an error (the probe in Peek).
  // `old(level)` is the field's value when the method started; plain `level` is its value now
  // (at the end, inside an `ensures`). `modifies this` lets EVERY field of `this` change, so a
  // field that stays the same must be promised in an `ensures` (cap == old(cap)): drop it, and
  // callers (R4_call, W2_full) no longer know the capacity after a Fill.
  class Tank {
    var level: nat
    var cap: nat

    constructor (c: nat)
      ensures level == 0 && cap == c
    {
      level := 0;
      cap := c;
    }

    method Fill(k: nat)
      requires level + k <= cap
      modifies this
      ensures level == old(level) + k
      ensures cap == old(cap)             // ◀ R3
    {
      // ? assert level == old(level);
      level := level + k;                 // ◀ R3
      // ? assert cap == old(cap);
    }

    method Peek() returns (x: nat)
      ensures x == level
    {
      // ? level := 0;
      x := level;
    }
  }

  // R4 · a call `t.M(args)` changes the GOAL, then the CONTEXT. First M's `requires` (with t for
  // `this`) becomes a goal at the call: the caller must know it there. Afterwards M's `ensures`
  // are known, with `old(…)` meaning the value just before this call. In the caller's own
  // `ensures` and body, `old(t.level)` is the value when the CALLER started.
  method R4_call(t: Tank)
    requires t.level + 2 <= t.cap         // ◀ R4
    modifies t
    ensures t.level == old(t.level) + 2
  {
    t.Fill(1);
    // ? assert t.level == old(t.level) + 1;
    t.Fill(1);
  }

  // R5 · two objects: `modifies a, b`, and aliasing. Two parameters of a class type may be the
  // SAME object. If a == b, writing a.level also changes b.level. `requires a != b` adds "they
  // are different objects" to the CONTEXT; without it, every write to one may have changed the
  // other. R5_move sets b's level to a's and empties a.
  method R5_move(a: Tank, b: Tank)
    requires a != b                       // ◀ R5
    modifies a, b
    ensures b.level == old(a.level)
    ensures a.level == 0
  {
    b.level := a.level;
    a.level := 0;
    // ? assert b.level == old(a.level);
  }

  // R6 · `ensures fresh(t)` on a FACTORY (a method that returns new objects). fresh(t) means t
  // was allocated after the method started. A caller sees only the callee's `ensures`, so it
  // knows t is new (and differs from all its own objects) only when the callee promises
  // fresh(t). A fresh object may also be changed by the caller without a `modifies` clause (the
  // probe in R6_client).
  method R6_make(c: nat) returns (t: Tank)
    ensures fresh(t)                      // ◀ R6
    ensures t.level == 0 && t.cap == c
  {
    t := new Tank(c);
  }

  method R6_client(u: Tank) returns (t: Tank)
    ensures t != u
  {
    t := R6_make(10);
    // ? t.Fill(1);
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: add one unit to each of two tanks. Each call's `requires` must be known at that
  // call (R4). The first call changes only a; b keeps its level only because a != b (R5). If
  // a == b, the second call's `requires` can fail too, since the first call used up the room.
  method W1_both(a: Tank, b: Tank)
    requires a != b                       // ◀ W1
    requires a.level + 1 <= a.cap && b.level + 1 <= b.cap
    modifies a, b
    ensures a.level == old(a.level) + 1
    ensures b.level == old(b.level) + 1
  {
    a.Fill(1);
    // ? assert b.level == old(b.level);
    b.Fill(1);
  }

  // W2 · R2 + R4 + R6: a factory that fills the tank it made. The constructor's `ensures` give
  // Fill's `requires` (R2, R4), and t is fresh, so this method may call Fill on it with no
  // `modifies` clause (R6).
  method W2_full(c: nat) returns (t: Tank)
    ensures fresh(t) && t.level == c && t.cap == c
  {
    t := new Tank(c);
    // ? assert t.level + c <= t.cap;
    t.Fill(c);                            // ◀ W2
  }
}
