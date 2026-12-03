/* Guide for E068 (Modify one field only).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E068_field_frame/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E068` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Dafny basics, plus classes with `var` fields, `modifies` on a method, and `old(e)`.
*/
module E068Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A point with two fields. SetAll writes only x, but its frame is the whole object p, so a
  // caller learns nothing about p.y after the call: `modifies p` allows any field of p to change.
  class Point {
    var x: int
    var y: int
  }

  method SetAll(p: Point, v: int)
    modifies p
    ensures p.x == v
  {
    p.x := v;
  }

  // ==== Part R ===============================================================================

  // R1 · a field frame `modifies p`x` changes the GOAL LIST. Inside the method, only the field x
  // of p may be written; writing p.y is an error. A caller then knows that every other field of
  // p (here p.y), and every field of every other object, has kept its value. The frame is a set
  // of (object, field) pairs: another Point q keeps q.x only when the verifier knows q != p,
  // because q might be p itself. (`reads p`y` on a function has the same form.)
  method R1_SetX(p: Point, v: int)
    modifies p`x
    ensures p.x == v
  {
    p.x := v;
    // ? p.y := v;
  }

  method R1_Client(p: Point, q: Point)
    requires p != q                          // ◀ R1
    modifies p
    ensures p.x == 3 && q.x == old(q.x)
  {
    R1_SetX(p, 3);
    // ? assert p.y == old(p.y);
    // ? SetAll(p, 3); assert p.y == old(p.y);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 in the caller and in the callee. A method whose own frame is `modifies p`x` may call
  // a method whose frame is inside it (R1_SetX writes p`x only), but not one whose frame is
  // larger (SetAll may write any field of p).
  method W1_Bump(p: Point)
    modifies p`x
    ensures p.x == old(p.x) + 1
  {
    R1_SetX(p, p.x + 1);                     // ◀ W1
    // ? SetAll(p, p.x);
  }
}
