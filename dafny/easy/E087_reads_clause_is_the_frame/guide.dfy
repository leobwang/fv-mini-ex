/* Guide for E087 (The reads clause is the frame).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E087_reads_clause_is_the_frame/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E087` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Cell, no sum of two cells).
Assumed: Dafny basics, plus classes with `var` fields, `modifies` on a method, and `opaque function`
(E049: outside its own body, the verifier does not see an opaque function's definition).
*/
module E087Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A box holding one int. Twice(p) is 2 * p.v. The three versions differ only in their frame
  // (`reads`) and in whether the body is hidden (`opaque`):
  //   Twice      opaque, reads p     callers see: a function of the object p, nothing else
  //   TwiceAll   opaque, reads *     callers see: a function of the whole heap
  //   TwiceOpen  not opaque, reads * callers see: the body 2 * p.v itself
  class Box {
    var v: int
  }

  opaque function Twice(p: Box): int
    reads p
  {
    2 * p.v
  }

  opaque function TwiceAll(p: Box): int
    reads *
  {
    2 * p.v
  }

  function TwiceOpen(p: Box): int
    reads *
  {
    2 * p.v
  }

  // ==== Part R ===============================================================================

  // R1 · `reads p` on a function changes the GOAL LIST. A function may read the fields of only
  // the objects its `reads` clause lists; with no clause it reads no object at all, so a body that
  // mentions p.v is an error ("insufficient reads clause to read field": the probe below). The
  // clause is checked against the body only: `reads p` and `reads *` (every object) both let the
  // body read p.v, so the body alone cannot tell you which frame to choose.
  // ? opaque function NoFrame(p: Box): int { 2 * p.v }
  // ? opaque function StarFrame(p: Box): int reads * { 2 * p.v }

  // R2 · `reads p` (what callers learn) changes the CONTEXT. Even when the body is hidden, a
  // caller knows the function's value depends only on the listed objects (the "frame axiom"). So
  // after writing an object q that the verifier knows is not p, Twice(p) keeps its value. Without
  // `q != p`, q might be p itself, and the value is forgotten.
  method R2_frame(p: Box, q: Box)
    requires q != p                     // ◀ R2
    modifies q
  {
    var t := Twice(p);
    q.v := 5;
    assert Twice(p) == t;
  }

  // R3 · `reads *` (what callers learn) changes the CONTEXT: the function may depend on every
  // object, so after ANY write the verifier forgets its value, even a write to an object that is
  // certainly not p. The frame axiom gives nothing. A transparent body hides the problem: the
  // verifier unfolds TwiceOpen(p) to 2 * p.v, and p.v did not change, so the frame is never
  // consulted. That is why a frame exercise needs an opaque function.
  method R3_star(p: Box, q: Box)
    requires q != p
    modifies q
  {
    var t := TwiceAll(p);
    var w := TwiceOpen(p);
    q.v := 5;
    // ? assert TwiceAll(p) == t;
    // ? assert TwiceOpen(p) == w;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a function of two objects of different kinds, a box and an array. Its frame
  // lists both (R1), so a write to a third object known to be different keeps its value (R2). A
  // write to an object IN the frame (the probe writes a[0]) forgets it: the verifier knows only
  // that the function may now give something else.
  // `modifies q, a` only permits writes: an object the method may write but does not keeps the
  // function's value, because the frame axiom looks at what was actually written.
  opaque function W1_Scaled(p: Box, a: array<int>): int
    requires a.Length > 0
    reads p, a
  {
    p.v * a[0]
  }

  method W1_client(p: Box, a: array<int>, q: Box)
    requires a.Length > 0
    requires q != p                     // ◀ W1
    modifies q, a
  {
    var t := W1_Scaled(p, a);
    q.v := 1;
    // ? a[0] := 3;
    assert W1_Scaled(p, a) == t;
  }
}
