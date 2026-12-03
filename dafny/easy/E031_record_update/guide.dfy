/* Guide for E031 (Move money).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E031_record_update/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E031` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no accounts, no money).
Assumed: functions with `ensures` (E003) and datatypes with named fields (E019).
*/
module E031Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A pixel on a screen: its column x, its row y, and whether it is lit. One constructor, so a
  // Pixel is a record: every Pixel has all three fields.
  datatype Pixel = Pixel(x: int, y: int, lit: bool)

  // ==== Part R ===============================================================================

  // R1 · a one-constructor datatype is a record. `Pixel(e1, e2, e3)` builds one, with the
  // arguments in the order of the declaration; `p.x` reads a field with no discriminator check
  // (there is only one constructor). An assignment `q := Pixel(…)` changes the CONTEXT: afterwards
  // the verifier knows each field of q. Two records are equal exactly when all fields are equal.
  method R1_record(p: Pixel) returns (q: Pixel)
    ensures q.x == p.x + 1 && q.y == p.y && q.lit == p.lit
  {
    q := p;
    // ? assert q.x == p.x + 1;
    q := Pixel(p.x + 1, p.y, p.lit);   // ◀ R1
    // ? assert q.y == p.y && q.lit == p.lit;
    // ? assert q != p;
  }

  // R2 · the update expression `p.(f := e)` is a copy of p with the field f replaced by e. It is
  // an expression, so it may be a function body. It changes the CONTEXT: the verifier knows
  // p.(f := e).f == e and that every other field equals p's. p itself is unchanged (datatype
  // values are immutable). It is the same value as rebuilding by hand with the constructor (R1),
  // without repeating the fields that stay.
  function R2_Light(p: Pixel): Pixel
    ensures R2_Light(p).lit
    ensures R2_Light(p).x == p.x && R2_Light(p).y == p.y
  {
    // ? assert p.(lit := true).y == p.y;
    // ? assert p.(lit := true) == Pixel(p.x, p.y, true);
    // ? assert p.(lit := true) == p;
    p
    .(lit := true)                     // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: move a pixel dx columns to the right and switch it off. One update expression
  // may replace several fields: `p.(x := e1, lit := e2)`. Each right-hand side is computed from the
  // OLD p, so `p.x + dx` uses p's column. It equals two updates in a row.
  method W1_move_off(p: Pixel, dx: int) returns (q: Pixel)
    ensures q.x == p.x + dx && q.y == p.y && !q.lit
  {
    q := p;
    q := p.(x := p.x + dx, lit := false);   // ◀ W1
    // ? assert q == p.(x := p.x + dx).(lit := false);
    // ? assert q == Pixel(p.x + dx, p.y, false);
  }
}
