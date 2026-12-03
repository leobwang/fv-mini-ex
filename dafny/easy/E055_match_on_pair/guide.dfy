/* Guide for E055 (Kleene conjunction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E055_match_on_pair/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E055` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used as a statement, on objects that are not the exercise's (no truth values).
Assumed: Dafny basics (functions and methods with `ensures`, `datatype`, `match` on one value).
*/
module E055Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sign = the sign of an integer. Val(s) is that sign as a number: -1, 0 or 1.
  datatype Sign = Neg | Zero | Pos
  function Val(s: Sign): int { match s case Neg => -1 case Zero => 0 case Pos => 1 }

  // A door and the events that act on it (W1).
  datatype Door = Opened | Closed | Locked
  datatype Ev = Push | Pull | Key

  // ==== Part R ===============================================================================

  // R1 · `match (a, b)` with cases `case (p, q) => e`, wildcard `_`, first match wins. Matching
  // on the pair (a, b) looks at both values at once. `_` fits any value. Cases may overlap: they
  // are tried from the top and the FIRST that fits is taken, so a case's CONTEXT holds "no case
  // above fits". A final `case _` catches every pair left over. Here: the sign of a product.
  function R1_mul(a: Sign, b: Sign): Sign
    ensures Val(R1_mul(a, b)) == Val(a) * Val(b)
  {
    match (a, b)
    case (Zero, _) => Zero                 // ◀ R1
    case (_, Zero) =>
      // ? assert a != Zero;
      Zero
    case (Neg, Neg) => Pos
    case (Pos, Pos) => Pos
    case _ =>
      // ? assert a != Zero && b != Zero;
      // ? assert a != b;
      // ? assert a == Neg;
      Neg
  }

  // ==== Part W ===============================================================================

  // W1 · R1 as a statement: `match (s, e) { case (p, q) => stmts … }` in a method. One step of a
  // door: Push opens a closed door, Pull closes an open one, Key locks a closed door and unlocks
  // a locked one; every other (door, event) pair leaves the door as it is (the final `_`).
  method W1_step(s: Door, e: Ev) returns (t: Door)
    ensures s == Locked && e != Key ==> t == Locked
    ensures e == Key && s != Opened ==> t != s
  {
    match (s, e) {
      case (Closed, Push) => t := Opened;
      case (Opened, Pull) => t := Closed;
      case (Closed, Key) => t := Locked;
      case (Locked, Key) => t := Closed;   // ◀ W1
      case _ =>
        // ? assert s != Locked || e != Key;
        // ? assert s == Opened;
        t := s;
    }
  }
}
