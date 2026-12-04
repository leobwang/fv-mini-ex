/* Guide for E124 (Pre-trade risk check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe inside a
    predicate body is an extra rule: uncomment it to see which test catches it.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E124_pre_trade_risk_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a lift, not an exchange).
Assumed: E004 (predicates, test lemmas, `%`, one rule per line with a leading `&&`) and Dafny
basics (datatypes, functions with `requires`/`ensures`).
*/
module E124Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A lift in a building with floors 0 .. TOP. A Move(dir, floors) goes Up or Down by `floors`
  // floors; one move may cover at most MAXHOP floors. A move from floor f lands on f + floors
  // (Up) or f - floors (Down).
  const TOP := 20
  const MAXHOP := 5
  datatype Dir = Up | Down
  datatype Move = Move(dir: Dir, floors: nat)

  // ==== Part R ===============================================================================

  // R1 · datatype values change the CONTEXT. Every value is built by exactly one constructor, so
  // ruling one out decides it: from m.dir != Up the verifier knows m.dir == Down. `m.dir == Up`
  // and `m.dir.Up?` are the same test. A constructor applied to literals, Move(Up, 3), is a value
  // whose fields are known: Move(Up, 3).floors == 3. A `nat` field is >= 0 and nothing more.
  lemma R1_values(m: Move)
    requires m.dir != Up              // ◀ R1
    ensures m.dir == Down
  {
    // ? assert m.dir.Down?;
    // ? assert Move(Up, 3).floors == 3 && Move(Up, 3) != Move(Down, 3);
    // ? assert m.floors > 0;
  }

  // R2 · `const TOP := 20` and a chained comparison `lo <= x <= hi` change the CONTEXT. A
  // constant's value is known everywhere it is used. `lo <= x <= hi` means lo <= x && x <= hi,
  // and `0 < x <= hi` means 0 < x && x <= hi: one range rule, written once.
  lemma R2_chain(x: int)
    requires 0 < x <= TOP             // ◀ R2
    ensures 1 <= x && x <= 20
  {
    // ? assert TOP == 20;
    // ? assert x <= TOP && 0 < x;
    // ? assert x < TOP;
  }

  // R3 · a let `var g := e; body` and an if-then-else expression `if c then e1 else e2` change
  // the CONTEXT where they are used: inside body, g is the value of e, and the if-then-else is e1
  // where c is known and e2 where !c is known. Naming a value first keeps the rule after it
  // short. R3_Lands(f, m): the move from floor f lands on a floor 0 .. TOP.
  predicate R3_Lands(f: int, m: Move)
  {
    var g := if m.dir == Up then f + m.floors else f - m.floors;
    0 <= g <= TOP
  }

  lemma R3_down(f: int, m: Move)
    requires 0 <= f <= TOP
    requires m.dir == Down && m.floors <= f     // ◀ R3
    ensures R3_Lands(f, m)
  {
    // ? assert R3_Lands(f, Move(Down, 0));
    // ? assert R3_Lands(f, Move(Up, 1));
  }

  // R4 · boundary tests change the GOAL LIST: each `ensures` of a test lemma is one goal on the
  // predicate. To pin a range rule down, test the boundary values themselves (accepted) and one
  // step outside each (rejected). Then `<` written for `<=`, or a missing bound, fails a test.
  // The probe inside the body adds a rule with the wrong bound.
  predicate R4_ShortHop(m: Move)
  {
    && 0 < m.floors                   // ◀ R4
    && m.floors <= MAXHOP             // ◀ R4
    // ? && m.floors < MAXHOP
  }

  lemma R4_tests()
    ensures R4_ShortHop(Move(Up, 1)) && R4_ShortHop(Move(Down, 5))
    ensures !R4_ShortHop(Move(Up, 0))
    ensures !R4_ShortHop(Move(Down, 6))
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: a safe move is short (R2's chained range) and lands in the building
  // (R3's let). One test lemma per rule (R4). W1_on_the_way is about EVERY move: if the lift starts
  // inside the building and the whole move lands inside, every floor it passes on the way is
  // inside too, so checking the full move is enough. It verifies with an empty body: from
  // W1_Safe(f, m) the verifier unfolds the body, and a range contains everything between two of
  // its points.
  predicate W1_Safe(f: int, m: Move)
  {
    var g := if m.dir == Up then f + m.floors else f - m.floors;
    && 0 < m.floors <= MAXHOP         // ◀ W1
    && 0 <= g <= TOP                  // ◀ W1
  }

  lemma W1_hop_tests()
    ensures W1_Safe(0, Move(Up, 1)) && W1_Safe(0, Move(Up, 5))
    ensures !W1_Safe(0, Move(Up, 0)) && !W1_Safe(0, Move(Up, 6))
  {
  }

  lemma W1_floor_tests()
    ensures W1_Safe(5, Move(Down, 5)) && W1_Safe(15, Move(Up, 5))
    ensures !W1_Safe(4, Move(Down, 5)) && !W1_Safe(16, Move(Up, 5))
  {
  }

  lemma W1_on_the_way(f: int, m: Move, k: nat)
    requires 0 <= f <= TOP            // ◀ W1
    requires W1_Safe(f, m) && k <= m.floors
    ensures 0 <= (if m.dir == Up then f + k else f - k) <= TOP
  {
    // ? assert k <= MAXHOP;
    // ? assert f + k <= TOP;
  }
}
