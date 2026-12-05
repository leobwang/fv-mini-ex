/* Guide for E130 (24-bit PSN classification).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E130_psn24_classify/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E130` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a compass).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `const`, Euclidean `%`).
*/
module E130Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A compass. A heading is an int in [0, FULL): degrees clockwise from north. A gyro counts
  // whole turns, so its unwrapped angle a: int can be any int; the compass shows a % FULL
  // (370 shows as 10). Turn is the way a pilot turns to face a target heading.
  const FULL: int := 360        // degrees in a full turn
  const HALF_TURN: int := 180   // FULL / 2

  datatype Turn = Hold | Left | Right

  // ==== Part R ===============================================================================

  // R1 · a function with `requires` and a body changes the CONTEXT: wherever Toward(t)
  // appears, the verifier knows it equals the body at t, and on literals it works the body out by
  // itself. The `requires` adds a GOAL at every application Toward(t), in code and in specs alike:
  // 0 <= t < FULL must be known there. Toward(h) is the turn from north to heading h: east of the
  // north-south line is Right, the rest (south included) Left.
  function Toward(h: int): Turn
    requires 0 <= h < FULL
  {
    if h == 0 then Hold else if h < HALF_TURN then Right else Left
  }

  lemma R1_apply(h: int)
    requires 0 < h < HALF_TURN                 // ◀ R1
    ensures Toward(h) == Right
  {
    // ? assert Toward(90) == Right;
    // ? assert Toward(180) == Left;
    // ? assert Toward(400) == Left;
  }

  // R2 · `(b - a) % FULL` (Euclidean `%` on a difference) changes the CONTEXT: it is the
  // clockwise distance from heading a to heading b, a value in 0 .. FULL - 1 even when b < a.
  // Taking `% FULL` of a and b first changes nothing, so it is also the distance between the
  // headings two gyro angles show. When the true difference already lies in 0 .. FULL - 1, the
  // `%` leaves it alone; outside that range the wrap loses whole turns.
  lemma R2_distance(a: int, b: int)
    requires 0 <= b - a < FULL                 // ◀ R2
    ensures (b % FULL - a % FULL) % FULL == b - a
  {
    // ? assert (10 - 350) % FULL == 20;
    // ? assert 0 <= (a - b) % FULL < FULL;
    // ? assert (b % FULL - a % FULL) % FULL == (b - a) % FULL;
    // ? assert a % FULL <= b % FULL;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: which way to turn from heading h to target g. The clockwise distance from h
  // to g decides: less than HALF_TURN is Right; the rest, the exactly-opposite heading
  // included, is Left. SteerInt says the same for gyro angles, where no wrap happens, and
  // W1_agrees checks Steer against it whenever b lies within half a turn of a (b may be exactly
  // HALF_TURN behind a, but must be less than HALF_TURN ahead). W1_tests checks two turns
  // across north (350 to 10 and back) and the tie.
  function Steer(h: int, g: int): Turn
    requires 0 <= h < FULL && 0 <= g < FULL
  {
    if h == g then Hold
    else if (g - h) % FULL < HALF_TURN then Right   // ◀ W1
    else Left
  }

  ghost function SteerInt(a: int, b: int): Turn
  {
    if a == b then Hold else if a < b then Right else Left
  }

  lemma W1_agrees(a: int, b: int)
    requires -HALF_TURN <= b - a < HALF_TURN   // ◀ W1
    ensures Steer(a % FULL, b % FULL) == SteerInt(a, b)
  {
    // ? assert (b % FULL - a % FULL) % FULL != HALF_TURN;
    // ? assert b - a == -HALF_TURN ==> (b % FULL - a % FULL) % FULL == HALF_TURN;
  }

  lemma W1_tests()
    ensures Steer(350, 10) == Right
    ensures Steer(10, 350) == Left
    ensures Steer(0, 180) == Left
  {
  }
}
