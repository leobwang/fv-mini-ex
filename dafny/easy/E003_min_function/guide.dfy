/* Guide for E003 (Min as a function).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E003_min_function/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E003` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no minimum).
Assumed: methods with `returns`/`ensures`, assignment and `if … else` statements (E001, E002).
*/
module E003Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares. They work on plain `int`s.

  // ==== Part R ===============================================================================

  // R1 · `function F(x: int): int ensures Q { e }` changes the GOAL LIST. The body is ONE
  // expression e (no statements, no `:=`, no `return`): F(x) is e. Each `ensures Q` of a function
  // (Q a formula) is a goal about that expression, written with the call F(x) standing for the
  // result. An expression may span several lines.
  function R1_Next(x: int): int
    ensures R1_Next(x) > x
  {
    x
    + 1                    // ◀ R1
  }

  // R2 · the conditional expression `if c then e1 else e2` changes the CONTEXT inside it: in e1
  // the verifier knows c, in e2 it knows !c. Both arms are required (an expression always has a
  // value). It is the expression form of the `if … else` statement. To probe inside a function
  // body, put `assert P;` (P a formula) in front of the expression: `assert P; e` is an
  // expression too.
  function R2_Clamp0(x: int): int
    ensures R2_Clamp0(x) >= 0
    ensures R2_Clamp0(x) >= x
  {
    // ? assert x >= 0;
    if x < 0 then 0 else   // ◀ R2
    x
  }

  // R3 · a function call F(t) changes the CONTEXT. In code, `r := F(t);` gives r == F(t), and the
  // verifier also knows F's body at t (for a function like these, without recursion). A method's
  // body is hidden from its callers: they know only its `ensures`. So functions may appear in
  // specs (`ensures r == F(x)`), methods may not; and code may call both.
  function R3_Twice(x: int): int { x + x }

  method R3_call(x: int) returns (r: int)
    ensures r == 2 * x
  {
    r := x;
    // ? assert r == 2 * x;
    r := R3_Twice(x);      // ◀ R3
    // ? assert r == x + x;
  }

  method R3_TwiceM(x: int) returns (r: int)
  {
    r := x + x;
  }

  method R3_method(x: int)
  {
    var t := R3_TwiceM(x);
    // ? assert t == x + x;
    var u := R3_Twice(x);
    // ? assert u == x + x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the distance between two numbers, as a function, and a method that calls it
  // with the arguments the other way round. W1_Dist's ensures says only `>= 0`, so the method's
  // ensures holds because the verifier sees the body at both argument orders: the two calls are
  // equal though they are written differently.
  function W1_Dist(a: int, b: int): int
    ensures W1_Dist(a, b) >= 0
  {
    if a < b then b - a else   // ◀ W1
    a - b
  }

  method W1_swap(a: int, b: int) returns (d: int)
    ensures d == W1_Dist(a, b)
  {
    d := W1_Dist(b, a);
    // ? assert d >= 0;
    // ? assert d == b - a;
  }
}
