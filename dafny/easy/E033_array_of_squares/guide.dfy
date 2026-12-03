/* Guide for E033 (Array of squares).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E033_array_of_squares/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E033` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no squares).
Assumed: Dafny basics (methods, `ensures`, arrays `b.Length` and `b[k]`, `forall` in a contract).
*/
module E033Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: the entries build arrays of plain `int`s. The result is always called `b`.

  // ==== Part R ===============================================================================

  // R1 · `b := new int[n](i => e)` changes the CONTEXT. It allocates an array of length n and
  // fills it with the lambda (e: an expression in the index i): afterwards the verifier knows
  // fresh(b) (b was allocated during the current method, so it is not any object that existed
  // before), b.Length == n, and, for every 0 <= i < n, b[i] == e. The plain `new int[n]` gives
  // fresh(b) and the length, but nothing about the entries (not even that they are 0).
  method R1_init(n: nat) returns (b: array<int>)
    ensures b.Length == n
    ensures forall k :: 0 <= k < n ==> b[k] == 2 * k + 1
  {
    b := new int[n];
    // ? assert b.Length == n && fresh(b);
    // ? assert n > 0 ==> b[0] == 0;
    b := new int[n](i => 2 * i + 1);   // ◀ R1
    // ? assert n > 3 ==> b[3] == 7;
    // ? var c := new int[] [1, 3, 5]; assert c.Length == 3 && c[2] == 5;
  }

  // R2 · `ensures fresh(b)` on a method that returns an array changes the CALLER's CONTEXT. After
  // `var b := Make(…);` the caller knows b did not exist when the caller started, so b differs
  // from every array the caller already had (no aliasing), and the caller may write b's elements
  // without a `modifies` clause. Without it, the caller knows only the other ensures.
  method R2_make(n: nat) returns (b: array<int>)
    ensures fresh(b)                   // ◀ R2
    ensures b.Length == n
  {
    b := new int[n](i => 0);
  }

  method R2_plain(n: nat) returns (b: array<int>)
    ensures b.Length == n
  {
    b := new int[n](i => 0);
  }

  method R2_use(a: array<int>)
    requires a.Length > 0
  {
    var b := R2_make(a.Length);
    assert b != a;
    // ? b[0] := 7;
    // ? var c := R2_plain(1); c[0] := 7;
  }
}
