/* Guide for E057 (Multiplication table).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E057_array2_initializer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E057` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no products of indices).
Assumed: Dafny basics (methods, `ensures`, one-dimensional arrays, `new int[n](i => e)` as in
E033, `fresh`), and a partial lambda `x requires P => e` (E035).
*/
module E057Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: the entries build tables of plain `int`s. The result is always called `t`.

  // ==== Part R ===============================================================================

  // R1 · `t := new int[r, c]((i, j) => e)` changes the CONTEXT. It allocates a two-dimensional
  // array (type `array2<int>`) with r rows and c columns. Afterwards the verifier knows fresh(t),
  // t.Length0 == r (rows, the FIRST index), t.Length1 == c (columns, the SECOND index), and, for
  // every 0 <= i < r and 0 <= j < c, t[i, j] == e. Without the initializer (`new int[r, c]`) it
  // knows the sizes but nothing about the entries.
  method R1_init(r: nat, c: nat) returns (t: array2<int>)
    ensures t.Length0 == r && t.Length1 == c
    ensures forall i, j :: 0 <= i < r && 0 <= j < c ==> t[i, j] == i + j
  {
    t := new int[r, c];
    // ? assert t.Length0 == r && t.Length1 == c;
    // ? assert fresh(t);
    // ? assert r > 0 && c > 0 ==> t[0, 0] == 0;
    t := new int[r, c]((i, j) => i + j);   // ◀ R1
    // ? assert r > 2 && c > 3 ==> t[2, 3] == 5;
    // ? assert r > 0 && c > 0 ==> t[c - 1, 0] == c - 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a partial lambda: the outer product of two sequences, t[i, j] == a[i] * b[j]. The
  // initializer is a function value checked on its own: inside it the verifier knows only the
  // lambda's `requires`, not that i and j will be in range. So a body that indexes a sequence
  // needs the bounds as a `requires`, and that `requires` must cover every index of the table.
  method W1_outer(a: seq<int>, b: seq<int>) returns (t: array2<int>)
    ensures t.Length0 == |a| && t.Length1 == |b|
    ensures forall i, j :: 0 <= i < |a| && 0 <= j < |b| ==> t[i, j] == a[i] * b[j]
  {
    t := new int[|a|, |b|]((i, j)
           requires 0 <= i < |a| && 0 <= j < |b|    // ◀ W1
           => a[i] * b[j]);
    // ? var u := new int[|a| + 1, |b|]((i, j) requires 0 <= i < |a| && 0 <= j < |b| => a[i] * b[j]);
  }
}
