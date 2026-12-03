/* Guide for E025 (Max element value).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E025_max_element/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E025` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no arrays, no
maximum). Part W is left out: the exercise itself is the combination.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays and
bounded `forall` quantifiers).
*/
module E025Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Double(k) = 2 * k. The statement "x is even" is written `exists k :: Double(k) == x`: some k
  // doubles to x. A named function gives the verifier a pattern to look for, Double(...), the way
  // an array element a[...] does in an `exists` over indices.
  function Double(k: int): int { 2 * k }

  // ==== Part R ===============================================================================

  // R1 · proving `exists k :: P(k)` is a GOAL that needs a witness. The verifier does not search
  // for k by itself: it tries only terms it has already seen that fit the pattern (here
  // Double(...)). Once some known fact mentions Double(t) with Double(t) == n, t is the witness
  // and the `exists` is proved. A fact `a[w] == m` does the same for `exists j :: … a[j] == m`.
  lemma R1_witness(n: int)
    requires n % 2 == 0
    ensures exists k :: Double(k) == n
  {
    // ? assert n == 2 * (n / 2);
    // ? assert exists k :: Double(k) == n;
    assert Double(n / 2) == n;   // ◀ R1
  }

  // R2 · `ghost var g := e;` changes the CONTEXT: g == e is known, like any variable. g exists
  // only for the verifier: it is erased from the compiled program, so compiled code may never read
  // it (`x := k;` or `if k == 0 { x := 1; }` below is rejected before verification starts). Ghost
  // code may read compiled values (`k := k + 1;`, invariants, asserts). A loop forgets what it
  // changes, ghost variables included, unless an invariant ties them to the compiled state. Here
  // the ghost k counts the passes, so x == Double(k) is a witness for "x is even" (R1).
  method R2_ghost(n: nat) returns (x: int)
    ensures x >= n
    ensures exists k :: Double(k) == x
  {
    x := 0;
    ghost var k := 0;
    while x < n
      invariant x == Double(k)   // ◀ R2
    {
      x := x + 2;
      k := k + 1;                // ◀ R2
    }
    // ? assert x == Double(k);
    // ? assert k == x / 2;
  }
}
