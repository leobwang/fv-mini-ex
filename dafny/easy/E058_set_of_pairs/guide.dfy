/* Guide for E058 (Inversion pairs).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E058_set_of_pairs/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E058` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry combined with sequence indexing, on an object that is not the exercise's (no
inversions, no comparison of two elements of one sequence).
Assumed: Dafny basics (methods, `ensures`, sequences and indexing `s[i]`), set literals `{1, 2}`,
and a set comprehension with ONE bound variable, `set y | y in s :: 2 * y` (E041).
*/
module E058Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry builds a set of pairs of plain `int`s. The result is always called r.

  // ==== Part R ===============================================================================

  // R1 · `r := set x, y | R :: (x, y)` changes the CONTEXT. The comprehension has TWO bound
  // variables, x and y, a range R (a boolean expression over both) and, after the ::, the term
  // that becomes the element: here the pair (x, y), of type (int, int). Afterwards the verifier
  // knows, for every a and b: (a, b) in r exactly when R holds with x := a and y := b. The range
  // must bound EACH variable (x in A, 0 <= i < n, …); otherwise the file does not resolve ("the
  // result of a set comprehension must be finite"). One variable p ranging over pairs is not
  // bounded by conditions on p.0 and p.1, so a set of pairs needs one variable per component.
  method R1_product(A: set<int>, B: set<int>) returns (r: set<(int, int)>)
    ensures forall x, y :: (x, y) in r <==> x in A && y in B
  {
    r := {};
    // ? assert forall x, y :: x in A && y in B ==> (x, y) in r;
    r := set x, y | x in A && y in B :: (x, y);   // ◀ R1
    // ? assert forall p :: p in r ==> p.0 in A && p.1 in B;
    // ? assert 1 in A && 2 in B ==> (2, 1) in r;
    // ? assert (set x, y | x in {1, 2} && y in {5} :: (x, y)) == {(1, 5), (2, 5)};
  }

  // ==== Part W ===============================================================================

  // W1 · R1 over the positions of two sequences: the matches between a and b, the pairs (i, j)
  // with a[i] == b[j]. The range bounds i by |a| and j by |b|, and only THEN reads a[i] and b[j]:
  // `&&` is short-circuit, so each conjunct may use the ones before it. The same range with the
  // comparison first is still bounded, but reads a[i] where i is not yet known to be in range.
  method W1_matches(a: seq<int>, b: seq<int>) returns (r: set<(int, int)>)
    ensures forall i, j :: (i, j) in r <==> 0 <= i < |a| && 0 <= j < |b| && a[i] == b[j]
  {
    r := {};
    r := set i, j | 0 <= i < |a| && 0 <= j < |b| && a[i] == b[j] :: (i, j);   // ◀ W1
    // ? assert |a| > 0 && |b| > 0 && a[0] == b[0] ==> (0, 0) in r;
    // ? var bad := set i, j | a[i] == b[j] && 0 <= i < |a| && 0 <= j < |b| :: (i, j);
  }
}
