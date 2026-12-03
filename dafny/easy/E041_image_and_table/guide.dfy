/* Guide for E041 (Set image and map comprehension).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E041_image_and_table/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E041` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no doubles, no squares).
Assumed: functions with `ensures` (a body that is one expression); `set<int>`, set literals and
the filtering comprehension `set x | x in A && P(x)` (E013); `exists` in a formula.
*/
module E041Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares. They work on sets and maps of plain `int`s.

  // ==== Part R ===============================================================================

  // R1 · the set image `set x | x in A :: f(x)` changes the CONTEXT: afterwards the verifier
  // knows, for every z, that z is in the set exactly when z == f(y) for some y in A, which is
  // written `exists y :: y in A && z == f(y)`. The range (before ::) bounds and filters x, as in
  // a filtering comprehension; the part after :: is the element put into the set for each x.
  // Without `:: f(x)` the set is the filtered x themselves. The verifier finds the witness y
  // for a membership by itself, both ways (first two probes).
  function R1_Succ(A: set<int>): set<int>
    ensures forall z :: z in R1_Succ(A) <==> exists y :: y in A && z == y + 1
  {
    // ? assert forall y :: y in A ==> y + 1 in (set x | x in A :: x + 1);
    // ? assert 4 in (set x | x in A :: x + 1) ==> 3 in A;
    // ? assert A == {1, 2} ==> (set x | x in A :: x + 1) == {2, 3};
    set x | x in A
      :: x + 1                      // ◀ R1
  }

  // R2 · the map comprehension `map k | k in A :: v(k)` changes the CONTEXT: afterwards the
  // verifier knows that its key set `.Keys` is exactly the k allowed by the range (here A), that
  // `j in m` means "j is a key of m", and that looking up a key j gives v(j). The range must
  // bound k, as for sets; the part after :: is required (without it the file does not parse).
  // Looking up `m[j]` needs `j in m` to be known at that point.
  function R2_Shift(A: set<int>, d: int): map<int, int>
    ensures R2_Shift(A, d).Keys == A
    ensures forall k :: k in A ==> R2_Shift(A, d)[k] == k + d
  {
    // ? assert (map k | k in A :: k + d).Keys == A;
    // ? assert forall j :: j in (map k | k in A :: k + d) <==> j in A;
    // ? assert forall j :: j in A ==> (map k | k in A :: k + d)[j] == j + d;
    // ? assert A == {1, 2} ==> (map k | k in A :: k + d)[2] == 2 + d;
    map k | k in A :: k
      + d                           // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the set of all values stored in a map m, as the image of its key set under
  // lookup. The range `k in m.Keys` makes `k in m` known, so `m[k]` after :: is allowed.
  function W1_Stored(m: map<int, int>): set<int>
    ensures forall v :: v in W1_Stored(m) <==> exists k :: k in m && m[k] == v
  {
    // ? assert forall k :: k in m ==> m[k] in (set k | k in m.Keys :: m[k]);
    set k | k in m.Keys
      :: m[k]                       // ◀ W1
  }
}
