/* Guide for E053 (Multiset multiplicity).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E053_multiset_multiplicity/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E053` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entry used twice, on an object that is not the exercise's (no adding of copies).
Assumed: Dafny basics (methods, `requires`/`ensures`, `forall` in an `ensures`), and the multiset
literal `multiset{3, 1, 3}` and conversion `multiset(s)` of a sequence (E014).
*/
module E053Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on a parameter m: multiset<int>. The result is always called r.

  // ==== Part R ===============================================================================

  // R1 · multiplicity `m[x]` and multiplicity update `m[x := n]`. `m[x]` is a nat: the number of
  // copies of x in m, 0 when x is absent (never an index error). The assignment `r := m[x := n];`
  // changes the CONTEXT: afterwards the verifier knows r[x] == n, and r[y] == m[y] for every
  // other y. n must be a nat: a count cannot be negative.
  method R1_update(m: multiset<int>, x: int) returns (r: multiset<int>)
    ensures r[x] == 2
    ensures forall y :: y != x ==> r[y] == m[y]
  {
    // ? assert multiset{3, 1, 3}[3] == 2;
    // ? assert multiset{5, 5}[7] == 0;
    r := m;
    // ? assert r[x] == 2;
    r := r[x := 2];                 // ◀ R1
    // ? assert x in r;
    // ? assert r[x + 1] == m[x + 1];
    // ? assert |r| == |m| - m[x] + 2;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 twice: swap the multiplicities of x and y. Each new count is read from the OLD
  // multiset m, not from the half-updated r: after the first update, r[x] is already m[y].
  method W1_swap_counts(m: multiset<int>, x: int, y: int) returns (r: multiset<int>)
    ensures r[x] == m[y] && r[y] == m[x]
    ensures forall z :: z != x && z != y ==> r[z] == m[z]
  {
    r := m;
    r := r[x := m[y]];              // ◀ W1
    // ? assert r[x] == m[x];
    r := r[y := m[x]];              // ◀ W1
    // ? r := r[y := r[x]];
  }
}
