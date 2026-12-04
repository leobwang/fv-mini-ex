/* Guide for E092 (Adjacency matrix from an edge set).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E092_adjacency_matrix_from_edges/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E092` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graphs, no adjacency lists).
Assumed: functions with `ensures` (a body that is one expression); `seq(n, i => e)` and a lambda
with a precondition `i requires P => e` (E035); sequences of sequences `seq<seq<int>>`, indexed
`T[i][j]`.
*/
module E092Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the tables each entry builds. A table is a sequence of rows: T[i] is row i and
  // T[i][j] the entry in row i, column j.

  // ==== Part R ===============================================================================

  // R1 · `T := seq(r, i => seq(c, j => e))` changes the CONTEXT. It is a seq comprehension whose
  // element is another seq comprehension: r rows of c entries each. Afterwards the verifier knows
  // |T| == r, |T[i]| == c for every row 0 <= i < r, and T[i][j] == e for every 0 <= j < c. The
  // inner lambda may use the outer one's parameter i: row i is built knowing which row it is.
  method R1_rows(r: nat, c: nat) returns (T: seq<seq<int>>)
    ensures |T| == r && forall i :: 0 <= i < r ==> |T[i]| == c
    ensures forall i, j :: 0 <= i < r && 0 <= j < c ==> T[i][j] == 10 * i + j
  {
    T := [];
    T := seq(r, i => seq(c, j => 10 * i + j));   // ◀ R1
    // ? assert |T| == r;
    // ? assert r > 0 ==> |T[0]| == c;
    // ? assert r > 1 && c > 2 ==> T[1][2] == 12;
    // ? T := seq(r, i => seq(r, j => 10 * i + j));
  }

  // R2 · a `requires` on the OUTER lambda changes the CONTEXT of the inner one too. The inner
  // lambda is checked inside the outer one's body, where the outer `requires` is known, so L[i]
  // is in range in the inner lambda once the outer lambda bounds i. An inner lambda that indexes
  // nothing with its own parameter j needs no `requires` of its own.
  function R2_shifted(L: seq<int>, c: nat): (T: seq<seq<int>>)
    ensures |T| == |L| && forall i :: 0 <= i < |L| ==> |T[i]| == c
    ensures forall i, j :: 0 <= i < |L| && 0 <= j < c ==> T[i][j] == L[i] + j
  {
    seq(|L|, i
      requires 0 <= i < |L|                     // ◀ R2
      => seq(c, j => L[i] + j))
  }

  // R3 · `x in s` on a SEQUENCE is a bool: true when x is one of the elements of s. Code may
  // compute it (it scans s). It changes the CONTEXT both ways: from s[k] == x the verifier knows
  // x in s, and from x in s it knows that some index k has s[k] == x. On a literal sequence it
  // decides membership element by element.
  method R3_member(s: seq<nat>, k: nat, x: nat)
    requires 0 <= k < |s| && s[k] == x
  {
    // ? assert x in s;
    // ? assert 7 in [3, 7, 9] && 8 !in [3, 7, 9];
    // ? assert x in s[k..];
    // ? assert x in s[..k];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a membership table. Row i is about the list L[i], column j about the
  // value xs[j], and T[i][j] says whether xs[j] occurs in L[i]. Here BOTH lambdas index a
  // sequence with their own parameter (L[i], xs[j]), so both need a `requires`.
  function W1_table(L: seq<seq<int>>, xs: seq<int>): (T: seq<seq<bool>>)
    ensures |T| == |L| && forall i :: 0 <= i < |L| ==> |T[i]| == |xs|
    ensures forall i, j :: 0 <= i < |L| && 0 <= j < |xs| ==> (T[i][j] <==> xs[j] in L[i])
  {
    seq(|L|, i
      requires 0 <= i < |L|                     // ◀ W1
      => seq(|xs|, j
           requires 0 <= j < |xs|               // ◀ W1
           => xs[j] in L[i]))
  }
}
