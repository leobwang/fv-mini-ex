/* Guide for H042 (Longest common subsequence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H042_lcs/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no LCS, no Max).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences), and the 1-D "every entry written so far is right" invariant (M020).
*/
module H042Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  function Mn(x: nat, y: nat): nat { if x <= y then x else y }

  // Scs(s, t, i, j) = the length of a shortest sequence that contains both s[..i] and t[..j] as
  // subsequences (a shortest common supersequence). Like most 2-D recurrences on prefixes, the
  // value at (i, j) is defined from (i - 1, j - 1), (i - 1, j) and (i, j - 1).
  function Scs(s: seq<int>, t: seq<int>, i: nat, j: nat): nat
    requires i <= |s| && j <= |t|
  {
    if i == 0 then j else if j == 0 then i
    else if s[i - 1] == t[j - 1] then Scs(s, t, i - 1, j - 1) + 1
    else Mn(Scs(s, t, i - 1, j), Scs(s, t, i, j - 1)) + 1
  }

  // Binom(i, q) = the binomial coefficient "i choose q": row i of Pascal's triangle is computed
  // from row i - 1 alone.
  function Binom(i: nat, q: nat): nat {
    if q == 0 then 1 else if i == 0 then 0 else Binom(i - 1, q - 1) + Binom(i - 1, q)
  }

  // ==== Part R ===============================================================================

  // R1 · `T := new nat[r, c]` changes the CONTEXT: T is a fresh array2 with T.Length0 == r rows
  // and T.Length1 == c columns, indexed T[i, j] with 0 <= i < r and 0 <= j < c. Its cells hold
  // arbitrary values of the element type (any nat), not 0. Writing `T[i, j] := v` makes T[i, j] == v
  // and leaves every other cell unchanged.
  method R1_array2(r: nat, c: nat) returns (T: array2<nat>)
    requires r > 0 && c > 0
    ensures T.Length0 == r && T.Length1 == c
    ensures T[r - 1, c - 1] == 5
  {
    T := new nat[r, c];
    // ? assert T.Length0 == r && T.Length1 == c;
    // ? assert fresh(T);
    // ? assert T[0, 0] == 0;
    T[r - 1, c - 1] := 5;     // ◀ R1
  }

  // R2 · filling one row k of a table changes the GOAL LIST like any 1-D fill: the invariant
  // "every cell written so far in row k is right", `forall q :: 0 <= q < j ==> T[k, q] == F(k, q)`,
  // holds at j = 0 and is kept by writing T[k, j]. At j = T.Length1 it is the whole row.
  method R2_row(T: array2<nat>, k: nat)
    requires k < T.Length0
    modifies T
    ensures forall q :: 0 <= q < T.Length1 ==> T[k, q] == k + q
  {
    for j := 0 to T.Length1
      invariant forall q :: 0 <= q < j ==> T[k, q] == k + q   // ◀ R2
    {
      T[k, j] := k + j;
    }
  }

  // R3 · a loop inside a loop changes the GOAL LIST of the inner loop. The inner loop writes T, so
  // at its start the verifier forgets every fact about T's cells, including the outer invariant
  // "rows 0 .. i - 1 are filled". The inner loop must repeat it as its own invariant, next to the
  // R2 invariant for row i. When the inner loop ends (j = c), the two together give the outer
  // invariant at i + 1.
  method R3_nested(r: nat, c: nat) returns (T: array2<nat>)
    ensures T.Length0 == r && T.Length1 == c
    ensures forall p, q :: 0 <= p < r && 0 <= q < c ==> T[p, q] == p * q
  {
    T := new nat[r, c];
    for i := 0 to r
      invariant forall p, q :: 0 <= p < i && 0 <= q < c ==> T[p, q] == p * q
    {
      for j := 0 to c
        invariant forall p, q :: 0 <= p < i && 0 <= q < c ==> T[p, q] == p * q   // ◀ R3
        invariant forall q :: 0 <= q < j ==> T[i, q] == i * q
      {
        // ? assert i > 0 ==> T[i - 1, j] == (i - 1) * j;
        T[i, j] := i * j;
      }
    }
  }

  // R4 · `{:trigger T[p, q]}` on a quantifier changes the CONTEXT: the verifier uses the fact
  // `forall p, q :: … ==> T[p, q] == F(p, q)` only for the cells T[p, q] that occur in the proof,
  // and no longer for every F(…) term. Without it, the terms F(p, q) are triggers too: each
  // unfolding of the recursive F creates new F terms, each new term creates a new instance of the
  // fact, and the proof runs "out of resource". Here the table is filled column by column; the
  // step is the trigger on its own line.
  method R4_trigger(s: seq<int>, t: seq<int>) returns (T: array2<nat>)
    ensures T.Length0 == |s| + 1 && T.Length1 == |t| + 1
    ensures forall p, q :: 0 <= p <= |s| && 0 <= q <= |t| ==> T[p, q] == Scs(s, t, p, q)
  {
    T := new nat[|s| + 1, |t| + 1];
    for j := 0 to |t| + 1
      invariant forall p, q
        {:trigger T[p, q]}          // ◀ R4
        :: 0 <= p <= |s| && 0 <= q < j ==> T[p, q] == Scs(s, t, p, q)
    {
      for i := 0 to |s| + 1
        invariant forall p, q {:trigger T[p, q]} :: 0 <= p <= |s| && 0 <= q < j ==> T[p, q] == Scs(s, t, p, q)
        invariant forall p {:trigger T[p, j]} :: 0 <= p < i ==> T[p, j] == Scs(s, t, p, j)
      {
        var v: nat;
        if i == 0 { v := j; } else if j == 0 { v := i; }
        else if s[i - 1] == t[j - 1] { v := T[i - 1, j - 1] + 1; }
        else { v := Mn(T[i - 1, j], T[i, j - 1]) + 1; }
        T[i, j] := v;
      }
    }
  }

  // R5 · `modifies cur` on a loop changes the GOAL LIST: the loop may write only cur, so every
  // other object keeps its contents across the loop. Without it, a loop in a method may write any
  // array the method allocated (here prev), so facts about prev are forgotten after the loop.
  // `new nat[n](f)` fills the new array with a[k] == f(k).
  method R5_frame(n: nat) returns (prev: array<nat>, cur: array<nat>)
    ensures prev.Length == n && cur.Length == n
    ensures forall q :: 0 <= q < n ==> prev[q] == 2 * q
    ensures forall q :: 0 <= q < n ==> cur[q] == prev[q] + 1
  {
    prev := new nat[n](q => 2 * q);
    // ? assert forall q :: 0 <= q < n ==> prev[q] == 2 * q;
    cur := new nat[n];
    for j := 0 to n
      modifies cur                  // ◀ R5
      invariant forall q :: 0 <= q < j ==> cur[q] == prev[q] + 1
    {
      cur[j] := prev[j] + 1;
    }
  }

  // R6 · a recursive lemma call under `{:induction false}` changes the CONTEXT: the lemma's
  // `ensures` at the smaller arguments becomes known (an induction hypothesis). For a function of
  // two arguments that unfolds to SEVERAL smaller pairs, the proof needs one call per pair the
  // unfolding mentions. Binom(i, q) unfolds to Binom(i - 1, q - 1) and Binom(i - 1, q): two calls.
  // Without `{:induction false}` Dafny would try the induction by itself.
  lemma {:induction false} R6_binom_zero(i: nat, q: nat)
    requires q > i
    ensures Binom(i, q) == 0
  {
    if i > 0 {
      // ? assert Binom(i - 1, q) == 0;
      R6_binom_zero(i - 1, q - 1);  // ◀ R6
      R6_binom_zero(i - 1, q);      // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R2: row r of Pascal's triangle, keeping only the previous row.
  //   outer loop: row holds Pascal row i - 1;
  //   inner loop over a new array cur: `modifies cur` (R5) keeps row's contents, and the R2
  //   invariant says cur is right left of j (cur[0] is written before the loop);
  //   then row := cur moves one row down.
  method W1_pascal_row(r: nat, n: nat) returns (row: array<nat>)
    ensures row.Length == n + 1
    ensures forall q :: 0 <= q <= n ==> row[q] == Binom(r, q)
  {
    row := new nat[n + 1](q => if q == 0 then 1 else 0);
    for i := 1 to r + 1
      invariant row.Length == n + 1
      invariant forall q :: 0 <= q <= n ==> row[q] == Binom(i - 1, q)        // ◀ W1
    {
      var cur := new nat[n + 1];
      cur[0] := 1;
      for j := 1 to n + 1
        modifies cur                                                         // ◀ W1
        invariant forall q :: 0 <= q < j ==> cur[q] == Binom(i, q)           // ◀ W1
      {
        cur[j] := row[j - 1] + row[j];
      }
      row := cur;
    }
  }
}
