/* Guide for M068 (Transpose a graph).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M068_graph_transpose/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M068` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (buckets and edge lists, no
transpose).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences,
slices, `x in s`, and `multiset(s)`).
*/
module M068Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A list of lists `seq<seq<nat>>`: row k is the list b[k]. AllBelow(a, n) says every entry of
  // the list a is < n, so it can be used as a row number of a table with n rows.
  // multiset(s)[x] is the number of times x occurs in the list s (a nat, 0 when x is absent).
  ghost predicate AllBelow(a: seq<nat>, n: nat) {
    forall j :: 0 <= j < |a| ==> a[j] < n
  }

  // ==== Part R ===============================================================================

  // R1 · `b := seq(n, _ => [])` changes the CONTEXT: afterwards the verifier knows |b| == n and
  // b[k] == [] for every k < n, so every value occurs 0 times in every row. `_` names an index
  // the body ignores; the type of `[]` comes from b's declared type.
  method R1_seq(n: nat) returns (b: seq<seq<nat>>)
    ensures |b| == n
  {
    b := seq(n, _ => []);
    // ? assert forall k :: 0 <= k < n ==> b[k] == [];
    // ? assert forall k, x :: 0 <= k < n ==> multiset(b[k])[x] == 0;
  }

  // R2 · `b := a[k := a[k] + [x]];` (append x to row k) adds the GOAL 0 <= k < |a| (both a[k]
  // and the update index a), and changes the CONTEXT: b has a's length, row k is a[k] with x at
  // its end, and every other row is unchanged. The count of x in row k goes up by one, every
  // other count stays. A sequence is a value, so `a[k] := …` is not allowed: the whole sequence
  // is rebuilt with one row replaced.
  method R2_update(a: seq<seq<nat>>, k: nat, x: nat) returns (b: seq<seq<nat>>)
    requires k < |a|                                         // ◀ R2
    ensures |b| == |a|
  {
    b := a[k := a[k] + [x]];
    // ? assert multiset(b[k]) == multiset(a[k]) + multiset{x};
    // ? assert forall y :: y != x ==> multiset(b[k])[y] == multiset(a[k])[y];
    // ? assert forall j :: 0 <= j < |a| && j != k ==> b[j] == a[j];
    // ? assert |b[k]| == 1;
  }

  // R3 · a count over a prefix, `c == multiset(s[..i])[x]`, changes the GOAL LIST like any
  // invariant (R2 of M020): true at i = 0, kept by one pass, used at i = |s|. Unlike `x in`,
  // a multiset of a slice does not move by itself: multiset(u + v) splits only on a written
  // `u + v`, so the pass needs `s[..i + 1] == s[..i] + [s[i]]`, and the end needs
  // `s[..|s|] == s`. Both are extensionality asserts.
  method R3_count(s: seq<nat>, x: nat) returns (c: nat)
    ensures c == multiset(s)[x]
  {
    c := 0;
    for i := 0 to |s|
      invariant c == multiset(s[..i])[x]                     // ◀ R3
    {
      // ? assert multiset(s[..i + 1])[x] == multiset(s[..i])[x] + (if s[i] == x then 1 else 0);
      assert s[..i + 1] == s[..i] + [s[i]];                  // ◀ R3
      if s[i] == x { c := c + 1; }
    }
    // ? assert multiset(s[..|s|]) == multiset(s);
    assert s[..|s|] == s;                                    // ◀ R3
  }

  // R4 · a nested loop changes the CONTEXT of the inner loop: at its head the verifier forgets
  // every fact about a variable the inner loop assigns, including facts the outer invariants
  // gave. So the inner loop restates what it needs (here |b| == n), even though the outer loop
  // already has it.
  method R4_nested(m: nat, n: nat) returns (b: seq<nat>)
    ensures |b| == n
  {
    b := seq(n, _ => 0);
    for r := 0 to m
      invariant |b| == n
    {
      for c := 0 to n
        invariant |b| == n                                   // ◀ R4
      {
        b := b[c := b[c] + 1];
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: buckets. Row k of b lists the positions j with a[j] == k, each once. Start
  // with n empty rows (R1), append position i to row a[i] (R2).
  //   invariants: the length (R2 needs a[i] < |b|); a bound, "every position filed so far is
  //   < i", which says i occurs nowhere yet, so its count becomes exactly 1; and "positions
  //   0..i-1 are filed": the postcondition restricted to j < i.
  method W1_buckets(a: seq<nat>, n: nat) returns (b: seq<seq<nat>>)
    requires AllBelow(a, n)
    ensures |b| == n
    ensures forall j, k :: 0 <= j < |a| && 0 <= k < n ==> multiset(b[k])[j] == if a[j] == k then 1 else 0
  {
    b := seq(n, _ => []);
    for i := 0 to |a|
      invariant |b| == n                                     // ◀ W1
      invariant forall k, m :: 0 <= k < n && 0 <= m < |b[k]| ==> b[k][m] < i      // ◀ W1
      invariant forall j, k :: 0 <= j < i && 0 <= k < n ==> multiset(b[k])[j] == if a[j] == k then 1 else 0   // ◀ W1
    {
      // ? assert a[i] < |b|;
      b := b[a[i] := b[a[i]] + [i]];
    }
  }

  // W2 · R3 + R4: the edge list of a list of lists, as pairs (row, entry), each pair as often as
  // the entry occurs in the row. Two loops. The outer invariants: a bound (every pair listed so
  // far has its row below u) and "rows 0..u-1 are listed". The inner loop assigns e, so it
  // restates them (R4, the bound now <= u) and adds "row u is listed up to i", a count over the
  // prefix L[u][..i] (R3, with R3's two asserts).
  method W2_edges(L: seq<seq<nat>>) returns (e: seq<(nat, nat)>)
    ensures forall x, y :: 0 <= x < |L| ==> multiset(e)[(x, y)] == multiset(L[x])[y]
  {
    e := [];
    for u := 0 to |L|
      invariant forall m :: 0 <= m < |e| ==> e[m].0 < u                                   // ◀ W2
      invariant forall x, y :: 0 <= x < u ==> multiset(e)[(x, y)] == multiset(L[x])[y]   // ◀ W2
    {
      for i := 0 to |L[u]|
        invariant forall m :: 0 <= m < |e| ==> e[m].0 <= u                                // ◀ W2
        invariant forall x, y :: 0 <= x < u ==> multiset(e)[(x, y)] == multiset(L[x])[y]
        invariant forall y :: multiset(e)[(u, y)] == multiset(L[u][..i])[y]               // ◀ W2
      {
        assert L[u][..i + 1] == L[u][..i] + [L[u][i]];
        e := e + [(u, L[u][i])];
      }
      assert L[u][..|L[u]|] == L[u];
    }
  }
}
