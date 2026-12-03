/* Guide for M017 (All distinct).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M017_all_distinct/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two arrays, not pairs in one).
Assumed: Dafny basics (methods, `requires`/`ensures`, loops with invariants, arrays, quantifiers).
*/
module M017Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two arrays a and b, and the relation "every element of a is below every element of b":
  // a[p] < b[q] for every index p of a and every index q of b. The pairs (p, q) form a grid with
  // one ROW per index p of a. A nested loop checks the grid row by row.

  // ==== Part R ===============================================================================

  // R1 · `return` inside a loop changes the GOAL LIST and the CONTEXT. At the `return`, the
  // postcondition must hold with what is known there (the invariants, the loop bound, the `if`
  // condition); the code after the loop is not run on that path. On the path that does not
  // return, the rest of the body knows the `if` condition is false. A `return` exits every
  // enclosing loop at once.
  method R1_search(a: array<int>, x: int) returns (found: bool)
    ensures found <==> exists k :: 0 <= k < a.Length && a[k] == x
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] != x
    {
      if a[i] == x {
        // ? assert exists k :: 0 <= k < a.Length && a[k] == x;
        return true;                          // ◀ R1
      }
      // ? assert a[i] != x;
    }
    return false;
  }

  // R2 · an inner loop changes the CONTEXT of the outer body: like every loop, it forgets the
  // facts about the variables IT assigns, unless its own invariants restate them. Facts about
  // everything else (the outer index, the arrays when nothing writes them) survive it unchanged,
  // so the outer invariant need not be repeated when it mentions only those.
  method R2_nested(n: nat, m: nat) returns (c: nat)
    ensures c == n * m
  {
    c := 0;
    for i := 0 to n
      invariant c == i * m
    {
      for j := 0 to m
        invariant c == i * m + j              // ◀ R2
      {
        // ? assert i < n;
        // ? assert c == i * m;
        c := c + 1;
      }
      // ? assert c == i * m + m;
    }
  }

  // R3 · a pair invariant `forall p, q :: 0 <= p < i && … ==> P(p, q)` says "every row p < i
  // is done". It is kept by one pass of the outer loop when that pass finishes row i: the rows
  // before i and row i together are the rows before i + 1. Here the two facts are `requires`, so
  // you can toggle row i and see the step fail.
  lemma R3_next_row(a: array<int>, b: array<int>, i: nat)
    requires i < a.Length
    requires forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q]
    requires forall q :: 0 <= q < b.Length ==> a[i] < b[q]          // ◀ R3
    ensures forall p, q :: 0 <= p < i + 1 && 0 <= q < b.Length ==> a[p] < b[q]
  {
    // ? assert forall p, q :: 0 <= p < a.Length && 0 <= q < b.Length ==> a[p] < b[q];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: decide "every element of a is below every element of b" with two nested
  // loops, row by row.
  //   outer invariant: the rows p < i are done (R3);
  //   inner invariant: the part of row i scanned so far is done (R2: the inner loop's own fact);
  //   in the inner body: return false at the first bad pair (R1).
  // The inner loop assigns only j, so the outer invariant survives it without being repeated.
  method W1_all_below(a: array<int>, b: array<int>) returns (r: bool)
    ensures r <==> forall p, q :: 0 <= p < a.Length && 0 <= q < b.Length ==> a[p] < b[q]
  {
    for i := 0 to a.Length
      invariant forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q]   // ◀ W1
    {
      for j := 0 to b.Length
        invariant forall q :: 0 <= q < j ==> a[i] < b[q]                        // ◀ W1
      {
        // ? assert forall p, q :: 0 <= p < i && 0 <= q < b.Length ==> a[p] < b[q];
        if a[i] >= b[j] { return false; }                                       // ◀ W1
      }
      // ? assert forall q :: 0 <= q < b.Length ==> a[i] < b[q];
    }
    return true;
  }
}
