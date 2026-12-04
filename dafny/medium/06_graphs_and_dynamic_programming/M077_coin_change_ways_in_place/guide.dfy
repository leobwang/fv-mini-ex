/* Guide for M077 (Coin change ways, in place).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M077_coin_change_ways_in_place/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M077` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Pascal's triangle, no coins,
no amounts).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays, `old`,
ghost functions).
*/
module M077Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Binom(n, k) is the entry k of row n of Pascal's triangle (n choose k): 1 at k = 0, 0 when
  // k > n, and otherwise Pascal's rule, the two entries above it: Binom(n - 1, k - 1) +
  // Binom(n - 1, k). Row n is one "generation"; the next row is computed from it.
  ghost function Binom(n: nat, k: nat): nat {
    if k == 0 then 1 else if n == 0 then 0 else Binom(n - 1, k - 1) + Binom(n - 1, k)
  }

  // Hops(d, x) is how many hops of length d fit into x (x / d, rounded down), defined by
  // recursion: one hop, then the rest of the distance, x - d.
  ghost function Hops(d: nat, x: nat): nat
    requires d > 0                                                     // ◀ R2
    decreases x
  {
    if x < d then 0 else 1 + Hops(d, x - d)
  }

  // ==== Part R ===============================================================================

  // R1 · `forall k | 0 <= k < a.Length { a[k] := e; }` (aggregate assignment) changes the
  // CONTEXT: every cell in the range gets its value at once, and the verifier knows
  // a[k] == e for every k in the range afterwards. No loop and no invariant. A `for` loop
  // writing the same values knows nothing afterwards unless it has an invariant (the probe).
  method R1_fill(a: array<nat>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * k
  {
    forall k | 0 <= k < a.Length { a[k] := 2 * k; }                    // ◀ R1
    // ? assert a.Length > 3 ==> a[3] == 6;
    // ? for k := 0 to a.Length { a[k] := 2 * k; }
  }

  // R2 · a `requires` on a recursive function changes the GOAL LIST twice. In the function, it
  // is what makes the recursive call smaller: x - d < x needs d > 0 (step on Hops above). At
  // every use Hops(d, t), in code, specs or invariants, it becomes a goal: d > 0 must be known
  // there (step below). Here the lemma's own requires d >= 1 supplies it. One level of the recursion
  // unfolds by itself, even at symbolic d and x.
  lemma R2_call(d: nat, x: nat)
    requires d >= 1                                                    // ◀ R2
    ensures Hops(d, x + d) == Hops(d, x) + 1
  {
  }

  // R3 · rewriting an array in place, front to back, changes the CONTEXT inside the loop: the
  // array holds two generations at once. Cells below k are already rewritten, cells from k on
  // are not yet. The loop writes a, so it forgets every cell no invariant mentions: both halves
  // need an invariant. The probes ask which generation a cell holds at the start of the body.
  method R3_in_place(a: array<nat>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + 1
  {
    for k := 0 to a.Length
      invariant forall j :: 0 <= j < k ==> a[j] == old(a[j]) + 1             // ◀ R3
      invariant forall j :: k <= j < a.Length ==> a[j] == old(a[j])          // ◀ R3
    {
      // ? assert a[k] == old(a[k]);
      // ? assert k > 0 ==> a[k - 1] == old(a[k - 1]) + 1;
      // ? assert k > 0 ==> a[k - 1] == old(a[k - 1]);
      a[k] := a[k] + 1;
    }
  }

  // R4 · a nested loop that rewrites the array once per outer pass changes the CONTEXT of the
  // inner loop: at its head the verifier forgets every cell, the outer invariant included. The
  // inner invariant for the cells not yet rewritten is the outer invariant again, so it holds on
  // entry. When the inner loop ends, its invariant for the rewritten cells covers the whole
  // array: that is the outer invariant at g + 1, with no step (the probe).
  method R4_nested(a: array<nat>, m: nat)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + m
  {
    for g := 0 to m
      invariant forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + g       // ◀ R4
    {
      for k := 0 to a.Length
        invariant forall j :: 0 <= j < k ==> a[j] == old(a[j]) + g + 1
        invariant forall j :: k <= j < a.Length ==> a[j] == old(a[j]) + g    // ◀ R4
      {
        a[k] := a[k] + 1;
      }
      // ? assert forall j :: 0 <= j < a.Length ==> a[j] == old(a[j]) + g + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 with a recursive generation: turn row n of Pascal's triangle into row n + 1, in
  // place. Entry k of the new row needs the OLD entries k - 1 and k, so the loop runs from the
  // back: `for k := a.Length downto 1` (k goes a.Length - 1, ..., 1 in the body). The rewritten
  // cells are now the upper part (j >= k), and the old row is the lower part. a[0] stays 1.
  method W1_pascal_row(a: array<nat>, n: nat)
    requires a.Length >= 1
    requires forall k :: 0 <= k < a.Length ==> a[k] == Binom(n, k)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == Binom(n + 1, k)
  {
    for k := a.Length downto 1
      invariant forall j :: k <= j < a.Length ==> a[j] == Binom(n + 1, j)    // ◀ W1
      invariant forall j :: 0 <= j < k ==> a[j] == Binom(n, j)               // ◀ W1
    {
      // ? assert a[k - 1] == Binom(n, k - 1);
      // ? assert a[k - 1] == Binom(n + 1, k - 1);
      a[k] := a[k] + a[k - 1];
    }
  }

  // W2 · R1 + R4 + W1: rows 0, 1, ..., m of Pascal's triangle in one array. Row 0 by one
  // aggregate assignment (R1), then one W1 pass per row, nested (R4). The outer invariant says
  // which row the array holds; the inner invariants are W1's.
  method W2_pascal(a: array<nat>, m: nat)
    requires a.Length >= 1
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == Binom(m, k)
  {
    forall k | 0 <= k < a.Length { a[k] := if k == 0 then 1 else 0; }       // ◀ W2
    for n := 0 to m
      invariant forall k :: 0 <= k < a.Length ==> a[k] == Binom(n, k)       // ◀ W2
    {
      for k := a.Length downto 1
        invariant forall j :: k <= j < a.Length ==> a[j] == Binom(n + 1, j)
        invariant forall j :: 0 <= j < k ==> a[j] == Binom(n, j)             // ◀ W2
      {
        a[k] := a[k] + a[k - 1];
      }
    }
  }
}
