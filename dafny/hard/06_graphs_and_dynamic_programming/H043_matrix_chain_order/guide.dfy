/* Guide for H043 (Matrix-chain order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H043_matrix_chain_order/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H043` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no matrix shapes, no Cost or
Best, no minimum).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences),
2-D arrays `array2` and nested table loops (E095, H042), ghost predicates that `reads` an array,
a `forall` statement whose body is one lemma call (E024).
*/
module H043Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // x is a list of positions on a number line. M is a 2-D table: M[r, c] is the cell in row r,
  // column c. Like the exercise, the guide's tables describe PIECES (r, c) with r < c: the
  // positions x[r], ..., x[c - 1], of length c - r.
  function Mn(a: int, b: int): int { if a <= b then a else b }
  function Mx(a: int, b: int): int { if a >= b then a else b }

  // ==== Part R ===============================================================================

  // R1 · a mutually recursive pair with `decreases e1, e2` changes the GOAL LIST: every call
  // inside the pair, in either direction, must lower the tuple (e1, e2) lexicographically.
  // Br(r, c) = the number of ways to bracket a product of the c - r factors r, ..., c - 1:
  // 1 for one factor, else BrFrom(r, c, r + 1), the sum over the last split k from k0 on of
  // Br(r, k) * Br(k, c). Br -> BrFrom keeps the length c - r and lowers the second component
  // (c - r to c - r - 1); BrFrom -> Br shortens the piece; BrFrom -> BrFrom moves k0 up.
  // Each function unfolds the other one level by itself, so the probes below need no step.
  ghost function Br(r: nat, c: nat): nat
    requires r < c
    decreases c - r, c - r
  {
    if c == r + 1 then 1 else BrFrom(r, c, r + 1)
  }

  ghost function BrFrom(r: nat, c: nat, k0: nat): nat
    requires r < k0 < c
    decreases c - r, c - k0          // ◀ R1
  {
    Br(r, k0) * Br(k0, c) + (if k0 == c - 1 then 0 else BrFrom(r, c, k0 + 1))
  }

  lemma R1_unfold(r: nat, c: nat)
    requires r + 1 < c
  {
    // ? assert Br(r, c) == BrFrom(r, c, r + 1);
    // ? assert BrFrom(r, c, c - 1) == Br(r, c - 1);
    // ? assert Br(r, r + 3) == 2;
  }

  // R2 · filling a table by LENGTH changes the GOAL LIST of the two loops. Hi(x, r, c) = the
  // highest position in the piece (r, c); it reads the pieces (r + 1, c) and (r, c - 1), one
  // of them in a LOWER row, so row-by-row from the top never has it ready. Both are shorter, so
  // an outer loop over the length and an inner loop over the start r fill every cell after the
  // cells it reads. The inner loop needs the invariant "the pieces of length len that start
  // before r are done". Its second end is bound as q with q == p + len: a quantifier that
  // indexes M[p, p + len] gets no trigger (a warning, which the checker rejects).
  ghost function Hi(x: seq<int>, r: nat, c: nat): int
    requires r < c <= |x|
    decreases c - r
  {
    if c == r + 1 then x[r] else Mx(Hi(x, r + 1, c), Hi(x, r, c - 1))
  }

  method R2_by_length(x: seq<int>) returns (M: array2<int>)
    ensures M.Length0 == |x| + 1 && M.Length1 == |x| + 1
    ensures forall p, q :: 0 <= p < q <= |x| ==> M[p, q] == Hi(x, p, q)
  {
    var n := |x| + 1;
    M := new int[n, n];
    for len := 1 to n
      invariant forall p, q :: 0 <= p < q < n && q - p < len ==> M[p, q] == Hi(x, p, q)
    {
      for r := 0 to n - len
        invariant forall p, q :: 0 <= p < q < n && q - p < len ==> M[p, q] == Hi(x, p, q)
        invariant forall p, q :: 0 <= p < r && q == p + len ==> M[p, q] == Hi(x, p, q)   // ◀ R2
      {
        var c := r + len;
        // ? assert len >= 2 ==> M[r + 1, c] == Hi(x, r + 1, c) && M[r, c - 1] == Hi(x, r, c - 1);
        if len == 1 { M[r, c] := x[r]; } else { M[r, c] := Mx(M[r + 1, c], M[r, c - 1]); }
      }
      // ? assert forall p, q :: 0 <= p < q < n && q - p < len + 1 ==> M[p, q] == Hi(x, p, q);
    }
  }

  // R3 · `for k := hi downto lo` with `invariant v == F(k)` changes the GOAL LIST: the invariant
  // is proved at k = hi on entry and holds at k = lo after the loop. In the body k has ALREADY
  // been decreased (lo <= k < hi), so the invariant from the loop head speaks of k + 1. This
  // matches a recursion that counts k UP toward the end: Low(x, k) = the lowest position in
  // x[k..] is defined from Low(x, k + 1). Start v at the recursion's last case, and each pass
  // adds the term at k in front.
  ghost function Low(x: seq<int>, k: nat): int
    requires k < |x|
    decreases |x| - k
  {
    if k == |x| - 1 then x[k] else Mn(x[k], Low(x, k + 1))
  }

  method R3_downto(x: seq<int>) returns (v: int)
    requires |x| >= 1
    ensures v == Low(x, 0)
  {
    v := x[|x| - 1];
    for k := |x| - 1 downto 0
      invariant v == Low(x, k)          // ◀ R3
    {
      // ? assert v == Low(x, k + 1);
      // ? assert 0 <= k < |x| - 1;
      v := Mn(x[k], v);
    }
  }

  // R4 · a recursive lemma call that moves k0 UP, under `{:induction false}`, changes the
  // CONTEXT: the lemma's ensures at k0 + 1 becomes known (an induction hypothesis). The default
  // measure (the parameters in order) does not go down when k0 goes up, so the lemma needs its
  // own `decreases k - k0`. Without `{:induction false}` Dafny would find this induction by
  // itself, and the call would not be needed.
  lemma {:induction false} R4_low_le(x: seq<int>, k0: nat, k: nat)
    requires k0 <= k < |x|
    ensures Low(x, k0) <= x[k]
    decreases k - k0                    // ◀ R4
  {
    if k0 < k {
      R4_low_le(x, k0 + 1, k);          // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: one cell of the bracketings table. Every shorter piece inside (r, c) is
  // already in M (the requires); the loop runs the split k DOWN, as R3, so that v follows
  // BrFrom's recursion on k0 (R1). After the loop BrFrom from r + 1 is Br(r, c) by itself.
  method W1_split_sum(M: array2<int>, r: nat, c: nat) returns (v: int)
    requires r + 1 < c < M.Length0 && c < M.Length1
    requires forall k :: r < k < c ==> M[r, k] == Br(r, k) && M[k, c] == Br(k, c)
    ensures v == Br(r, c)
  {
    v := M[r, c - 1] * M[c - 1, c];
    for k := c - 1 downto r + 1
      invariant v == BrFrom(r, c, k)    // ◀ W1
    {
      v := M[r, k] * M[k, c] + v;
    }
    // ? assert v == BrFrom(r, c, r + 1);
  }
}
