/* Guide for M219 (All-to-all by pairwise exchange).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M219_all_to_all_pairwise_exchange/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M219` runs every experiment and prints what it says.
  To try a step on the exercise itself, work on a copy and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a dial and a table, not nodes
and blocks).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants, arrays,
`forall` and `exists`).
*/
module M219Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A dial with hours 0 .. n - 1. Ahead(h, k, n) is k hours forward from h, Behind(h, k, n) k hours
  // back, each wrapped round by one `if` instead of `%`. Behind(p, h, n) is how far p is ahead of h.
  function Ahead(h: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= k < n
  {
    if h + k >= n then h + k - n else h + k
  }

  function Behind(h: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= k < n
  {
    if h < k then h + n - k else h - k
  }

  // Hour h is reached when every hand on the dial moves k hours forward: some hour g lands on it.
  // A ghost predicate, so that a `forall h` over Reached(h, k, n) has a trigger (an `exists`
  // written inline under the `forall` would leave the `forall` without one).
  ghost predicate Reached(h: int, k: int, n: int)
    requires 0 <= k < n
  {
    exists g :: 0 <= g < n && Ahead(g, k, n) == h
  }

  // A lamp sweep starting at hour h: pass t lights the hour t hours ahead of h. Lit(h, p, k, n) is
  // hour p after passes 0 .. k - 1: 1 once it has been lit, 0 before.
  ghost function Lit(h: int, p: int, k: int, n: int): int
    requires 0 <= h < n && 0 <= p < n && 0 <= k <= n
  {
    if k == 0 then 0 else if Ahead(h, k - 1, n) == p then 1 else Lit(h, p, k - 1, n)
  }

  // A table painted pass by pass: pass t paints, in every row r, the cell t hours ahead of r with
  // the value t + 1. Painted(r, c, k, n) is cell (r, c) after passes 0 .. k - 1 (0: not painted).
  ghost function Painted(r: int, c: int, k: int, n: int): int
    requires 0 <= r < n && 0 <= c < n && 0 <= k <= n
  {
    if k == 0 then 0 else if Ahead(r, k - 1, n) == c then k else Painted(r, c, k - 1, n)
  }

  // ==== Part R ===============================================================================

  // R1 · a witness `assert P(t);` for an `exists` goal changes the CONTEXT. The verifier never
  // invents the value of an `exists`: it tries only terms already in the proof. Asserting the
  // body at a concrete term (here the hour Behind(h, k, n), which lands on h) puts that term in,
  // and the `exists` follows. Inside `forall h | R(h) ensures Q(h) { … }` this is done for an
  // arbitrary h, and afterwards `forall h :: R(h) ==> Q(h)` is known. One-to-one is the easy
  // direction: Ahead is linear, so the verifier proves it with no help (first probe).
  lemma R1_witness(n: int, k: int)
    requires 1 <= n && 0 <= k < n
    ensures forall h :: 0 <= h < n ==> Reached(h, k, n)
  {
    // ? assert forall g1, g2 :: 0 <= g1 < n && 0 <= g2 < n && Ahead(g1, k, n) == Ahead(g2, k, n) ==> g1 == g2;
    forall h | 0 <= h < n
      ensures Reached(h, k, n)
    {
      // ? assert Reached(h, k, n);
      assert Ahead(Behind(h, k, n), k, n) == h;   // ◀ R1
    }
  }

  // R2 · a helper lemma about every pass count k, indexed by a distance, changes the GOAL. A
  // statement about the last pass n only is not provable: the verifier unfolds Lit one pass at a
  // time, and from Lit(h, p, n, n) it gets Lit(h, p, n - 1, n), about which it knows nothing
  // (first probe). The helper says what holds after k passes for every k: the hours lit are not
  // a prefix 0 .. k - 1 but the hours whose distance from h is below k, Behind(p, h, n) < k.
  // Dafny proves the helper by induction on k by itself (automatic induction), so its body is
  // empty; the last pass is the helper at k = n, where every distance is below n (second probe).
  lemma R2_litAfter(n: int, h: int, p: int, k: int)
    requires 1 <= n && 0 <= h < n && 0 <= p < n && 0 <= k <= n
    ensures Lit(h, p, k, n) == if Behind(p, h, n) < k then 1 else 0
  {
  }

  lemma R2_allLit(n: int, h: int, p: int)
    requires 1 <= n && 0 <= h < n && 0 <= p < n
    ensures Lit(h, p, n, n) == 1
  {
    // ? assert Lit(h, p, n - 1, n) == 1 || Ahead(h, n - 1, n) == p;
    // ? assert Behind(p, h, n) < n;
    R2_litAfter(n, h, p, n);   // ◀ R2
  }

  // R3 · `b := new int[m, n]((r, c) => e)` (a 2-D array, type array2<int>, with an initializer)
  // changes the CONTEXT: afterwards the verifier knows b.Length0 == m (rows), b.Length1 == n
  // (columns), fresh(b), so b != every array the method was given, and b[r, c] == e for every
  // cell. A plain `new int[m, n]` gives the lengths and freshness but cells it knows nothing
  // about (third probe).
  method R3_new(a: array2<int>, m: nat, n: nat) returns (b: array2<int>)
    ensures fresh(b) && b.Length0 == m && b.Length1 == n
    ensures forall r, c :: 0 <= r < m && 0 <= c < n ==> b[r, c] == 7
  {
    b := new int[m, n]((r, c) => 7);
    // ? assert b.Length0 == m && b.Length1 == n;
    // ? assert b != a;
    // ? b := new int[m, n];
  }

  // R4 · nested `for` loops that write an array change the GOAL LIST of the inner loop. At the head
  // of the inner loop every cell of b is forgotten (the inner loop writes b), so what the outer
  // invariant says about the finished rows must be restated as an inner invariant; a second inner
  // invariant says which cells of the current row are done. Each of the three lines is needed.
  method R4_nested(m: nat, n: nat) returns (b: array2<int>)
    ensures b.Length0 == m && b.Length1 == n
    ensures forall r, c :: 0 <= r < m && 0 <= c < n ==> b[r, c] == r - c
  {
    b := new int[m, n];
    for r := 0 to m
      invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == r' - c   // ◀ R4
    {
      for c := 0 to n
        invariant forall r', c' :: 0 <= r' < r && 0 <= c' < n ==> b[r', c'] == r' - c'   // ◀ R4
        invariant forall c' :: 0 <= c' < c ==> b[r, c'] == r - c'   // ◀ R4
      {
        b[r, c] := r - c;
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: fill the table of Painted pass by pass, pass loop outside, row loop inside. The
  // table starts at 0, which is Painted after 0 passes (R3). The outer invariant: the table is
  // Painted after k passes. The row loop writes b, so it restates that (R4), split by row: the
  // rows r' < r have had pass k (Painted after k + 1 passes), the rows r' >= r not yet (after k).
  // For the write the verifier unfolds Painted(…, k + 1, n) one pass by itself.
  method W1_paint(n: int) returns (b: array2<int>)
    requires 1 <= n
    ensures fresh(b) && b.Length0 == n && b.Length1 == n
    ensures forall r, c :: 0 <= r < n && 0 <= c < n ==> b[r, c] == Painted(r, c, n, n)
  {
    b := new int[n, n]((r, c) => 0);
    for k := 0 to n
      invariant forall r, c :: 0 <= r < n && 0 <= c < n ==> b[r, c] == Painted(r, c, k, n)   // ◀ W1
    {
      for r := 0 to n
        invariant forall r', c :: 0 <= r' < r && 0 <= c < n ==> b[r', c] == Painted(r', c, k + 1, n)   // ◀ W1
        invariant forall r', c :: r <= r' < n && 0 <= c < n ==> b[r', c] == Painted(r', c, k, n)   // ◀ W1
      {
        b[r, Ahead(r, k, n)] := k + 1;
      }
    }
  }
}
