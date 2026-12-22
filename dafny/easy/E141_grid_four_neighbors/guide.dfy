/* Guide for E141 (Grid neighbours, 4-connected).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E141_grid_four_neighbors/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E141` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (diagonal moves in a box).
Assumed: Dafny basics (functions, predicates, lemmas, `requires`/`ensures`, datatypes, sets).
*/
module E141Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A point Pt(x, y) of a box with h columns (x in 0 .. h - 1) and w rows (y in 0 .. w - 1).
  // DiagAdj(p, q): q is one diagonal step from p (x and y both change by one), like a bishop
  // that moves a single square.
  datatype Pt = Pt(x: int, y: int)

  predicate InBox(p: Pt, h: nat, w: nat) { 0 <= p.x < h && 0 <= p.y < w }

  predicate DiagAdj(p: Pt, q: Pt)
  {
    (q.x == p.x - 1 || q.x == p.x + 1) && (q.y == p.y - 1 || q.y == p.y + 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `ensures forall y :: y in F(..) <==> P(y)` on a function that returns a set changes the
  // GOAL LIST: the body must make both directions true for every y. `==>`: every member
  // satisfies P (nothing extra). `<==`: every y with P is a member (nothing missing). Callers then
  // know membership from the ensures, and set equality on literals follows member by member.
  // Around(k, n): on a line of cells 0 .. n - 1, the cells next to k.
  function Around(k: int, n: nat): set<int>
    ensures forall j :: j in Around(k, n) <==> 0 <= j < n && (j == k - 1 || j == k + 1)
  {
    (if 0 <= k - 1 < n then {k - 1} else {})
    + (if 0 <= k + 1 < n then {k + 1} else {})   // ◀ R1
  }

  lemma R1_use(n: nat)
    requires n >= 3
  {
    // ? assert 2 in Around(1, n);
    // ? assert Around(0, n) == {1};
    // ? assert 3 in Around(1, n);
    // ? assert |Around(1, n)| == 2;
  }

  // R2 · a set literal of datatype values `{Pt(a, b), Pt(c, d)}` changes the CONTEXT:
  // `q in {Pt(a, b), Pt(c, d)}` is `q == Pt(a, b) || q == Pt(c, d)`, and two Pt values are equal
  // exactly when their fields are equal (every Pt is Pt(q.x, q.y)). So membership is decided
  // field by field, with no step.
  lemma R2_literal(p: Pt, q: Pt)
    requires q.x == p.x + 1 && q.y == p.y - 1    // ◀ R2
    ensures q in {Pt(p.x + 1, p.y + 1), Pt(p.x + 1, p.y - 1)}
  {
    // ? assert q == Pt(q.x, q.y);
    // ? assert Pt(p.x + 1, p.y + 1) != Pt(p.x + 1, p.y - 1);
    // ? assert q == Pt(p.x + 1, p.y + 1);
  }

  // R3 · `set q | q in S && P(q)` (a comprehension over a set of candidates) changes the CONTEXT:
  // q is a member exactly when q is in S and P(q) holds. The first conjunct bounds q by the
  // finite set S, which is what lets Dafny accept the comprehension at all: a range that bounds
  // q only through a predicate (`set q: Pt | InBox(q, h, w)`) is rejected before verification.
  // Forward(p, h, w): the points one step right of or above p that lie in the box.
  function Forward(p: Pt, h: nat, w: nat): set<Pt>
  {
    set q | q in {Pt(p.x + 1, p.y), Pt(p.x, p.y + 1)}
          && InBox(q, h, w)                       // ◀ R3
  }

  lemma R3_filter(p: Pt, h: nat, w: nat)
    ensures forall q :: q in Forward(p, h, w) ==> InBox(q, h, w)
  {
    // ? assert InBox(p, h, w) && p.x + 1 < h ==> Pt(p.x + 1, p.y) in Forward(p, h, w);
    // ? assert Pt(p.x, p.y + 1) in Forward(p, h, w);
    // ? assert Pt(p.x + 1, p.y + 1) !in Forward(p, h, w);
    // ? assert |Forward(p, h, w)| <= 2;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the diagonal neighbours of p inside the box. The candidates are the four
  // diagonal points (a literal, R2); the comprehension keeps those in the box (R3); the ensures
  // asks for nothing extra and nothing missing (R1). No proof steps: each step below is part of
  // the body, and leaving one out breaks the ensures.
  function Diag(p: Pt, h: nat, w: nat): set<Pt>
    ensures forall q :: q in Diag(p, h, w) <==> InBox(q, h, w) && DiagAdj(p, q)
  {
    set q | q in {Pt(p.x - 1, p.y - 1),
                  Pt(p.x - 1, p.y + 1),
                  Pt(p.x + 1, p.y - 1),           // ◀ W1
                  Pt(p.x + 1, p.y + 1)}
          && InBox(q, h, w)                       // ◀ W1
  }

  lemma W1_tests()
  {
    // ? assert Diag(Pt(0, 0), 3, 3) == {Pt(1, 1)};
    // ? assert Diag(Pt(1, 1), 3, 3) == {Pt(0, 0), Pt(0, 2), Pt(2, 0), Pt(2, 2)};
  }
}
