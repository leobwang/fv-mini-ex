/* Guide for E143 (An AABB overlap test is exact).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E143_aabb_overlap_witness/guide.dfy` verifies the
    file as it stands; `tools/guide_sync.py -v dafny E143` runs every experiment and prints what it
    says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (opening hours, not boxes).
Assumed: Dafny basics (methods, `requires`/`ensures`, predicates, `if`, `assert`, `exists`).
*/
module E143Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Seat(rows, cols, i, j): a hall with rows 1 .. rows and columns 1 .. cols has a seat (i, j).
  predicate Seat(rows: int, cols: int, i: int, j: int) { 1 <= i <= rows && 1 <= j <= cols }

  // Open(from, close, t): something open from time from up to time close, both included, is open
  // at time t.
  predicate Open(from: int, close: int, t: int) { from <= t <= close }

  // ==== Part R ===============================================================================

  // R1 · a witness for a GOAL `exists i, j :: P(i, j)` changes the CONTEXT. The verifier never
  // invents values for i and j: it tries only values for which a term P(_, _) already appears in
  // the proof. `assert P(c, d);` proves P at the concrete pair (c, d) and puts that term in; then
  // the exists follows with i = c, j = d. One assert names both values.
  lemma R1_witness(rows: int, cols: int)
    requires 1 <= rows && 1 <= cols
    ensures exists i, j :: Seat(rows, cols, i, j)
  {
    // ? assert exists i, j :: Seat(rows, cols, i, j);
    assert Seat(rows, cols, 1, 1);         // ◀ R1
  }

  // R2 · `ensures r <==> E` changes the GOAL LIST: it is two goals, r ==> E and E ==> r. When E is
  // an `exists`, they differ in difficulty. In E ==> r the exists is known, so the verifier has a
  // t to work with and needs no help. In r ==> E the exists is the goal, and needs a witness (R1).
  // The witness is right only when r holds, so the assert goes inside `if r { … }`, where r is
  // known.
  method R2_iff(from: int, close: int) returns (r: bool)
    ensures r <==> exists t :: Open(from, close, t)
  {
    r := from <= close;
    // ? assert (exists t :: Open(from, close, t)) ==> r;
    // ? assert r ==> exists t :: Open(from, close, t);
    // ? assert Open(from, close, from);
    if r {
      assert Open(from, close, from);      // ◀ R2
    }
  }

  // R3 · the expression `if c then e1 else e2` picks a value, and changes the CONTEXT: afterwards
  // m == e1 is known if c holds and m == e2 if not. With c comparing the two values, m is the
  // larger one: at least p, at least q, and equal to one of them. Dafny has no built-in max.
  method R3_larger(p: int, q: int) returns (m: int)
    ensures p <= m
    ensures q <= m
  {
    m :=
      if q > p then q else                 // ◀ R3
      p;
    // ? assert m == p || m == q;
    // ? assert m == q;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a meeting. One person is free from time p, another from time q, and the
  // building closes at `close`. r says whether some time t suits both. The first time that suits
  // both is the later of the two starts: compute it (R3) where r is known (R2), then assert that
  // it suits both (R1).
  method W1_meeting(p: int, q: int, close: int) returns (r: bool)
    ensures r <==> exists t :: Open(p, close, t) && Open(q, close, t)
  {
    r := p <= close && q <= close;
    if r {
      // ? assert Open(q, close, p);
      var t :=
        if q > p then q else               // ◀ W1
        p;
      // ? assert exists t :: Open(p, close, t) && Open(q, close, t);
      assert Open(p, close, t) && Open(q, close, t);   // ◀ W1
    }
  }
}
