/* Guide for M285 (Uniform-grid neighbour query is complete when the cell size covers the radius).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M285_spatial_hash_neighbor_query/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M285` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (pages of a book; no plane, no
distances).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sets, maps, `forall` and `exists`
in specs).
*/
module M285Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A book has L lines on every page. Line n is on page Page(n, L); lines and pages count from 0.
  function Page(n: int, L: int): int
    requires 0 < L
  {
    n / L
  }

  // The marked lines ns that lie between the lines a and b, both included, found the way a reader
  // does it: turn only the pages from a's to b's, and check the line numbers there.
  function Skim(ns: set<int>, a: int, b: int, L: int): set<int>
    requires 0 < L
  {
    set n | n in ns && Page(a, L) <= Page(n, L) <= Page(b, L) && a <= n <= b
  }

  // What `/` means: line n is somewhere on its page. Known with no step, for a variable L too.
  lemma OnItsPage(n: int, L: int)
    requires 0 < L
    ensures L * Page(n, L) <= n < L * Page(n, L) + L
  {
  }

  // Multiplying an inequality by a positive number. The verifier proves it with an empty body; the
  // entries below show that it does not think of using it.
  lemma TimesLe(k: int, p: int, q: int)
    requires 0 < k && p <= q
    ensures k * p <= k * q
  {
  }

  // ==== Part R ===============================================================================

  // R1 · a product fact, supplied by a lemma call, changes the CONTEXT. The verifier knows what `/`
  // means (OnItsPage), but not that a later line is never on an earlier page. That needs an
  // inequality between two PRODUCTS, L times one page number and L times the other, and the
  // verifier does not multiply inequalities by itself. Assume the opposite with an `if`, and call
  // TimesLe on the two page numbers: the products then put line b before line a.
  lemma R1_later_page(a: int, b: int, L: int)
    requires 0 < L && a <= b
    ensures Page(a, L) <= Page(b, L)
  {
    // ? assert Page(a, L) <= Page(b, L);
    if Page(a, L) >= Page(b, L) + 1 {
      TimesLe(L, Page(b, L) + 1, Page(a, L));          // ◀ R1
    }
  }

  // R2 · one one-sided lemma, called twice, changes the CONTEXT twice. The claim has two halves. R1
  // proves one inequality; called with other arguments it gives the other one too. Each half needs
  // its own call: with one of them missing the verifier searches among products until it gives up
  // ("Verification out of resource").
  lemma R2_between(a: int, n: int, b: int, L: int)
    requires 0 < L && a <= n <= b
    ensures Page(a, L) <= Page(n, L) <= Page(b, L)
  {
    R1_later_page(a, n, L);                            // ◀ R2
    R1_later_page(n, b, L);                            // ◀ R2
  }

  // R3 · `forall n | R(n) ensures Q(n) { … }` changes the CONTEXT: inside, n is one arbitrary value
  // with R(n), so a lemma can be called at it; afterwards "for every n with R(n), Q(n)" is known.
  // A lemma call outside speaks about its own arguments only.
  lemma R3_all_marks(ns: set<int>, a: int, L: int)
    requires 0 < L && forall n :: n in ns ==> a <= n
    ensures forall n :: n in ns ==> Page(a, L) <= Page(n, L)
  {
    forall n | n in ns
      ensures Page(a, L) <= Page(n, L)
    {
      // ? assert a <= n;
      R1_later_page(a, n, L);                          // ◀ R3
    }
  }

  // R4 · asserting the conditions at concrete values changes the CONTEXT: it supplies the witness
  // of an `exists`. With several variables the verifier needs a value for each one, and it takes
  // them from the terms in the proof that look like the conditions. Names alone
  // (`var a, b := 0, 1;`) are no such terms, and one condition may leave a variable open: the first
  // assert says nothing about c, the second nothing about a.
  lemma R4_witness()
    ensures exists a: int, b: int, c: int, L: int ::
      0 < L && a < b < c && Page(a, L) == Page(b, L) && Page(b, L) < Page(c, L)
  {
    var a, b, c, L := 0, 1, 2, 2;
    assert Page(a, L) == Page(b, L);                   // ◀ R4
    assert Page(b, L) < Page(c, L);                    // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: skimming finds every marked line between a and b, and nothing else. The `<==>` is
  // two claims. "What Skim returns is marked and lies between a and b" is part of Skim's own test.
  // "No such line is missed" is not: its page has to be one of those the reader turns, which is R2
  // at that line, and a forall statement (R3) says it for all of them.
  lemma W1_skim_exact(ns: set<int>, a: int, b: int, L: int)
    requires 0 < L
    ensures forall n :: n in Skim(ns, a, b, L) <==> n in ns && a <= n <= b
  {
    // ? assert forall n :: n in Skim(ns, a, b, L) ==> n in ns && a <= n <= b;
    // ? assert forall n :: n in ns && a <= n <= b ==> n in Skim(ns, a, b, L);
    forall n | n in ns && a <= n <= b
      ensures n in Skim(ns, a, b, L)
    {
      R2_between(a, n, b, L);                          // ◀ W1
    }
  }
}
