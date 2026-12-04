/* Guide for M105 (Opaque handles with named export sets).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M105_export_sets_fd_table/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M105` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a gauge, no descriptor table).
Assumed: M104 (modules, `export provides`/`reveals`, `import X = A`, calling exported lemmas) and
Dafny basics (datatypes, functions, lemmas, `requires`/`ensures`).
*/
module M105Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Gauge is a library with TWO named export sets. A gauge G(val, cap) climbs by one per Tick up to
  // its cap, then stays; Tick returns the pair (new gauge, whether it moved). Ok is its invariant.
  //   Api     : for ordinary clients. Everything is provided, nothing revealed: the type G is
  //             opaque (no constructor, no fields) and every body is hidden.
  //   Inspect : for a checking tool. The type G and the predicate Ok are revealed (constructor,
  //             fields, Ok's body); Zero, Tick and Val are only provided. No lemmas.
  module Gauge {
    export Api provides G, Ok, Zero, Tick, Val, ZeroOk, TickOk
    export Inspect
      provides Ok, Zero, Tick, Val
      reveals G
      reveals Ok                                    // ◀ R1

    datatype G = G(val: nat, cap: nat)

    ghost predicate Ok(g: G) { g.val <= g.cap }

    function Zero(cap: nat): G { G(0, cap) }

    function Tick(g: G): (G, bool)
    {
      if g.val < g.cap then (G(g.val + 1, g.cap), true) else (g, false)
    }

    function Val(g: G): nat { g.val }

    // Inside Gauge every body is visible, so both lemmas verify with `{}`.
    lemma ZeroOk(cap: nat)
      ensures Ok(Zero(cap)) && Val(Zero(cap)) == 0
    {}

    lemma TickOk(g: G)
      requires Ok(g)
      ensures Ok(Tick(g).0)
      ensures Val(Tick(g).0) == if Tick(g).1 then Val(g) + 1 else Val(g)
    {}
  }

  // ==== Part R ===============================================================================

  module InspectClient {
    import I = Gauge`Inspect

    // R1 · `export Inspect … reveals G, Ok` with `import I = Gauge`Inspect` changes the CONTEXT of
    // this client: the backtick picks the export set, and in this one the datatype G is revealed
    // (I.G(2, 5) and g.val can be written) and so is Ok's body. A provided name (Val) keeps its
    // body hidden even here. Comment out the ◀ R1 line in Gauge: Ok becomes provided only.
    lemma R1_reveals(g: I.G)
      requires I.Ok(g)
      ensures g.val <= g.cap
    {
      // ? assert I.Ok(I.G(2, 5));
      // ? assert I.Val(g) == g.val;
    }
  }

  module ApiClient {
    import A = Gauge`Api

    // R2 · `import A = Gauge`Api`, where Api PROVIDES the datatype G, changes the CONTEXT: A.G is an
    // opaque type. Values of it can be declared, passed and compared with ==, but there is no
    // constructor, no field and no `match`, and every body is hidden. The verifier still knows that
    // a function gives equal results on equal arguments. Every other fact comes from a lemma call.
    lemma R2_opaque(cap: nat)
      ensures A.Val(A.Zero(cap)) == 0
    {
      // ? assert A.Val(A.Zero(cap)) == 0;
      // ? assert A.Zero(cap) == A.Zero(cap + 0);
      // ? assert A.Zero(3) != A.Zero(4);
      A.ZeroOk(cap);                                // ◀ R2
    }

    // R3 · a provided predicate in a lemma's `requires` changes the GOAL LIST of every call: the
    // caller must prove A.Ok(g), and with Ok's body hidden the only way is an earlier lemma whose
    // `ensures` gives it. Ok works as a token handed from one lemma call to the next.
    lemma R3_token()
      ensures A.Ok(A.Tick(A.Zero(3)).0)
    {
      A.ZeroOk(3);                                  // ◀ R3
      A.TickOk(A.Zero(3));
    }

    // R4 · a pair result `Tick(g): (G, bool)` and `requires (g1, moved) == A.Tick(g)` change the
    // CONTEXT: the parts of a pair are p.0 and p.1, and an equation between pairs gives
    // g1 == A.Tick(g).0 and moved == A.Tick(g).1. A lemma whose `ensures` talks about A.Tick(g).0
    // therefore talks about g1. The call must be at g, the argument of the Tick.
    lemma R4_pair(g: A.G, g1: A.G, moved: bool)
      requires A.Ok(g)
      requires (g1, moved) == A.Tick(g)
      ensures moved ==> A.Val(g1) == A.Val(g) + 1
    {
      // ? assert g1 == A.Tick(g).0;
      // ? assert moved ==> A.Val(g1) == A.Val(g) + 1;
      A.TickOk(g);                                  // ◀ R4
    }

    // ==== Part W =============================================================================

    // W1 · R2 + R3 + R4: two Ticks from a fresh gauge with cap 5. The requires name each pair; the
    // token Ok runs ZeroOk → TickOk at the start → TickOk at g1, and each call also says how Val
    // moved. Remove one of the first two calls: the next call's requires fails, and so does a
    // postcondition.
    lemma W1_two_ticks(g1: A.G, m1: bool, g2: A.G, m2: bool)
      requires (g1, m1) == A.Tick(A.Zero(5))
      requires (g2, m2) == A.Tick(g1)
      ensures A.Ok(g2)
      ensures A.Val(g2) <= 2
    {
      A.ZeroOk(5);                                  // ◀ W1
      A.TickOk(A.Zero(5));                          // ◀ W1
      A.TickOk(g1);                                 // ◀ W1
    }
  }
}
