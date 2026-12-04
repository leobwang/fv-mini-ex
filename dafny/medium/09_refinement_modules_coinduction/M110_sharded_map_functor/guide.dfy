/* Guide for M110 (A sharding functor over any map implementation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    piece of a wrong body instead: uncommented, they join the line below and break it on purpose.
    Two probes are whole declarations: Dafny rejects the first before verifying anything, and
    accepts the second.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/09_refinement_modules_coinduction/M110_sharded_map_functor/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M110` runs every experiment and prints what it says.
    To try your own variant, copy the file to a scratch folder and run
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sparse vectors, no shards).
Assumed: E102 (abstract module, refines, bodiless functions with ensures), M105 (a hidden
predicate as a token) and Dafny basics (functions, lemmas, sequences, maps).
*/
module M110Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // ParitySpec is an interface for a counter that only reports whether it is even: a state of
  // some type P, an invariant Ok, Even(p), the state Start() and Tick(p) (one more). NatParity
  // stores the count as a nat. TwoCounters is a FUNCTOR: it takes ANY implementation Base of
  // ParitySpec and builds a new one from two Base counters (a sequence of length 2). Even says
  // whether the SUM of the two counts is even, and Tick advances the counter in lane Lane().
  // NatPair and PairOfPairs instantiate it: once with NatParity, once with NatPair itself.
  abstract module ParitySpec {
    type P

    ghost predicate Ok(p: P)

    function Even(p: P): bool

    function Start(): P
      ensures Ok(Start()) && Even(Start())

    function Tick(p: P): P
      requires Ok(p)
      ensures Ok(Tick(p)) && Even(Tick(p)) == !Even(p)
  }

  module NatParity refines ParitySpec {
    type P = nat

    ghost predicate Ok(p: P) { true }

    function Even(p: P): bool { p % 2 == 0 }

    function Start(): P { 0 }

    function Tick(p: P): P { p + 1 }
  }

  // ==== Part R ===============================================================================

  // R1 · `import Base : ParitySpec` inside an abstract module changes the CONTEXT: Base is a
  // module PARAMETER that stands for any module refining ParitySpec. Base.P is a type with no
  // description at all, and Base's functions are known only by their contracts, so a fact about
  // Base comes from an ensures, and every call must meet Base's requires (Base.Ok is a token, as
  // in M105). Only an abstract module may have such an import.
  //
  // R2 · `abstract module TwoCounters refines ParitySpec` with bodies that call Base changes the
  // GOAL LIST: each body is checked against ParitySpec's ensures, using Base's contracts only.
  // Base's requires become goals inside the bodies, and only TwoCounters' own Ok can supply them:
  // Ok must say that every Base counter it holds satisfies Base.Ok.
  //
  // R3 · a bodiless function in the functor (`function Lane(): nat ensures Lane() < 2`) is a
  // parameter too, and changes the CONTEXT: the bodies know only its ensures. Every instance must
  // give it a body, which is checked against that ensures.
  //
  // R6 · a function with no requires that indexes a sequence changes the GOAL LIST: every p[i]
  // must be in range for EVERY p. A refining function cannot add a requires, so the guard is a
  // conjunct to the LEFT of the indexing: `&&` checks its right side assuming its left side.
  abstract module TwoCounters refines ParitySpec {
    import Base : ParitySpec

    function Lane(): nat
      ensures Lane() < 2                                      // ◀ R3

    type P = seq<Base.P>

    ghost predicate Ok(p: P)
    {
      && |p| == 2
      && forall i :: 0 <= i < 2 ==> Base.Ok(p[i])             // ◀ R2
    }

    function Even(p: P): bool
    {
      && |p| == 2                                             // ◀ R6
      && Base.Even(p[0]) == Base.Even(p[1])
    }

    function Start(): P { [Base.Start(), Base.Start()] }

    function Tick(p: P): P { p[Lane() := Base.Tick(p[Lane()])] }

    lemma R1_param(q: Base.P)
      requires Base.Ok(q)                                     // ◀ R1
      ensures Base.Even(Base.Tick(Base.Tick(q))) == Base.Even(q)
    {
      // ? assert Base.Even(Base.Start());
      // ? assert Base.Even(q);
    }
  }

  // R4 · `module NatPair refines TwoCounters { import Base = NatParity … }` INSTANTIATES the
  // functor, and changes the CONTEXT inside NatPair: Base is now NatParity, whose bodies are
  // visible, so the verifier can compute Start() and Tick(Start()) here. The new body of Lane is
  // checked against the functor's ensures; TwoCounters' bodies are not re-proved.
  module NatPair refines TwoCounters {
    import Base = NatParity

    function Lane(): nat
    {
      // ? 1 +
      1
    }

    lemma R4_instance()
      ensures Tick(Start()) == [0, 1]
    {
      // ? assert Base.Start() == 0;
      // ? assert Tick(Start()) == [1, 0];
    }
  }

  // R5 · `import Base = NatPair` NESTS the functor: the parameter is itself an instance, so a
  // state is a sequence of 2 sequences of 2 counters. The verifier unfolds the nested bodies
  // only so far: name the inner step with an assert.
  module PairOfPairs refines TwoCounters {
    import Base = NatPair

    function Lane(): nat { 0 }

    lemma R5_nested()
      ensures Tick(Start()) == [[0, 1], [0, 0]]
    {
      // ? assert !Even(Tick(Start()));
      assert Base.Tick(Base.Start()) == [0, 1];               // ◀ R5
    }
  }

  // R7 · `map k | k in a.Keys + b.Keys && … :: e` changes the GOAL LIST: a map comprehension
  // must have a finite domain, and Dafny accepts it only when one of the conjuncts about k bounds
  // k by a finite collection that does not depend on k (which conjunct comes first does not
  // matter for finiteness). `k in Pick(a, b, k)` does depend on k, so on its own it is rejected;
  // the union of the two key sets bounds it. Pick is "multiples of 3 from a, the rest from b".
  module SparseVectors {
    function Pick(a: map<int, int>, b: map<int, int>, k: int): map<int, int>
    {
      if k % 3 == 0 then a else b
    }

    ghost function R7_Split(a: map<int, int>, b: map<int, int>): map<int, int>
    {
      map k | k in a.Keys + b.Keys && k in Pick(a, b, k) :: Pick(a, b, k)[k]
    }

    // ? ghost function R7_Unbounded(a: map<int, int>, b: map<int, int>): map<int, int> { map k | k in Pick(a, b, k) :: Pick(a, b, k)[k] }

    // ? ghost function R7_Swapped(a: map<int, int>, b: map<int, int>): map<int, int> { map k | k in Pick(a, b, k) && k in a.Keys + b.Keys :: Pick(a, b, k)[k] }

    lemma R7_lookup()
      ensures R7_Split(map[3 := 30, 4 := 40], map[3 := 7, 5 := 50]) == map[3 := 30, 5 := 50]
    {
      // ? assert 3 in R7_Split(map[], map[3 := 7]);
      // ? assert 4 in R7_Split(map[4 := 40], map[]);
    }

    // ==== Part W =============================================================================

    // W1 · R6 + R7: merging two sparse vectors, a's value winning. The domain is the union of the
    // key sets (R7); the lookup b[k] is guarded by `if k in a … else`, which together with the
    // domain conjunct puts k in b (R6). Dafny's own map union `+` keeps the RIGHT map's value
    // when both have the key: W1_Merged(a, b) is b + a, not a + b.
    ghost function W1_Merged(a: map<int, int>, b: map<int, int>): map<int, int>
    {
      map k | k in a.Keys + b.Keys :: if k in a then a[k] else b[k]
    }

    lemma W1_union(a: map<int, int>, b: map<int, int>)
      ensures W1_Merged(a, b) == b + a
    {
      // ? assert W1_Merged(a, b) == a + b;
      // ? assert W1_Merged(map[1 := 10], map[1 := 20]) == map[1 := 20] + map[1 := 10];
    }
  }
}
