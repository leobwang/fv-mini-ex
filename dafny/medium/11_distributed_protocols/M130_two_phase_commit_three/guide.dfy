/* Guide for M130 (Two-phase commit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M130_two_phase_commit_three/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M130` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no votes, no decisions, no
network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
`exists`/`forall`).
*/
module M130Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A box with two faces, top and side, each unpainted (Nothing) or painted a Color, and a count
  // n of Side steps. Tint(b, k) says k is the colour the box shows so far (Nothing: none yet),
  // one conjunct per line so an error can point at the one that fails. OneTint(b) says such a k
  // exists: an invariant that is an `exists`, like the exercise's Inv. A step either paints the
  // top Red (Top), or, with a parameter x, paints the side Green when x > 0 and leaves it
  // otherwise, counting the step in n (Side).
  datatype Color = Red | Green
  datatype Maybe<T> = Nothing | Just(get: T)
  datatype Box = Box(top: Maybe<Color>, side: Maybe<Color>, n: int)

  ghost predicate Tint(b: Box, k: Maybe<Color>)
  {
    && (b.top == Nothing || b.top == k)              // the top shows k, or nothing yet
    && (b.side == Nothing || b.side == k)            // the side shows k, or nothing yet
    && (k == Just(Red) ==> b.top == Just(Red))       // Red is shown only once the top is Red
    && (k == Just(Green) ==> b.side == Just(Green))  // Green is shown only once the side is Green
  }

  ghost predicate OneTint(b: Box)
  {
    exists k: Maybe<Color> :: Tint(b, k)
  }

  ghost predicate Top(b: Box, b': Box)
  {
    && b.top == Nothing
    && b.side != Just(Green)
    && b' == b.(top := Just(Red))
  }

  ghost predicate Side(b: Box, b': Box, x: int)
  {
    && b.top != Just(Red)
    && b' == b.(side := if x > 0 then Just(Green) else b.side, n := b.n + 1)
  }

  ghost predicate Step(b: Box, b': Box)
  {
    || Top(b, b')
    || (exists x: int :: Side(b, b', x))
  }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness, it only tries terms already in the proof. Asserting P at a concrete t puts
  // the term P(t) in, and the `exists` follows. A wrong witness fails, and the error's related
  // location is the conjunct of P that fails at t.
  lemma R1_witness(b: Box)
    requires b.top == Just(Red) && b.side == Nothing
    ensures OneTint(b)
  {
    // ? assert OneTint(b);
    // ? assert Tint(b, Nothing);
    assert Tint(b, Just(Red));   // ◀ R1
  }

  // R2 · `var k: Maybe<Color> :| Tint(b, k);` changes the CONTEXT: from a known `exists` (here the
  // requires OneTint(b)) it takes a name k with Tint(b, k) known, and nothing else about k. The
  // name is what you build the next witness from (the line after the step, an R1 step). Usually
  // you declare and choose at once; here k is declared first (as Nothing) only so that the file
  // still resolves when the step is commented out.
  lemma R2_name(b: Box)
    requires OneTint(b) && b.top == Nothing
    ensures OneTint(b.(top := b.side))
  {
    var k: Maybe<Color> := Nothing;
    // ? assert Tint(b, k);
    k :| Tint(b, k);   // ◀ R2
    // ? assert b.side != Nothing ==> b.side == k;
    assert Tint(b.(top := b.side), k);
  }

  // R3 · `assert o.Just? ==> o.get == Red || o.get == Green;` changes the CONTEXT: the verifier
  // splits a Color into Red and Green only for a term such as o.get that it sees. Without that
  // term it does not even know o == Nothing || o == Just(Red) || o == Just(Green) (the first
  // probe). The assert is true for every o, so it verifies at once, but it puts o.get in: after
  // it, o is split into its three values, and o != Just(Green) gives the conclusion.
  lemma R3_destructor(o: Maybe<Color>, c: Maybe<Color>)
    requires o != Just(Green)
    requires c == Nothing || c == o
    ensures c == Nothing || c == Just(Red)
  {
    // ? assert o == Nothing || o == Just(Red) || o == Just(Green);
    assert o.Just? ==> o.get == Red || o.get == Green;   // ◀ R3
    // ? assert o == Nothing || o == Just(Red);
  }

  // R4 · `assert P(t1) || P(t2) || P(t3);` before an `exists x :: P(x)` goal changes the CONTEXT:
  // when the witness depends on which step happened, you need not pick it. Give every candidate
  // as one disjunction; the verifier splits Step (and the `if` inside Side) by itself and finds,
  // for each case, a disjunct that holds. Every candidate a case needs must be listed: drop one
  // and the assert fails (the probes). A failing disjunction says only "assertion might not
  // hold", with no conjunct to point at.
  lemma R4_candidates(b: Box, b': Box)
    requires Tint(b, Nothing) && Step(b, b')
    ensures OneTint(b')
  {
    // ? assert Tint(b', Nothing) || Tint(b', Just(Red));
    // ? assert Tint(b', Nothing) || Tint(b', Just(Green));
    assert Tint(b', Nothing) || Tint(b', Just(Red)) || Tint(b', Just(Green));   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: Step keeps OneTint. Name the old witness k (R2), let the verifier split k
  // into its three values (R3), then give the candidates (R4): the colour stays k, or the top
  // turns Red, or the side turns Green.
  lemma W1_step(b: Box, b': Box)
    requires OneTint(b) && Step(b, b')
    ensures OneTint(b')
  {
    var k: Maybe<Color> :| Tint(b, k);
    // ? assert Tint(b', k) || Tint(b', Just(Red));
    assert k.Just? ==> k.get == Red || k.get == Green;                  // ◀ W1
    assert Tint(b', k) || Tint(b', Just(Red)) || Tint(b', Just(Green));   // ◀ W1
  }
}
