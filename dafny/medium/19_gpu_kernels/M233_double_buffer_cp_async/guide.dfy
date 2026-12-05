/* Guide for M233 (Double-buffered cp.async pipeline never reads a buffer being overwritten).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M233_double_buffer_cp_async/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M233` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a bakery with three shelves (no tiles, no buffers, no copies).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, datatypes, sequences, `forall` and
`exists` in specs).
*/
module M233Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bakery puts loaf number k on shelf Slot(k) = k % 3 of SHELVES = 3 shelves, and customers
  // buy the loaves in order. A Shop counts the loaves baked and sold, and shelf[i] is the number
  // of the loaf on shelf i. Bake puts the next loaf on its shelf, but only while fewer than
  // SHELVES loaves are unsold; Sell hands over the next loaf. Fresh says the next customer, if
  // there is a loaf for them, finds their own loaf on its shelf.
  const SHELVES: int := 3

  function Slot(k: int): int { k % SHELVES }

  datatype Shop = Shop(baked: int, sold: int, shelf: seq<int>)

  ghost predicate Opening(b: Shop) { b.baked == 0 && b.sold == 0 && |b.shelf| == SHELVES }

  ghost predicate Bake(b: Shop, b': Shop) {
    |b.shelf| == SHELVES && b.baked < b.sold + SHELVES
    && b' == b.(baked := b.baked + 1, shelf := b.shelf[Slot(b.baked) := b.baked])
  }

  ghost predicate Sell(b: Shop, b': Shop) { b.sold < b.baked && b' == b.(sold := b.sold + 1) }

  ghost predicate Step(b: Shop, b': Shop) { Bake(b, b') || Sell(b, b') }

  ghost predicate Fresh(b: Shop) {
    |b.shelf| == SHELVES && (b.sold < b.baked ==> b.shelf[Slot(b.sold)] == b.sold)
  }

  // ==== Part R ===============================================================================

  // R1 · an inductive invariant checked by three empty-bodied lemmas changes the GOAL LIST.
  // A system is an initial predicate and a step relation; a safety property must hold in every
  // state the steps reach. Prove it with an invariant Ok and three lemmas: Start ==> Ok, Ok and
  // one step ==> Ok afterwards, Ok ==> the property. With empty bodies the verifier unfolds the
  // predicates by itself, and a failing lemma's error has a related location "this proposition
  // could not be proved" at the conjunct it could not prove. Here a jar gets `day` coins on day
  // `day`. "coins >= 0" holds in every reachable state but is not inductive alone: a state with
  // day = -5 and coins = 0 satisfies it, and one step breaks it. The conjunct day >= 0 rules
  // that state out. Ok is written one conjunct per line, so a line can be commented out.
  datatype Jar = Jar(day: int, coins: int)

  ghost predicate R1_Start(j: Jar) { j.day == 0 && j.coins == 0 }

  ghost predicate R1_Tick(j: Jar, j': Jar) { j' == Jar(j.day + 1, j.coins + j.day) }

  ghost predicate R1_Ok(j: Jar) {
    && j.day >= 0                                          // ◀ R1
    && j.coins >= 0
  }

  lemma R1_start(j: Jar) requires R1_Start(j) ensures R1_Ok(j) {}

  lemma R1_keeps(j: Jar, j': Jar) requires R1_Ok(j) && R1_Tick(j, j') ensures R1_Ok(j') {}

  lemma R1_safe(j: Jar) requires R1_Ok(j) ensures j.coins >= 0 {}

  // R2 · a window over a ring of slots, `forall k :: lo <= k < hi ==> s[Slot(k)] == k`, changes
  // the CONTEXT: every k in the window sits in its slot. Writing the next number hi into
  // Slot(hi) keeps the window (now up to hi + 1) only if no k of the window shares that slot,
  // which holds when the window plus the new number fits in the ring: hi < lo + SHELVES. With a
  // constant ring size, the verifier does the `%` arithmetic by itself. Slot is a named function
  // because a quantifier needs a function term to trigger on (a bare `k % SHELVES` inside s[..]
  // also works here, but a named slot keeps every later witness in one form).
  lemma R2_put(s: seq<int>, lo: int, hi: int)
    requires |s| == SHELVES && lo <= hi
    requires forall k :: lo <= k < hi ==> s[Slot(k)] == k
    requires hi < lo + SHELVES                             // ◀ R2
    ensures forall k :: lo <= k < hi + 1 ==> s[Slot(hi) := hi][Slot(k)] == k
  {
    // ? assert lo < hi ==> Slot(hi) != Slot(lo);
    // ? assert s[Slot(hi) := hi][Slot(hi)] == hi;
  }

  // R3 · a step written as a datatype update, `b' == b.(f := v)`, changes the CONTEXT: b'.f is
  // v and every other field of b' equals b's. A seq update `s[i := v]` inside it keeps the length
  // and every other element. A step relation that is a disjunction of actions (Step) is split
  // into its actions by the verifier itself. No step: every probe is known.
  lemma R3_update(b: Shop, b': Shop)
    requires Bake(b, b')
  {
    // ? assert b'.sold == b.sold;
    // ? assert |b'.shelf| == SHELVES;
    // ? assert b'.shelf[Slot(b.baked)] == b.baked;
  }

  // R4 · `assert P(a, c);` at named values, before a goal `exists a, c :: P(a, c)`, changes the
  // CONTEXT. The verifier never invents a witness: it tries only terms already in the proof, and
  // `var a := ...;` alone does not put `Opening(a)` or `Bake(a, c)` into it. Asserting the body
  // at the named values does, and the exists follows. A state that is not what the action
  // computes makes that assert fail, with a related location inside the action.
  lemma R4_witness()
    ensures exists a: Shop, c: Shop :: Opening(a) && Bake(a, c) && c.shelf[0] == 0
  {
    var a := Shop(0, 0, [7, 7, 7]);
    var c := a.(baked := 1, shelf := [0, 7, 7]);
    assert Opening(a) && Bake(a, c) && c.shelf[0] == 0;   // ◀ R4
  }

  // R5 · `assert Slot(4) == Slot(1);` before a goal `!(forall k :: ...)` changes the CONTEXT.
  // The negation of a forall is an exists in disguise: it needs one k for which the body
  // fails, and the verifier never invents that k either. Asserting the fact at k = 4, written
  // with the function the forall mentions, puts the term Slot(4) in. The same fact as bare
  // numbers is true but does not mention Slot, so it does not help: the probe is a lemma that
  // tries it.
  ghost predicate Spread(lo: int, hi: int) { forall k :: lo < k < hi ==> Slot(k) != Slot(lo) }

  lemma R5_not_forall()
    ensures !Spread(1, 5)
  {
    assert Slot(4) == Slot(1);                             // ◀ R5
  }
  // ? lemma R5_numbers() ensures !Spread(1, 5) { assert 4 % 3 == 1 % 3; }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the bakery is always Fresh. Ok has two conjuncts: three shelves (it
  // comes first: the window indexes shelf), and the window of baked but unsold loaves sits on
  // its shelves (R2's shape with lo = sold, hi = baked). Fresh alone is not inductive: it says
  // nothing about the loaves behind the next one. The three lemmas have empty bodies (R1).
  // R2's bound needs no conjunct here: the action that writes a shelf (Bake) is the one whose
  // guard bounds it, so the bound is known at the write. When the write and the guard sit in
  // different actions, the bound has to be a conjunct of Ok.
  ghost predicate W1_Ok(b: Shop) {
    && |b.shelf| == SHELVES                                                   // ◀ W1
    && (forall k :: b.sold <= k < b.baked ==> b.shelf[Slot(k)] == k)          // ◀ W1
  }

  lemma W1_start(b: Shop) requires Opening(b) ensures W1_Ok(b) {}

  lemma W1_keeps(b: Shop, b': Shop) requires W1_Ok(b) && Step(b, b') ensures W1_Ok(b') {}

  lemma W1_safe(b: Shop) requires W1_Ok(b) ensures Fresh(b) {}

  // W2 · R3 + R4: with the guard loosened to b.baked < b.sold + SHELVES + 1, four Bakes from an
  // empty shop put loaf 3 on shelf 0 while loaf 0 is unsold, so the shop is not Fresh. Each
  // state is the update of the one before (R3), and one assert of the whole body (R4) proves
  // the exists. Here the failing part of Fresh has no forall, so no R5 witness is needed.
  ghost predicate W2_Bake(b: Shop, b': Shop) {
    |b.shelf| == SHELVES && b.baked < b.sold + SHELVES + 1
    && b' == b.(baked := b.baked + 1, shelf := b.shelf[Slot(b.baked) := b.baked])
  }

  lemma W2_trace()
    ensures exists b0: Shop, b1: Shop, b2: Shop, b3: Shop, b4: Shop ::
      Opening(b0) && W2_Bake(b0, b1) && W2_Bake(b1, b2) && W2_Bake(b2, b3) && W2_Bake(b3, b4)
      && !Fresh(b4)
  {
    var b0 := Shop(0, 0, [9, 9, 9]);
    var b1 := b0.(baked := 1, shelf := [0, 9, 9]);
    var b2 := b1.(baked := 2, shelf := [0, 1, 9]);
    var b3 := b2.(baked := 3, shelf := [0, 1, 2]);
    var b4 := b3.(baked := 4, shelf := [3, 1, 2]);
    // ? assert !Fresh(b4);
    assert Opening(b0) && W2_Bake(b0, b1) && W2_Bake(b1, b2) && W2_Bake(b2, b3) && W2_Bake(b3, b4) && !Fresh(b4);   // ◀ W2
  }
}
