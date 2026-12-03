/* Guide for H023 (Red-black insert (Okasaki)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H023_red_black_insert/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H023` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no colors, no search order, no
black height).
Assumed: Dafny basics (datatypes, `match`, recursive functions and predicates, lemmas,
`requires`/`ensures`, sets, `ghost`), and a function's `ensures` being known at its recursive calls.
*/
module H023Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A list of integers.
  datatype IList = INil | ICons(head: int, tail: IList)

  // FirstTwoUp(xs): if xs has two elements or more, the first is <= the second.
  ghost predicate FirstTwoUp(xs: IList)
  {
    xs.ICons? && xs.tail.ICons? ==> xs.head <= xs.tail.head
  }

  // A binary tree of integers, with Vals(t) the set of its values and Pos(t) "every value in t is
  // positive", a recursive predicate like the exercise's invariants.
  datatype BT = Tip | Bin(lo: BT, val: int, hi: BT)

  ghost function Vals(t: BT): set<int>
  {
    match t
    case Tip => {}
    case Bin(l, v, r) => Vals(l) + {v} + Vals(r)
  }

  ghost predicate Pos(t: BT)
  {
    match t
    case Tip => true
    case Bin(l, v, r) => Pos(l) && v > 0 && Pos(r)
  }

  // A row of lamps, each on or off. Lead(xs): the first lamp is on. Spaced(xs): no two
  // neighbouring lamps are both on. Lit(xs) counts the lamps that are on, Len(xs) all lamps.
  datatype Lamps = Dark | Lamp(on: bool, next: Lamps)

  predicate Lead(xs: Lamps)
  {
    xs.Lamp? && xs.on
  }

  ghost predicate Spaced(xs: Lamps)
  {
    match xs
    case Dark => true
    case Lamp(b, n) => Spaced(n) && (b ==> !Lead(n))
  }

  ghost function Lit(xs: Lamps): nat
  {
    match xs
    case Dark => 0
    case Lamp(b, n) => Lit(n) + (if b then 1 else 0)
  }

  ghost function Len(xs: Lamps): nat
  {
    match xs
    case Dark => 0
    case Lamp(_, n) => Len(n) + 1
  }

  // ==== Part R ===============================================================================

  // R1 · `match (e1, e2)` with nested constructor patterns changes the GOAL LIST: one goal per
  // case, and in each case the scrutinee has that shape (`xs == ICons(x, ICons(y, rest))`, with
  // the pattern's names bound). Cases are tried in order, so the catch-all `case _` knows that no
  // earlier pattern matched, and nothing more. A pattern can look several constructors deep and
  // fix a constructor in one component (`true`) while binding names in another.
  function R1_order(up: bool, xs: IList): IList
    ensures up ==> FirstTwoUp(R1_order(up, xs))
  {
    match (up, xs)
    case (true, ICons(x, ICons(y, rest))) => if x <= y then xs else ICons(y, ICons(x, rest))   // ◀ R1
    case _ =>
      // ? assert !(up && xs.ICons? && xs.tail.ICons?);
      // ? assert !up;
      xs
  }

  // R2 · `assert P(Bin(a, x, b));` on the middle node of a nested pattern changes the CONTEXT. A
  // recursive predicate on a variable unfolds ONE level by itself: from Pos(t) the verifier learns
  // Pos(t.lo), but not what Pos says inside t.lo. Asserting the predicate on the middle node,
  // rebuilt from the pattern's names, puts a constructor term in front of it, and that one unfolds
  // again: Pos(a), x > 0 and Pos(b) become known.
  function R2_rotate(t: BT): BT
    requires Pos(t)
    ensures Pos(R2_rotate(t))
  {
    match t
    case Bin(Bin(a, x, b), y, c) =>
      // ? assert Pos(t.lo);
      // ? assert Pos(a);
      assert Pos(Bin(a, x, b));      // ◀ R2
      Bin(a, x, Bin(b, y, c))
    case _ => t
  }

  // R3 · a strengthened induction changes the GOAL: when the fact you want is too weak to be its
  // own induction hypothesis, prove a stronger statement whose extra term depends on the root, then
  // get the fact as a corollary. Here "at most half the lamps (rounded up) are on" fails as an
  // induction: a lit first lamp needs the rest to have at most HALF its lamps on, rounded DOWN,
  // which the rounded-up hypothesis does not give. The strong form charges one extra lamp only when
  // the first lamp is on. {:induction false} turns off Dafny's own induction, so the recursive
  // call is the induction hypothesis.
  lemma {:induction false} R3_strong(xs: Lamps)
    requires Spaced(xs)
    ensures 2 * Lit(xs) <= Len(xs) + (if Lead(xs) then 1 else 0)
  {
    match xs
    case Dark =>
    case Lamp(_, n) =>
      R3_strong(n);                  // ◀ R3
  }

  // ? lemma {:induction false} R3_weak(xs: Lamps) requires Spaced(xs) ensures 2 * Lit(xs) <= Len(xs) + 1 { match xs case Dark => case Lamp(_, n) => R3_weak(n); }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a tuple match whose first case looks two levels into t (its right child is a
  // node), and rebuilds the pieces as two nodes. Pos of the new tree needs Pos of b and c, which
  // sit inside t.hi: the R2 step on that middle node. The other cases fall through to `case _`.
  function W1_lift(go: bool, t: BT, z: int, u: BT): BT
    requires Pos(t) && Pos(u) && z > 0
    ensures Pos(W1_lift(go, t, z, u))
    ensures Vals(W1_lift(go, t, z, u)) == Vals(t) + {z} + Vals(u)
  {
    match (go, t)
    case (true, Bin(a, x, Bin(b, y, c))) =>
      assert Pos(Bin(b, y, c));      // ◀ W1
      Bin(Bin(a, x, b), y, Bin(c, z, u))
    case _ => Bin(t, z, u)
  }

  // W2 · R3, then the corollary: with the first lamp off, the strong form has no extra term, and
  // one call gives the clean bound. Without {:induction false} Dafny proves this one by an
  // induction of its own, two lamps at a time; with it, the call is the whole proof.
  lemma {:induction false} W2_dark_front(xs: Lamps)
    requires Spaced(xs) && !Lead(xs)
    ensures 2 * Lit(xs) <= Len(xs)
  {
    R3_strong(xs);                   // ◀ W2
  }
}
