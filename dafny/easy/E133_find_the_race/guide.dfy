/* Guide for E133 (Find the race in a warp-synchronous tail).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E133_find_the_race/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E133` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (cars in a parking lot, not
accesses in a warp).
Assumed: E013 and E041 (set comprehensions), E016 (asserting a witness), E019 (datatypes) and
Dafny basics (lemmas, `ensures`, predicates).
*/
module E133Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Squares() = {0, 1, 4, 9, 16}, written as a comprehension over k = 0 .. 4 with the named
  // function Sq as its term. NoNeighbors(S): no two members of S are consecutive integers.
  function Sq(k: int): int { k * k }
  function Squares(): set<int> { set k | 0 <= k < 5 :: Sq(k) }
  predicate NoNeighbors(S: set<int>) { forall x, y :: x in S && y in S ==> y != x + 1 }

  // A parking lot. Car(owner, spot): a car of resident `owner` parked in `spot`. Resident p
  // parks at home in spot Home(p) = 2p and as a guest in spot Guest(p) = p + 3. Lot() holds
  // both cars of residents 0 .. 3. Two cars Clash when different residents use one spot.
  datatype Car = Car(owner: int, spot: int)
  function Home(p: int): int { 2 * p }
  function Guest(p: int): int { p + 3 }
  function Lot(): set<Car> {
    (set p | 0 <= p < 4 :: Car(p, Home(p))) + (set p | 0 <= p < 4 :: Car(p, Guest(p)))
  }
  predicate Clash(a: Car, b: Car) { a.owner != b.owner && a.spot == b.spot }
  predicate NoClash(L: set<Car>) { forall a, b :: a in L && b in L ==> !Clash(a, b) }

  // ==== Part R ===============================================================================

  // R1 · membership in a set comprehension `set k | R(k) :: F(k)` changes the CONTEXT. The
  // verifier knows: y is a member exactly when y == F(t) for some t with R(t). It finds that t
  // only from a term F(t) already in the proof: 9 in Squares() is not known, Sq(3) in Squares()
  // is. Mentioning Sq(3) (here by asserting its value) puts the term in, and 9 follows.
  lemma R1_member()
    ensures 9 in Squares()
  {
    // ? assert Sq(3) in Squares();
    assert Sq(3) == 9;                    // ◀ R1
  }

  // R2 · refuting a pairwise forall changes the CONTEXT. NoNeighbors says: for every pair of
  // members x, y, y != x + 1. To show it is false, the verifier needs a pair of members that are
  // neighbours. It never searches the set: it tries the forall only on members already in the
  // proof. Asserting that Sq(0) and Sq(1) are members puts both in, and the forall fails on the
  // pair (0, 1). One member is not enough: a pair needs two.
  lemma R2_refute()
    ensures !NoNeighbors(Squares())
  {
    // ? assert 0 in Squares();
    assert Sq(0) in Squares();            // ◀ R2
    assert Sq(1) in Squares();            // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on datatype values: find the clash in the lot. On paper, resident p's guest
  // spot p + 3 is resident q's home spot 2q when p = 1, q = 2 (spot 4). Assert both cars in the
  // comprehension's own form, Car(2, Home(2)), not Car(2, 4). Resident 3 also lands on one spot
  // twice (Home(3) == Guest(3) == 6), but both cars are resident 3's, so they do not Clash.
  lemma W1_clash()
    ensures !NoClash(Lot())
  {
    // ? assert Car(2, 4) in Lot();
    // ? assert Clash(Car(3, Home(3)), Car(3, Guest(3)));
    assert Car(2, Home(2)) in Lot();      // ◀ W1
    assert Car(1, Guest(1)) in Lot();     // ◀ W1
  }
}
