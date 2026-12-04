/* Guide for M136 (Raft-lite election safety).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M136_raft_one_leader_per_term/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M136` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, votes, terms,
leaders, networks or quorums).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sets and `|s|`, `exists`/`forall`), and from M127: a witness assert for an `exists` goal, naming a
known `exists` with `:|`, and splitting a step relation with `if exists … { var … :| … }`.
*/
module M136Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shelf machine. A Shelf has items (a set of ints) and labels (a set of ints). Fits(b, k, lab):
  // item k is on the shelf and is above lab (two conjuncts, one per line, so an error can point at
  // the one that fails). Good(b): every label has some item that fits it, an exists inside a
  // forall, like the exercise's leader conjunct. Put(x) adds an item; Tag(lab, k) adds a label
  // that item k already fits. Neither step removes anything.
  datatype Shelf = Shelf(items: set<int>, labels: set<int>)

  ghost predicate Fits(b: Shelf, k: int, lab: int)
  {
    && k in b.items
    && k > lab
  }

  ghost predicate Good(b: Shelf)
  {
    forall lab :: lab in b.labels ==> exists k :: Fits(b, k, lab)
  }

  ghost predicate Put(b: Shelf, b': Shelf, x: int)
  {
    b' == b.(items := b.items + {x})
  }

  ghost predicate Tag(b: Shelf, b': Shelf, lab: int, k: int)
  {
    && Fits(b, k, lab)
    && b' == b.(labels := b.labels + {lab})
  }

  ghost predicate Step(b: Shelf, b': Shelf)
  {
    || (exists x: int :: Put(b, b', x))
    || (exists lab: int, k: int :: Tag(b, b', lab, k))
  }

  // A row of 4 seats, numbered 0 .. 3. CardMono is the guide's given lemma: a subset is no larger
  // than its superset. Read only its requires and ensures.
  type Seat = i: int | 0 <= i < 4

  lemma CardMono<T>(small: set<T>, big: set<T>)
    requires small <= big
    ensures |small| <= |big|
  {
    if small != {} {
      var x :| x in small;
      CardMono(small - {x}, big - {x});
    }
  }

  // A board where each of the 4 seats picks one colour (pick[x]: one colour per seat, like a
  // function). Backs(d, w, col): w is a block of at least 3 seats that all picked col. Backed(d):
  // every chosen colour has such a block, again an exists inside a forall.
  datatype Board = Board(pick: seq<int>, chosen: set<int>)

  ghost predicate Backs(d: Board, w: set<Seat>, col: int)
  {
    && |d.pick| == 4
    && |w| >= 3
    && (forall x :: x in w ==> d.pick[x] == col)
  }

  ghost predicate Backed(d: Board)
  {
    forall col :: col in d.chosen ==> exists w: set<Seat> :: Backs(d, w, col)
  }

  // ==== Part R ===============================================================================

  // R1 · `forall x | R(x) ensures exists k :: P'(x, k) { var k :| P(x, k); assert P'(x, k); }`
  // changes the CONTEXT: afterwards `forall x :: R(x) ==> exists k :: P'(x, k)` is known. Here
  // P is Fits at the old shelf b and P' is Fits at the new shelf b'. The same item still fits after
  // Put (items only grow), but the verifier does not move an exists from b to b' by itself: the
  // goal at b' needs the term Fits(b', k, lab), and only an assert at b' puts it in. The forall
  // statement does it for every label at once: prove it for one arbitrary lab, inside its body.
  lemma R1_carry(b: Shelf, b': Shelf, x: int)
    requires Good(b) && Put(b, b', x)
    ensures Good(b')
  {
    // ? assert Good(b');
    forall lab | lab in b.labels
      ensures exists k :: Fits(b', k, lab)
    {
      var k :| Fits(b, k, lab);
      // ? assert k in b'.items;
      assert Fits(b', k, lab);   // ◀ R1
    }
  }

  // R2 · `assert P'(t);` at the NEW state, with t a parameter of the step, changes the CONTEXT:
  // a step whose guard holds at the old state (Tag's Fits(b, k, lab)) gives a witness for the new
  // state, but only once the assert names the predicate at b'. The same fact at b is already
  // known (the probe) and does not help: the goal is about b'.
  lemma R2_new(b: Shelf, b': Shelf, lab: int, k: int)
    requires Tag(b, b', lab, k)
    ensures exists j :: Fits(b', j, lab)
  {
    // ? assert Fits(b, k, lab);
    assert Fits(b', k, lab);   // ◀ R2
  }

  // R3 · `CardMono(a + c, {0, 1, 2, 3});` changes the CONTEXT: |a + c| <= 4. The verifier never
  // counts the members of a set, so without the call it does not know that two sets of seats
  // have at most 4 members between them. With it, |a + c| + |a * c| == |a| + |c| (known with no
  // step) gives |a * c| >= 3 + 3 - 4: the two blocks share a seat. Call it on the UNION: bounds on
  // a and c separately say nothing about the overlap.
  lemma R3_overlap(a: set<Seat>, c: set<Seat>)
    requires |a| >= 3 && |c| >= 3
    ensures a * c != {}
  {
    // ? assert |a + c| <= 4;
    CardMono(a + c, {0, 1, 2, 3});   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Step keeps Good. Carry every old label's witness to b' with one forall statement
  // before any split (it works for both steps: neither removes an item). Only Tag adds a label, so
  // split on Tag alone and give the new label its witness at b' (R2).
  lemma W1_step(b: Shelf, b': Shelf)
    requires Good(b) && Step(b, b')
    ensures Good(b')
  {
    forall lab | lab in b.labels
      ensures exists k :: Fits(b', k, lab)
    {
      var k :| Fits(b, k, lab);
      assert Fits(b', k, lab);   // ◀ W1
    }
    if exists l: int, j: int :: Tag(b, b', l, j) {
      var l: int, j: int :| Tag(b, b', l, j);
      assert Fits(b', j, l);     // ◀ W1
    }
  }

  // W2 · R3 inside a forall statement: two chosen colours are the same. Take two colours, name a
  // block for each with :| (with the type), and bound the union of the blocks (R3). The verifier
  // then finds a shared seat, which picked both colours, by itself.
  lemma W2_one_colour(d: Board)
    requires Backed(d)
    ensures forall c1, c2 :: c1 in d.chosen && c2 in d.chosen ==> c1 == c2
  {
    forall c1, c2 | c1 in d.chosen && c2 in d.chosen
      ensures c1 == c2
    {
      var w1: set<Seat> :| Backs(d, w1, c1);
      var w2: set<Seat> :| Backs(d, w2, c2);
      CardMono(w1 + w2, {0, 1, 2, 3});   // ◀ W2
    }
  }
}
