/* Guide for H079 (Sharded KV store refines a map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H079_sharded_kv_refines_map/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H079` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no hosts, no keys, no messages).
Assumed: M127 (witnesses for an `exists`, naming a known `exists` with `:|`, splitting a step
relation), M129 (`:|` in a function body, pinning lemmas), E108 (induction along a behavior), and
Dafny basics (lemmas, datatypes, sequences, sets and maps).
*/
module H079Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cloakroom: pegs[i] is the set of coat tags hanging on peg i. On(r, i, t): tag t hangs on
  // peg i. OnePeg(r): every tag hangs on at most one peg. PegOf(r, t) picks a peg that tag t
  // hangs on with :|, and is 99 when there is none: a total function with a choice inside, like
  // the exercise's ValueOf. Chart(r) maps each of the tags 0, 1, 2 to its peg: an abstraction
  // built as a map comprehension, like the exercise's Abs.
  datatype Room = Room(pegs: seq<set<int>>)

  const Tags: set<int> := {0, 1, 2}

  ghost predicate On(r: Room, i: nat, t: int)
  {
    i < |r.pegs| && t in r.pegs[i]
  }

  ghost predicate OnePeg(r: Room)
  {
    forall i: nat, j: nat, t :: On(r, i, t) && On(r, j, t) ==> i == j
  }

  ghost function PegOf(r: Room, t: int): nat
  {
    if exists i: nat :: On(r, i, t) then
      var i: nat :| On(r, i, t); i
    else 99
  }

  ghost function Chart(r: Room): map<int, nat>
  {
    map t | t in Tags :: PegOf(r, t)
  }

  // A ticket desk: issued lists the numbers handed out so far, next is the next number to hand
  // out. Issue hands out next and counts up.
  datatype Desk = Desk(issued: seq<int>, next: int)

  ghost predicate Issue(d: Desk, d': Desk)
  {
    d' == Desk(d.issued + [d.next], d.next + 1)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert On(r, i, t);` changes the CONTEXT. PegOf's body first asks whether
  // `exists i: nat :: On(r, i, t)`. The verifier never invents a witness: it tries only terms
  // already in the proof, and the requires mentions `t in r.pegs[i]`, not On. Mentioning On at
  // the peg you have answers the `exists`; then the :| picks some peg i' with On(r, i', t), and
  // OnePeg makes i' == i. Without OnePeg the pick may be another peg (R1_anyPeg).
  lemma R1_pin(r: Room, i: nat, t: int)
    requires OnePeg(r) && i < |r.pegs| && t in r.pegs[i]
    ensures PegOf(r, t) == i
  {
    // ? assert PegOf(r, t) == i;
    assert On(r, i, t);   // ◀ R1
  }

  lemma R1_anyPeg(r: Room, i: nat, t: int)
    requires i < |r.pegs| && t in r.pegs[i]
  {
    assert On(r, i, t);
    // ? assert On(r, PegOf(r, t), t);
    // ? assert i == PegOf(r, t);
  }

  // R2 · a frame lemma call `Same(r, r', t);` changes the CONTEXT: PegOf(r', t) == PegOf(r, t).
  // The two picks are made in two different states, and the verifier does not compare them by
  // itself. Same's requires list what pins both picks to one peg: OnePeg in both rooms, and
  // the same pegs hold t in both. The call makes the verifier prove those facts here, for this
  // t, and then gives the equation. Same's own body is empty.
  lemma Same(r: Room, r': Room, t: int)
    requires OnePeg(r) && OnePeg(r')
    requires forall i: nat :: On(r', i, t) <==> On(r, i, t)
    ensures PegOf(r', t) == PegOf(r, t)
  {
  }

  lemma R2_hang(r: Room, r': Room, t: int)
    requires OnePeg(r) && OnePeg(r') && |r.pegs| > 0
    requires r' == Room(r.pegs[0 := r.pegs[0] + {5}]) && t != 5
    ensures PegOf(r', t) == PegOf(r, t)
  {
    // ? assert PegOf(r', t) == PegOf(r, t);
    Same(r, r', t);   // ◀ R2
  }

  // R2, phrasing: Same's requires are written with On, the predicate PegOf's `exists` and :|
  // use. Here the same fact is written with On's body unfolded, and the empty body no longer
  // proves the equation: the verifier does not connect the unfolded quantifier to PegOf's
  // On(…) terms. Restating it with On (the step below) restores the proof. Write a frame
  // lemma's requires with the function's own predicates.
  lemma R2_unfolded(r: Room, r': Room, t: int)
    requires OnePeg(r) && OnePeg(r')
    requires forall i: nat :: (i < |r'.pegs| && t in r'.pegs[i]) <==> (i < |r.pegs| && t in r.pegs[i])
    ensures PegOf(r', t) == PegOf(r, t)
  {
    assert forall i: nat :: On(r', i, t) <==> On(r, i, t);   // ◀ R2
  }

  // R3 · `forall t | t in Tags ensures F(t) { L(t); }` changes the CONTEXT: F(t) for every t in
  // Tags, each proved by a lemma call at that t. Two map comprehensions over the same domain
  // are equal when their values agree at every key, and the verifier then concludes the map
  // equation by itself. Without the forall it has the equation to prove and no lemma at any key.
  lemma R3_chart(r: Room, r': Room)
    requires OnePeg(r) && OnePeg(r') && |r.pegs| > 0
    requires r' == Room(r.pegs[0 := r.pegs[0] + {5}])
    ensures Chart(r') == Chart(r)
  {
    forall t | t in Tags ensures PegOf(r', t) == PegOf(r, t) { Same(r, r', t); }   // ◀ R3
  }

  // R4 · a conjunct that keeps another one inductive changes the GOAL LIST of every step lemma:
  // the step must keep it too, and in return every step may assume it. Distinct numbers alone
  // are not kept by Issue: nothing says next was not handed out already. The bound below says
  // every issued number is less than next, so the new number is fresh. Comment the bound out
  // and the error points at the conjunct that is no longer kept: that is how to find the
  // conjunct an invariant is missing.
  ghost predicate DeskInv(d: Desk)
  {
    && (forall k :: 0 <= k < |d.issued| ==> d.issued[k] < d.next)   // ◀ R4
    && (forall k, k' :: 0 <= k < k' < |d.issued| ==> d.issued[k] != d.issued[k'])
  }

  lemma R4_issue(d: Desk, d': Desk)
    requires DeskInv(d) && Issue(d, d')
    ensures DeskInv(d')
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: moving coat c from peg i to peg j changes the chart at c only. A forall
  // over the tags (R3) with two cases: the moved tag is pinned at its new peg (R1, with R1_pin
  // as a lemma), every other tag keeps its peg (R2).
  lemma W1_move(r: Room, r': Room, c: int, i: nat, j: nat)
    requires OnePeg(r) && OnePeg(r') && c in Tags
    requires i < |r.pegs| && j < |r.pegs| && i != j && c in r.pegs[i]
    requires r' == Room(r.pegs[i := r.pegs[i] - {c}][j := r.pegs[j] + {c}])
    ensures Chart(r') == Chart(r)[c := j]
  {
    forall t | t in Tags ensures PegOf(r', t) == Chart(r)[c := j][t] {
      if t == c {
        R1_pin(r', j, c);   // ◀ W1
      } else {
        Same(r, r', t);     // ◀ W1
      }
    }
  }
}
