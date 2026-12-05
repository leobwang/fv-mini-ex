/* Guide for M213 (Spinlock from one-sided CAS).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M213_cas_spinlock_one_sided/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M213` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a meeting room, not a lock word).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, `match`, datatype update
`d.(f := v)`, sequences, `exists` and `forall`).
*/
module M213Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A meeting room for three people (Person = 0, 1, 2). board is the sign on the door: 0 when
  // the room is free, p + 1 when person p is inside. at[p] says where p is. A Move is
  // Enter(p) (only into a free room) or Leave(p) (only by someone inside). Like the exercise's
  // Step, every Move constructor has the same field p: the person who moves.
  const P := 3
  type Person = p: int | 0 <= p < P

  datatype Spot = Out | In
  datatype Room = Room(board: int, at: seq<Spot>)
  datatype Move = Enter(p: Person) | Leave(p: Person)

  ghost predicate RWF(r: Room)
  {
    |r.at| == P
  }

  ghost predicate RNextStep(r: Room, r': Room, m: Move)
  {
    && RWF(r)
    && match m
       case Enter(p) => r.board == 0 && r.at[p] == Out && r' == Room(p + 1, r.at[p := In])
       case Leave(p) => r.at[p] == In && r' == Room(0, r.at[p := Out])
  }

  ghost predicate RNext(r: Room, r': Room)
  {
    exists m :: RNextStep(r, r', m)
  }

  ghost predicate Inside(r: Room, p: Person)
    requires RWF(r)
  {
    r.at[p] == In
  }

  // the sign names exactly the person inside
  ghost predicate RInv(r: Room)
  {
    && RWF(r)
    && (forall p: Person :: Inside(r, p) <==> r.board == p + 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a `forall` statement with `ensures` changes the GOAL. To prove `forall q :: Q(q)`,
  // prove Q(q) for an arbitrary q in the body; afterwards the whole forall is known. The body
  // can add facts about that one q (here R2's mention). Without the statement there is no q to
  // name, and nothing to mention.
  lemma R1_forall(r: Room, r': Room, x: Person)
    requires RInv(r) && RNextStep(r, r', Enter(x))
    ensures forall q: Person :: q != x ==> !Inside(r', q)
  {
    // ? assert x != 0 ==> !Inside(r', 0);
    forall q: Person | q != x ensures !Inside(r', q) { assert Inside(r, q) <==> r.board == q + 1; }   // ◀ R1
  }

  // R2 · mentioning a term changes the CONTEXT. The forall in RInv(r) has the trigger
  // Inside(r, _): it is used only at terms Inside(r, q) already in the proof. A goal about the
  // NEW room mentions only Inside(r', q). Asserting the old instance at q puts Inside(r, q) in,
  // and the fact fires at q. (Here: the room was free, so q was not inside, and Enter(x) moved
  // only x.) Any assert that contains the term is a mention: the probe below passes for that
  // reason, and would do as the step.
  lemma R2_mention(r: Room, r': Room, x: Person, q: Person)
    requires RInv(r) && RNextStep(r, r', Enter(x)) && q != x
    ensures !Inside(r', q)
  {
    // ? assert !Inside(r, q);
    assert Inside(r, q) <==> r.board == q + 1;   // ◀ R2
  }

  // R3 · `m :| RNextStep(r, r', m);` changes the CONTEXT. RNext(r, r') only says SOME move
  // leads from r to r'. The such-that statement picks one and names it; afterwards
  // RNextStep(r, r', m) is known, so its match unfolds at that m. m.p needs no case split and no
  // guard, because every constructor has the field p. (m is declared first, as Enter(0), only so
  // the file still resolves with the step commented out; usually you write `var m :| …;`.)
  lemma R3_name_move(r: Room, r': Room)
    requires RNext(r, r')
    ensures exists p: Person :: r'.at[p] != r.at[p]
  {
    var m: Move := Enter(0);
    m :| RNextStep(r, r', m);              // ◀ R3
    // ? assert 0 <= m.p < P;
    assert r'.at[m.p] != r.at[m.p];
  }

  // R4 · mentioning the instance at the ACTOR changes the CONTEXT too. Leave(x) resets the
  // board, and whether another person q was inside depends on what the board said before. That
  // is in the old instance at x (x was inside, so the board was x + 1), not in the one at q. So
  // a step that changes a shared field needs the actor's old instance as well.
  lemma R4_actor(r: Room, r': Room, x: Person, q: Person)
    requires RInv(r) && RNextStep(r, r', Leave(x)) && q != x
    ensures !Inside(r', q)
  {
    assert Inside(r, q) <==> r.board == q + 1;
    // ? assert r.board == x + 1;
    assert Inside(r, x) <==> r.board == x + 1;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 over two people: RInv gives "at most one person inside", stated with at[..]
  // rather than Inside, so the mention is needed at both people.
  lemma W1_one_inside(r: Room)
    requires RInv(r)
    ensures forall p: Person, q: Person :: r.at[p] == In && r.at[q] == In ==> p == q
  {
    forall p: Person, q: Person | r.at[p] == In && r.at[q] == In
      ensures p == q
    {
      // ? assert r.board == p + 1;
      assert Inside(r, p) && Inside(r, q);                   // ◀ W1
    }
  }

  // W2 · R3 + R4 + R1 + R2: every move keeps RInv. Name the move (R3); mention the actor's old
  // instance (R4); then one forall statement over q for the forall of RInv(r') (R1), whose body
  // mentions the old instance at q (R2). No case split on the move: the verifier unfolds the
  // match of RNextStep by itself.
  lemma W2_step(r: Room, r': Room)
    requires RInv(r) && RNext(r, r')
    ensures RInv(r')
  {
    var m :| RNextStep(r, r', m);
    assert Inside(r, m.p) <==> r.board == m.p + 1;           // ◀ W2
    forall q: Person
      ensures Inside(r', q) <==> r'.board == q + 1
    {
      assert Inside(r, q) <==> r.board == q + 1;             // ◀ W2
    }
  }
}
