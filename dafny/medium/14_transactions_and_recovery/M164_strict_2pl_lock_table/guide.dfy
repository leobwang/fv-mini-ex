/* Guide for M164 (Strict 2PL lock table).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M164_strict_2pl_lock_table/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M164` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (desks and meeting rooms).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if` statements, datatypes, maps `m[x]`,
sets, `forall`/`exists` in specifications, ghost predicates).
*/
module M164Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An office. desk: map<nat, nat> gives desk[p], the desk of person p; a person with no desk is
  // not in the map. DeskOf reads it as a Maybe: Yes(d) or No. Private(desk) says no two people
  // share a desk: a forall over every pair of people, so it is ghost. room: map<nat, set<nat>>
  // gives room[r], the set of people in meeting room r (a room missing from the map is empty);
  // In(room, p, r) reads it.
  datatype Maybe = No | Yes(n: nat)

  function DeskOf(desk: map<nat, nat>, p: nat): Maybe {
    if p in desk then Yes(desk[p]) else No
  }

  ghost predicate Private(desk: map<nat, nat>) {
    forall p, q :: p != q && DeskOf(desk, p) != No ==> DeskOf(desk, q) != DeskOf(desk, p)
  }

  function In(room: map<nat, set<nat>>, p: nat, r: nat): bool {
    r in room && p in room[r]
  }

  // OnlyMe(room, r, p): everyone in room r is p. A forall over every person, so ghost.
  ghost predicate OnlyMe(room: map<nat, set<nat>>, r: nat, p: nat) {
    forall q :: In(room, q, r) ==> q == p
  }

  // ==== Part R ===============================================================================

  // R1 · `m[x := v]` on a map changes the CONTEXT: x is in the new map with value v, and every
  // other entry keeps its membership and value. Read through an observer such as In, that gives an
  // ensures "changed at (p, r), the same everywhere else" with no step. Reading m[x] adds the goal
  // x in m, so growing a set stored in a map starts from {} when the entry is absent.
  method R1_enter(room: map<nat, set<nat>>, p: nat, r: nat) returns (room': map<nat, set<nat>>)
    ensures forall q, s :: (In(room', q, s) == (In(room, q, s) || (q == p && s == r)))
  {
    room' := room[r := (if r in room then room[r] else {}) + {p}];
    // ? var bad := room[r] + {p};
    // ? assert In(room', p, r);
  }

  // R2 · `forall x, y | A(x, y) ensures B(x, y) { … }` (a forall statement) changes the CONTEXT:
  // its body proves B for one arbitrary pair x, y with A(x, y), and afterwards
  // `forall x, y :: A(x, y) ==> B(x, y)` is known. That is how a ghost predicate quantified over
  // every person (Private) is proved for a NEW map: the verifier does not prove it alone. In the
  // body, the step is the fact the old map gives at that pair.
  method R2_free(desk: map<nat, nat>, p: nat) returns (desk': map<nat, nat>)
    requires Private(desk)
    ensures Private(desk')
  {
    desk' := desk - {p};
    // ? assert Private(desk');
    forall a, b | a != b && DeskOf(desk', a) != No
      ensures DeskOf(desk', b) != DeskOf(desk', a)
    {
      assert DeskOf(desk, b) != DeskOf(desk, a);                    // ◀ R2
    }
  }

  // R3 · mentioning the terms a known forall needs changes the CONTEXT. A `forall p, q` fact (from
  // a requires such as Private(desk)) is used only at terms already in the proof, and here it
  // needs BOTH DeskOf(desk, p) and DeskOf(desk, q). An assert that names each one puts it in; with
  // only one of them the fact is not used.
  lemma R3_use(desk: map<nat, nat>, p: nat, q: nat)
    requires Private(desk)
    requires p != q && p in desk && q in desk
    ensures desk[p] != desk[q]
  {
    assert DeskOf(desk, p) == Yes(desk[p]);                         // ◀ R3
    assert DeskOf(desk, q) == Yes(desk[q]);                         // ◀ R3
  }

  // R4 · an assert at a known term (a witness) changes the CONTEXT. The goal !Private(desk) is
  // "some pair breaks the forall": an exists goal, and the verifier never invents the pair. It
  // tries only terms already in the proof. Asserting the broken instance at p, q supplies them.
  lemma R4_witness(desk: map<nat, nat>, p: nat, q: nat)
    requires p != q && p in desk && q in desk && desk[p] == desk[q]
    ensures !Private(desk)
  {
    assert DeskOf(desk, q) == DeskOf(desk, p);                      // ◀ R4
  }

  // R5 · `var w :| w in A;` (assign such that) changes the CONTEXT: for a set A known to be
  // non-empty it names one member w, and afterwards only `w in A` is known about it. That gives a
  // witness when no term names one (R4 had p and q). Here A is room[r] - {p}: w is in the room and
  // is not p, and asserting In(room, w, r) puts the broken instance of OnlyMe in.
  lemma R5_pick(room: map<nat, set<nat>>, r: nat, p: nat)
    requires r in room && room[r] - {p} != {}
    ensures !OnlyMe(room, r, p)
  {
    // ? assert exists w :: w in room[r] - {p};
    var w :| w in room[r] - {p};
    // ? assert w != p;
    assert In(room, w, r);                                          // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R5 + R2: compiled code that decides a ghost predicate, ok <==> OnlyMe(room, r, p).
  // The code tests a set it can compute (the others in the room). When it answers false, the
  // ensures is !OnlyMe: name a member of the others (R5). When it answers true, the ensures is
  // OnlyMe, a forall: prove it with a forall statement (R2), whose body says why q is p: q is not
  // among the others.
  method W1_only(room: map<nat, set<nat>>, r: nat, p: nat) returns (ok: bool)
    ensures ok <==> OnlyMe(room, r, p)
  {
    var others := if r in room then room[r] - {p} else {};
    if others != {} {
      var w :| w in others;
      assert In(room, w, r);                                        // ◀ W1
      return false;
    }
    forall q | In(room, q, r)
      ensures q == p
    {
      assert q !in others;                                          // ◀ W1
    }
    return true;
  }

  // W2 · R1 + R2 + R3: Private survives seating p at a free desk d. The forall statement (R2)
  // splits on whether the pair involves p. Away from p both people sit where they sat, so the old
  // fact at both of them is the step (R3). When one of them is p, the other was not at the free
  // desk d (the requires, at that person).
  method W2_sit(desk: map<nat, nat>, p: nat, d: nat) returns (desk': map<nat, nat>)
    requires Private(desk)
    requires forall q :: DeskOf(desk, q) != Yes(d)
    ensures Private(desk')
  {
    desk' := desk[p := d];
    forall a, b | a != b && DeskOf(desk', a) != No
      ensures DeskOf(desk', b) != DeskOf(desk', a)
    {
      if a != p && b != p {
        assert DeskOf(desk, b) != DeskOf(desk, a);                  // ◀ W2
      } else if a == p {
        assert DeskOf(desk, b) != Yes(d);                           // ◀ W2
      } else {
        assert DeskOf(desk, a) != Yes(d);                           // ◀ W2
      }
    }
  }
}
