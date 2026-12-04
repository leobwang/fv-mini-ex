/* Guide for H026 (Linked queue with a tail pointer and O(1) concat).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H026_linked_queue_tail_pointer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H026` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a linked stack, no queue, no
tail pointer, no concatenation).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sequences and slices) and M044/M045's dynamic-frames shape (a ghost footprint `Repr`, an
invariant that reads `this, Repr`, ghost updates, `fresh(Repr - old(Repr))`).
*/
module H026Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Bead holds an int w and a pointer nxt to the next bead (Bead? is "a Bead or null"). A
  // STRAND is a linked stack of beads: top is the first bead, or null when the strand is empty.
  // Its ghost fields are Beads (the beads in order, first one first), Ws (their values: what a
  // client reasons about) and Repr (the footprint); its invariant Inv() reads only this, Repr.
  // Every entry has its own copy of the strand class, so its errors stay local.
  class Bead {
    var w: int
    var nxt: Bead?

    constructor (x: int)
      ensures w == x && nxt == null
    {
      w := x;
      nxt := null;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost sequence of objects in an invariant changes the CONTEXT. A chain of objects is not
  // a value you can quantify over, but the ghost sequence Beads of its objects is: every fact about
  // the chain becomes a fact about Beads[i]. The footprint conjunct `Beads[i] in Repr` comes first,
  // because Inv() may read a bead's fields only if the bead is in its frame (`reads this, Repr`);
  // the probe NoFootprint shows the error without it. Then the values: bead i holds element i of Ws,
  // so code that reads top.w knows it read Ws[0].
  class R1_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&   // ◀ R1
      (if Beads == [] then top == null else top == Beads[0])
    }

    // ? ghost predicate NoFootprint() reads this { forall i :: 0 <= i < |Beads| ==> Beads[i].w == 0 }

    method Peek() returns (x: int)
      requires Inv() && |Ws| > 0
      ensures x == Ws[0]
    {
      // ? assert top != null;
      x := top.w;
    }
  }

  // R2 · a link conjunct `forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]`
  // changes the CONTEXT: following the pointer of bead i lands on bead i + 1. So after
  // `top := top.nxt` the new top is Beads[1], or null when there was one bead (the last bead's nxt
  // is null), and Beads[1..] describes the strand again.
  class R2_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]) &&   // ◀ R2
      (Beads != [] ==> Beads[|Beads| - 1].nxt == null) &&
      (if Beads == [] then top == null else top == Beads[0])
    }

    method Pop() returns (x: int)
      requires Inv() && |Ws| > 0
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures x == old(Ws)[0] && Ws == old(Ws)[1..]
    {
      x := top.w;
      // ? var y := top.nxt.w;
      top := top.nxt;
      Beads := Beads[1..];
      Ws := Ws[1..];
    }
  }

  // R3 · "the last bead's nxt is null" changes the CONTEXT: a bead that has a next bead is not the
  // last one, so writing the LAST bead's nxt breaks no other link. Dafny uses the link forall only
  // for terms of the shape s[i].nxt that occur in the proof. The ensures has none, so the assert
  // names s[k].nxt (it is s[k + 1], not null, while the last bead's nxt is null).
  lemma R3_last(s: seq<Bead>, k: int)
    requires 0 <= k < |s| - 1
    requires forall i :: 0 <= i < |s| - 1 ==> s[i].nxt == s[i + 1]
    requires s[|s| - 1].nxt == null   // ◀ R3
    ensures s[k] != s[|s| - 1]
  {
    // ? assert s[k].nxt != null;
    assert s[k].nxt == s[k + 1];      // ◀ R3
  }

  // R4 · `b := new Bead(x);` then `Repr := Repr + {b};` changes the CONTEXT. b is fresh: it is in no
  // footprint and is no bead of the strand, so writing b.nxt needs no `modifies` clause and changes
  // nothing the invariant says about the old beads. The footprint does not grow by itself: add b to
  // Repr, and then fresh(Repr - old(Repr)) holds (b is the only newcomer, and it is new).
  class R4_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]) &&
      (Beads != [] ==> Beads[|Beads| - 1].nxt == null) &&
      (if Beads == [] then top == null else top == Beads[0])
    }

    method Push(x: int)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Ws == [x] + old(Ws)
    {
      var b := new Bead(x);
      // ? assert b !in Repr;
      b.nxt := top;
      top := b;
      Beads := [b] + Beads;
      Ws := [x] + Ws;
      Repr := Repr + {b};             // ◀ R4
    }
  }

  // R5 · `requires a.Repr !! c.Repr` (A !! B: no common element) changes the CONTEXT: a write to an
  // object in a's footprint changes no object in c's footprint. c.Inv() reads only c and c.Repr, so
  // c.Inv() and c.Ws survive the write. Without it the two footprints may share a bead.
  class R5_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (if Beads == [] then top == null else top == Beads[0])
    }
  }

  method R5_poke(a: R5_Strand, c: R5_Strand)
    requires a.Inv() && c.Inv() && |a.Ws| > 0
    requires a.Repr !! c.Repr         // ◀ R5
    modifies a.Repr
    ensures c.Inv() && c.Ws == old(c.Ws)
  {
    // ? assert a.top !in c.Repr;
    a.top.w := 9;
  }

  // R6 · moving a footprint: `Repr := Repr + (o.Repr - {o});` and then `o.Repr := {o};` changes the
  // CONTEXT: this strand now owns every object o owned EXCEPT o itself, o owns only itself, and the
  // two footprints are disjoint again (`Repr !! o.Repr`). Taking o along breaks that (the probe), and
  // so does leaving o's old footprint in place (the step).
  class R6_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (if Beads == [] then top == null else top == Beads[0])
    }

    method Take(o: R6_Strand)
      requires Inv() && o.Inv() && Repr !! o.Repr && Ws == []
      modifies Repr, o.Repr
      ensures Inv() && o.Inv() && Repr !! o.Repr
      ensures Ws == old(o.Ws) && o.Ws == []
    {
      top := o.top;
      Beads := o.Beads;
      Ws := o.Ws;
      Repr := Repr + (o.Repr - {o});
      // ? Repr := Repr + o.Repr;
      o.top := null;
      o.Beads := [];
      o.Ws := [];
      o.Repr := {o};                  // ◀ R6
    }
  }

  // R7 · a recursive lemma with no decreases clause changes the CONTEXT: the call is the induction
  // hypothesis, here for k - 1 at i + 1. It also adds a GOAL: the recursion terminates. With no
  // decreases clause, Dafny guesses one from the parameters in order (the first one that changes
  // must shrink), so the shrinking nat k goes first. The probe R7_bad puts i first: i grows, and
  // Dafny reports "cannot prove termination; try supplying a decreases clause".
  lemma R7_up(k: nat, s: seq<Bead>, i: int)
    requires 0 <= i && i + k < |s|
    requires forall j :: 0 <= j < |s| - 1 ==> s[j].w <= s[j + 1].w
    ensures s[i].w <= s[i + k].w
  {
    if k > 0 {
      R7_up(k - 1, s, i + 1);         // ◀ R7
    }
  }

  // ? lemma R7_bad(s: seq<Bead>, i: int, k: nat) requires 0 <= i && i + k < |s| ensures true { if k > 0 { R7_bad(s, i + 1, k - 1); } }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: a strand with a constructor, Push and Pop, then a client with two strands.
  //   Push: a fresh bead in front, then the ghost updates of Beads, Ws and Repr (R4);
  //   Pop: read top.w (R1), follow top.nxt (R2), then drop the first element of Beads and Ws;
  //   the client: both strands come from the constructor, so their footprints are fresh and
  //   disjoint, and every Push and Pop keeps them so (fresh(Repr - old(Repr))).
  class W1_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]) &&
      (Beads != [] ==> Beads[|Beads| - 1].nxt == null) &&
      (if Beads == [] then top == null else top == Beads[0])
    }

    constructor ()
      ensures Inv() && fresh(Repr) && Ws == []
    {
      top := null;
      Beads := [];
      Ws := [];
      Repr := {this};
    }

    method Push(x: int)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Ws == [x] + old(Ws)
    {
      var b := new Bead(x);
      b.nxt := top;
      top := b;
      Beads := [b] + Beads;
      Ws := [x] + Ws;
      Repr := Repr + {b};
    }

    method Pop() returns (x: int)
      requires Inv() && |Ws| > 0
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures x == old(Ws)[0] && Ws == old(Ws)[1..]
    {
      x := top.w;
      top := top.nxt;
      Beads := Beads[1..];            // ◀ W1
      Ws := Ws[1..];
    }
  }

  method W1_client()
  {
    var t := new W1_Strand();
    var u := new W1_Strand();
    t.Push(7);
    u.Push(8);
    u.Push(9);
    var z := u.Pop();
    // ? assert z == 9 && t.Inv() && t.Ws == [7] && u.Inv() && u.Ws == [8];
  }

  // W2 · R6 in both directions: Swap gives each strand the other's chain. Each footprint is handed
  // over without its owner object, and each owner keeps itself. Handing over the whole sets (the
  // probe) gives each strand the other's owner object and not itself: the first invariant fails
  // (one error, on this in Repr).
  class W2_Strand {
    var top: Bead?
    ghost var Beads: seq<Bead>
    ghost var Ws: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i] in Repr) &&
      |Beads| == |Ws| &&
      (forall i :: 0 <= i < |Beads| ==> Beads[i].w == Ws[i]) &&
      (forall i :: 0 <= i < |Beads| - 1 ==> Beads[i].nxt == Beads[i + 1]) &&
      (Beads != [] ==> Beads[|Beads| - 1].nxt == null) &&
      (if Beads == [] then top == null else top == Beads[0])
    }

    method Swap(o: W2_Strand)
      requires Inv() && o.Inv() && Repr !! o.Repr
      modifies Repr, o.Repr
      ensures Inv() && o.Inv() && Repr !! o.Repr
      ensures Ws == old(o.Ws) && o.Ws == old(Ws)
    {
      top, o.top := o.top, top;
      Beads, o.Beads := o.Beads, Beads;
      Ws, o.Ws := o.Ws, Ws;
      Repr, o.Repr := {this} + (o.Repr - {o}), {o} + (Repr - {this});   // ◀ W2
      // ? Repr, o.Repr := o.Repr, Repr;
    }
  }
}
