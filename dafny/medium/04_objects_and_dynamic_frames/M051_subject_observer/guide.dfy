/* Guide for M051 (Subject and observers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole statement shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M051_subject_observer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M051` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no subjects, no observers).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sequences, `for` loops with invariants), the field frame of one object (``modifies p`x``),
and M044/M045's dynamic-frames shape (a ghost set of objects that an invariant reads).
*/
module M051Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Lamp has a power rating and a switch. A PANEL (the R*_Panel classes) drives some lamps: it
  // lists them in a sequence `lamps`, keeps the same lamps as a ghost set, and its invariant Inv()
  // says something about every lamp in that set. The panel does NOT own its lamps: anyone holding
  // a lamp may write it. Every entry has its own copy of the panel, so its errors stay local.
  class Lamp {
    var watts: int
    var on: bool

    constructor ()
      ensures watts == 0 && !on
    {
      watts := 0;
      on := false;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · an invariant over a ghost set of objects, `reads this, Lit` with
  // `forall l :: l in Lit ==> P(l)`, changes the GOAL LIST of every method that grows the set:
  // after `Lit := Lit + {l};` the new member must satisfy P too, so its fields must be written as
  // well. The order does not matter: Inv() is checked only when Add returns, not between
  // statements. Writing a lamp that is not yet in Lit leaves Inv() as it was (Inv reads only this
  // and Lit), which the probe shows.
  class R1_Panel {
    var level: int
    ghost var Lit: set<Lamp>

    ghost predicate Inv()
      reads this, Lit
    {
      forall l :: l in Lit ==> l.on && l.watts == level
    }

    method Add(l: Lamp)
      requires Inv() && l !in Lit
      modifies this, l
      ensures Inv() && Lit == old(Lit) + {l}
    {
      l.watts := level;                    // ◀ R1
      l.on := true;                        // ◀ R1
      // ? assert Inv();
      Lit := Lit + {l};
    }
  }

  // R2 · `requires l !in Lit` (the written object is not a member) changes the CONTEXT: Inv()
  // reads only this and the members of Lit, so a write to l keeps Inv() exactly when l is not one
  // of them. Without it, l might be a member, and switching it off breaks Inv().
  class R2_Panel {
    var level: int
    ghost var Lit: set<Lamp>

    ghost predicate Inv()
      reads this, Lit
    {
      forall l :: l in Lit ==> l.on && l.watts == level
    }

    method Unplug(l: Lamp)
      requires Inv()
      requires l !in Lit                   // ◀ R2
      modifies l
      ensures Inv()
    {
      l.on := false;
      // ? l.watts := level + 1;
    }
  }

  // R3 · a sequence and a ghost set kept in step, `Wired == (set l | l in lamps)`, changes the
  // GOAL LIST of every method that appends: both fields must change, the sequence by `+ [l]` and
  // the set by `+ {l}`. The set comprehension `(set l | l in lamps)` is the set of the elements of
  // lamps. If l is not in Wired it is not in lamps either, so appending it keeps the elements
  // pairwise distinct with no step.
  class R3_Panel {
    var lamps: seq<Lamp>
    ghost var Wired: set<Lamp>

    ghost predicate Inv()
      reads this
    {
      Wired == (set l | l in lamps) &&
      (forall i, j :: 0 <= i < j < |lamps| ==> lamps[i] != lamps[j])
    }

    method Hook(l: Lamp)
      requires Inv() && l !in Wired
      modifies this
      ensures Inv() && Wired == old(Wired) + {l}
    {
      // ? assert l !in lamps;
      lamps := lamps + [l];                // ◀ R3
      Wired := Wired + {l};                // ◀ R3
    }
  }

  // R4 · `modifies Wired` on a LOOP changes the CONTEXT at the loop head. A loop with no
  // `modifies` clause may write everything the method may (here this and every lamp in Wired),
  // so at the loop head Dafny forgets every field of those objects: this.lamps and this.Wired
  // too, although the loop never assigns them. The loop's own `modifies Wired` says it writes
  // only the lamps, so every field of this keeps its value across the loop. (The local ls is a
  // copy of the sequence lamps; locals the loop does not assign are never forgotten.)
  class R4_Panel {
    var level: int
    var lamps: seq<Lamp>
    ghost var Wired: set<Lamp>

    ghost predicate Inv()
      reads this, Wired
    {
      Wired == (set l | l in lamps) &&
      (forall l :: l in Wired ==> l.watts == level)
    }

    method Dim(v: int)
      requires Inv()
      modifies this, Wired
      ensures Inv() && level == v
    {
      level := v;
      var ls := lamps;
      for i := 0 to |ls|
        modifies Wired                     // ◀ R4
        invariant forall k :: 0 <= k < i ==> ls[k].watts == v
      {
        // ? assert lamps == ls && level == v;
        ls[i].watts := v;
      }
    }
  }

  // R5 · an invariant for a field the loop may write but never does, here
  // `invariant forall l :: l in Wired ==> l.on`, changes the CONTEXT at the loop head. The loop's
  // frame is whole lamps (R4), so at the loop head Dafny forgets every field of every lamp in
  // Wired, the switch `on` included, although the loop writes only watts. The invariant carries
  // `on` across the loop.
  class R5_Panel {
    var level: int
    var lamps: seq<Lamp>
    ghost var Wired: set<Lamp>

    ghost predicate Inv()
      reads this, Wired
    {
      Wired == (set l | l in lamps) &&
      (forall l :: l in Wired ==> l.on && l.watts == level)
    }

    method Dim(v: int)
      requires Inv()
      modifies this, Wired
      ensures Inv() && level == v
    {
      level := v;
      for i := 0 to |lamps|
        modifies Wired
        invariant forall k :: 0 <= k < i ==> lamps[k].watts == v
        invariant forall l :: l in Wired ==> l.on          // ◀ R5
      {
        lamps[i].watts := v;
      }
    }
  }

  // R6 · a per-element update in a loop (each lamp's watts goes up by one) changes the GOAL LIST
  // of the loop: two invariants, one for the part already done (`== old(..) + 1`) and one for the
  // part not yet reached (`== old(..)`, untouched). `old(e)` in a loop invariant is the value of e
  // when the METHOD started. The untouched part stays untouched only if q[i] is none of the later
  // elements, so the elements must be pairwise distinct: with a duplicate, a lamp would be bumped
  // twice.
  method R6_bump(q: seq<Lamp>)
    requires forall i, j :: 0 <= i < j < |q| ==> q[i] != q[j]       // ◀ R6
    modifies q
    ensures forall k :: 0 <= k < |q| ==> q[k].watts == old(q[k].watts) + 1
  {
    for i := 0 to |q|
      invariant forall k :: 0 <= k < i ==> q[k].watts == old(q[k].watts) + 1
      invariant forall k :: i <= k < |q| ==> q[k].watts == old(q[k].watts)   // ◀ R6
    {
      q[i].watts := q[i].watts + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 from the caller's side: two panels, each with its own lamps, then interleaved
  // calls. q.Inv() survives p.Add(z) because z is not one of q's lamps (R2). Inv() alone says
  // nothing about any particular lamp: the caller learns WHICH lamps it covers from Add's ensures
  // `Lit == old(Lit) + {l}` (q.Lit is exactly {y}), and only then gets y.watts == 2 out of
  // q.Inv(). The panel does not own its lamps, so the caller has to keep them apart: adding x to
  // q as well (the probe) moves x to q's level, and p.Inv() is lost.
  class W1_Panel {
    var level: int
    ghost var Lit: set<Lamp>

    ghost predicate Inv()
      reads this, Lit
    {
      forall l :: l in Lit ==> l.on && l.watts == level
    }

    constructor (v: int)
      ensures Inv() && level == v && Lit == {}
    {
      level := v;
      Lit := {};
    }

    method Add(l: Lamp)
      requires Inv() && l !in Lit
      modifies this, l
      ensures Inv() && level == old(level)
      ensures Lit == old(Lit) + {l}        // ◀ W1
    {
      l.watts := level;
      l.on := true;
      Lit := Lit + {l};
    }
  }

  method W1_client()
  {
    var x := new Lamp();
    var y := new Lamp();
    var z := new Lamp();
    var p := new W1_Panel(1);
    var q := new W1_Panel(2);
    p.Add(x);
    q.Add(y);
    p.Add(z);
    assert q.Inv() && y.watts == 2;
    assert p.Inv() && x.watts == 1 && z.watts == 1;
    // ? q.Add(x); assert p.Inv();
  }
}
