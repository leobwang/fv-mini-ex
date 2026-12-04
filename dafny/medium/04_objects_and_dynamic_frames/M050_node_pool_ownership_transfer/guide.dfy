/* Guide for M050 (Node pool: ownership transfer).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M050_node_pool_ownership_transfer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M050` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pool, no node, no free list).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sequences, sets and slices), M044/M045's dynamic-frames shape (a ghost footprint `Repr`,
an invariant that reads `this, Repr`, ghost updates) and a recursive lemma with a recursive call.
*/
module M050Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Box is a plain object with one field w. A SHELF owns some boxes: its ghost footprint Repr is
  // the shelf and the boxes it holds. Every entry has its own copy of the shelf class, so its errors
  // stay local. Members(s) is the set of boxes that appear in the sequence s.
  class Box {
    var w: int
  }

  ghost function Members(s: seq<Box>): set<Box>
  {
    set x | x in s
  }

  // ==== Part R ===============================================================================

  // R1 · `Repr := Repr - {o};` (an owned object leaves the footprint) changes the CONTEXT:
  // afterwards o !in Repr, so the owner gives up its claim and nothing it does later may touch o.
  // The verifier never updates a ghost field by itself: without the line, o is still owned. And a
  // Box is never the shelf: objects of different classes differ, with no step (the cast `as object`
  // is needed only to compare them, since a Shelf and a Box have no common type but object).
  class R1_Shelf {
    ghost var Repr: set<object>

    method Give(o: Box)
      requires o in Repr
      modifies this
      ensures o !in Repr && Repr == old(Repr) - {o}
    {
      Repr := Repr - {o};                  // ◀ R1
      // ? assert this as object != o;
    }
  }

  // R2 · `ensures fresh(o) || o in old(Repr)` (fresh or previously owned) on a method that hands
  // out an object changes the CONTEXT of its callers: the object is new, or it came out of the
  // owner's footprint. Either way it is none of the objects the caller holds that the owner did not
  // own. So two handouts differ (the first left Repr, so the second cannot be it), and a handout is
  // never a box the caller already had. Without it, "o !in Repr" alone allows handing back any
  // object at all.
  class R2_Shelf {
    ghost var Repr: set<object>

    method Hand() returns (o: Box)
      modifies this
      ensures o !in Repr && Repr == old(Repr) - {o}
      ensures fresh(o) || o in old(Repr)   // ◀ R2
    {
      o := new Box;
    }
  }

  method R2_client(t: R2_Shelf, x: Box)
    requires x !in t.Repr
    modifies t
  {
    var a := t.Hand();
    var b := t.Hand();
    assert a != b;
    // ? assert a != x;
  }

  // R3 · `requires forall i, j :: 0 <= i < |s| && 0 <= j < |s| && i != j ==> s[i] != s[j]`
  // (no element twice) changes the CONTEXT: the last element does not occur in the rest, so
  // dropping the last element of s removes exactly that element from Members(s). Without it, s
  // could hold the same box twice, and dropping one copy would leave it in the set.
  lemma R3_last(s: seq<Box>)
    requires |s| > 0
    requires forall i, j :: 0 <= i < |s| && 0 <= j < |s| && i != j ==> s[i] != s[j]  // ◀ R3
    ensures s[|s| - 1] !in s[..|s| - 1]
  {
    // ? assert Members(s[..|s| - 1]) == Members(s) - {s[|s| - 1]};
  }

  // R4 · `Repr := Repr + {o};` (an object the caller already had joins the footprint) changes the
  // CONTEXT: afterwards o is owned, Repr == old(Repr) + {o}. o is OLD (it existed before the call),
  // so the usual mutator promise fresh(Repr - old(Repr)) is false here: a method that takes
  // ownership cannot make it. The shelf writes only itself (modifies this), so the caller keeps
  // every fact about o's fields.
  class R4_Shelf {
    ghost var Repr: set<object>

    method Take(o: Box)
      requires this in Repr && o !in Repr
      modifies this
      ensures Repr == old(Repr) + {o}
    {
      Repr := Repr + {o};                  // ◀ R4
      // ? assert fresh(Repr - old(Repr));
    }
  }

  method R4_client(t: R4_Shelf, o: Box)
    requires t in t.Repr && o !in t.Repr
    modifies t, o
  {
    o.w := 5;
    t.Take(o);
    // ? assert o.w == 5;
  }

  // R5 · a lemma `|Members(s)| <= |s|` proved by induction on s changes the CONTEXT of every
  // caller: the size fact holds for any s. Inside the proof, the verifier knows |A + {x}| from |A|
  // only for a set written as A + {x}, and it never splits Members(s) that way by itself. So the
  // proof drops the last element: an `assert` that writes Members(s) as Members(prefix) + {last}
  // (set extensionality: checked member by member, with no further step), then the recursive call
  // on the prefix, which gives the size fact for Members(prefix).
  lemma R5_atMost(s: seq<Box>)
    ensures |Members(s)| <= |s|
  {
    if |s| > 0 {
      assert Members(s) == Members(s[..|s| - 1]) + {s[|s| - 1]};   // ◀ R5
      R5_atMost(s[..|s| - 1]);                                     // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5: with no element twice, the size of the set is the length of the sequence, here
  // on a sequence of ints. The same two steps as R5; the requires (R3) adds the fact that the last
  // element is new to the set, so the size goes up by exactly one at each step.
  ghost function IntsOf(s: seq<int>): set<int>
  {
    set x | x in s
  }

  lemma W1_count(s: seq<int>)
    requires forall i, j :: 0 <= i < |s| && 0 <= j < |s| && i != j ==> s[i] != s[j]
    ensures |IntsOf(s)| == |s|
  {
    if |s| > 0 {
      assert IntsOf(s) == IntsOf(s[..|s| - 1]) + {s[|s| - 1]};   // ◀ W1
      W1_count(s[..|s| - 1]);                                    // ◀ W1
    }
  }
}
