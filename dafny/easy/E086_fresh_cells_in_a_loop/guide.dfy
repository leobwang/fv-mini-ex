/* Guide for E086 (Fresh cells in a loop).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E086_fresh_cells_in_a_loop/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E086` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (boxes, not cells).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences),
and classes: a field, a constructor, `new C(args)` (E065).
*/
module E086Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Box: an object with one int field, `w`. Its constructor promises the new box holds x.
  class Box {
    var w: int

    constructor (x: int)
      ensures w == x
    {
      w := x;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `invariant forall k :: 0 <= k < |s| ==> fresh(s[k])` changes the GOAL LIST.
  // `fresh(o)` means "o was allocated after THIS METHOD started", not "in this pass of the loop":
  // so the box `a`, made before the loop, already satisfies it on entry, and a box made in any
  // earlier pass still does at the end. Facts about a sequence the loop changes are forgotten at
  // the loop head unless an invariant states them, so "every element is fresh" must be one.
  // Afterwards each element differs from every object the method was given (`t`'s elements).
  method R1_fresh(n: nat, t: seq<Box>) returns (s: seq<Box>)
    ensures forall k :: 0 <= k < |s| ==> fresh(s[k])
  {
    var a := new Box(0);
    s := [a];
    for i := 0 to n
      invariant forall k :: 0 <= k < |s| ==> fresh(s[k])   // ◀ R1
    {
      var b := new Box(i);
      // ? assert fresh(b);
      s := s + [b];
    }
    // ? assert |t| > 0 && |s| > 0 ==> t[0] != s[0];
  }

  // R2 · `var b := new C(args);` inside a loop, and the distinctness invariant
  // `forall k, l :: 0 <= k < l < |s| ==> s[k] != s[l]`, changes the CONTEXT and the GOAL LIST.
  // `new` gives an object that did not exist before the statement, so it differs from every
  // object already stored in s: the verifier knows that by itself, in every pass. But "the
  // elements of s are pairwise different" is a fact about s, which the loop changes, so it must be
  // an invariant. Values say nothing here: every box holds 1, and still no two are the same object.
  method R2_distinct(n: nat) returns (s: seq<Box>)
    ensures forall k, l :: 0 <= k < l < |s| ==> s[k] != s[l]
  {
    s := [];
    for i := 0 to n
      invariant forall k, l :: 0 <= k < l < |s| ==> s[k] != s[l]   // ◀ R2
    {
      var b := new Box(1);
      // ? assert forall k :: 0 <= k < |s| ==> b != s[k];
      s := [b] + s;
    }
    // ? assert |s| >= 2 ==> s[0] != s[1];
  }

  // R3 · a field invariant `forall k :: 0 <= k < |s| ==> s[k].w == 1` changes the GOAL LIST.
  // A loop whose body allocates or writes objects may change, as far as the verifier knows at the
  // loop head, every object allocated in this method, since the method may write those freely. So
  // the field values of the boxes made in earlier passes are forgotten (and so is `a.w`, set
  // before the loop) unless an invariant restates them.
  method R3_field(n: nat) returns (s: seq<Box>)
    ensures forall k :: 0 <= k < |s| ==> s[k].w == 1
  {
    var a := new Box(5);
    s := [];
    for i := 0 to n
      invariant forall k :: 0 <= k < |s| ==> s[k].w == 1   // ◀ R3
    {
      // ? assert a.w == 5;
      var b := new Box(1);
      s := s + [b];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: make n boxes in one loop, then number them in a second loop, box k
  // getting w == k. The second loop may write s[i] with no `modifies` clause because s[i] is fresh
  // (R1): a method may always write objects it allocated. Writing s[i] keeps the numbers already
  // written, s[k].w == k for k < i, only because s[i] is a different object from each s[k] (R2):
  // if it were the same box, its w would now be i. The second loop's invariant is R3's.
  method W1_number(n: nat) returns (s: seq<Box>)
    ensures |s| == n
    ensures forall k :: 0 <= k < n ==> s[k].w == k
  {
    s := [];
    for i := 0 to n
      invariant |s| == i
      invariant forall k :: 0 <= k < i ==> fresh(s[k])
      invariant forall k, l :: 0 <= k < l < i ==> s[k] != s[l]   // ◀ W1
    {
      var b := new Box(0);
      s := s + [b];
    }
    for i := 0 to n
      invariant forall k :: 0 <= k < i ==> s[k].w == k   // ◀ W1
    {
      // ? assert fresh(s[i]);
      s[i].w := i;
    }
  }
}
