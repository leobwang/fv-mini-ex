/* Guide for M173 (A chroot jail is a virtual root).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M173_chroot_virtual_root/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M173` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no paths, no strings).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences, `+` and slices, datatypes
and `match`, ghost functions) and left folds such as M172's Walk and Replay.
*/
module M173Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Walk(x, s) (from M172): start at level x and add the numbers of s one by one, FRONT to back;
  // a level that would go below 0 stays at 0. It is a left fold: it does s[0] first and
  // recurses on s[1..], carrying the level so far.
  ghost function Walk(x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..])
  }

  // Above(b, x, s): the same walk with the floor at b instead of 0.
  ghost function Above(b: int, x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Above(b, if x + s[0] < b then b else x + s[0], s[1..])
  }

  // A command log for an int stack (from M172): Skip does nothing, Undo drops the top (nothing
  // at the bottom), Push(v) puts v on top. Replay(st, ops) runs ops on st front to back.
  datatype Op = Skip | Undo | Push(v: int)

  ghost function Do(st: seq<int>, o: Op): seq<int> {
    match o
    case Skip => st
    case Undo => if |st| == 0 then [] else st[..|st| - 1]
    case Push(v) => st + [v]
  }

  ghost function Replay(st: seq<int>, ops: seq<Op>): seq<int>
    decreases |ops|
  {
    if |ops| == 0 then st else Replay(Do(st, ops[0]), ops[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_nonneg(next, s[1..]);` changes the CONTEXT: it adds the
  // lemma's own ensures for the shorter sequence, the induction hypothesis. For a left fold the
  // first argument is the state AFTER one item (here the level after s[0]), because that is
  // where Walk(x, s) continues (one unfolding of Walk is known by itself). {:induction false}
  // turns off Dafny's automatic induction, so the call is the only hypothesis.
  lemma {:induction false} R1_nonneg(x: int, s: seq<int>)
    requires x >= 0
    ensures Walk(x, s) >= 0
    decreases |s|
  {
    if |s| > 0 {
      // ? assert Walk(x, s) == Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..]);
      R1_nonneg(if x + s[0] < 0 then 0 else x + s[0], s[1..]);   // ◀ R1
    }
  }

  // R2 · generalizing the start changes the GOAL: a lemma about a fold from ONE fixed start
  // (Walk(0, s)) is a corollary of a lemma for EVERY start (R1's x), called at that start. It
  // cannot recurse on itself: one item later the fold has moved off 0, so the same lemma on
  // s[1..] would speak about Walk(0, s[1..]), which is not where Walk(0, s) continues.
  lemma R2_fixed(s: seq<int>)
    ensures Walk(0, s) >= 0
  {
    R1_nonneg(0, s);   // ◀ R2
    if |s| > 0 {
      // ? assert Walk(0, s) == Walk(0, s[1..]);
      // ? assert Walk(0, s) == Walk(if s[0] < 0 then 0 else s[0], s[1..]);
    }
  }

  // R3 · a sequence-equality assert `assert Do(base + c, o) == base + Do(c, o);` changes the
  // CONTEXT. Two sequences built differently are equal to the verifier only when it compares
  // them element by element, and it does that only for an equality it is asked to prove. When
  // the equality is needed INSIDE another function's argument (Replay(…, ops) here), nothing
  // asks, so assert it on its own. One assert about a whole Op covers every constructor: a
  // command on base + c (c not empty) never touches base.
  lemma R3_mount(base: seq<int>, c: seq<int>, o: Op, ops: seq<Op>)
    requires |c| > 0
    ensures Replay(Do(base + c, o), ops) == Replay(base + Do(c, o), ops)
  {
    assert Do(base + c, o) == base + Do(c, o);   // ◀ R3
    // ? assert (base + c)[..|base + c| - 1] == base + c[..|c| - 1];
    // ? assert base <= base + c;
  }

  // R4 · `assert base + [] == base;` changes the CONTEXT. A lemma for base + c called at c = []
  // speaks about base + [], and the verifier does not identify that with base inside another
  // function's argument until the equality is asserted (R3's rule). Its length is known.
  lemma R4_empty(base: seq<int>, ops: seq<Op>)
    ensures Replay(base + [], ops) == Replay(base, ops)
  {
    // ? assert |base + []| == |base|;
    assert base + [] == base;   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Above(b, b, s) == b + Walk(0, s). The walk floored at b, started at b, is the
  // walk floored at 0 shifted up by b. Proved through a lemma for every start b + x:
  //   generalize the start (R2): from b + x, Above is b plus Walk from x;
  //   induction (R1): recurse on s[1..] with the level after one item;
  //   instantiate at x = 0 (b + 0 is b: arithmetic, nothing to assert).
  lemma {:induction false} W1_gen(b: int, x: int, s: seq<int>)
    ensures Above(b, b + x, s) == b + Walk(x, s)
    decreases |s|
  {
    if |s| > 0 {
      W1_gen(b, if x + s[0] < 0 then 0 else x + s[0], s[1..]);   // ◀ W1
    }
  }

  lemma W1_shift(b: int, s: seq<int>)
    ensures Above(b, b, s) == b + Walk(0, s)
  {
    W1_gen(b, 0, s);   // ◀ W1
    // ? assert b + 0 == b;
  }
}
