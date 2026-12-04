/* Guide for M178 (Stack-map bytecode checker).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M178_stack_map_checker/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M178` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no instructions, no frames).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences,
datatypes and `match`, ghost predicates).
*/
module M178Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A command log for an int stack, as in M172: Skip does nothing, Undo drops the top, Push(v)
  // puts v on top. Do(o, h) is the height after o runs at height h (Undo at 0 stays at 0).
  datatype Op = Skip | Undo | Push(v: int)

  function Do(o: Op, h: int): int
  {
    match o
    case Skip    => h
    case Undo    => if h > 0 then h - 1 else 0
    case Push(_) => h + 1
  }

  // Height(ops, k): the height just before ops[k], starting from 0. Each one is computed from
  // the one before (a recursion on k), and it is ghost: code may not call it.
  ghost function Height(ops: seq<Op>, k: int): int
    requires 0 <= k <= |ops|
    decreases k
  {
    if k == 0 then 0 else Do(ops[k - 1], Height(ops, k - 1))
  }

  // Heights(ops): the table of them, one entry per op.
  ghost function Heights(ops: seq<Op>): seq<int>
  {
    seq(|ops|, k requires 0 <= k < |ops| => Height(ops, k))
  }

  // h is a claimed height table for the log: h[k] is the stack height just before ops[k] runs.
  // Fits(ops, h, k) checks op k against it, using only the table: the claimed height is not
  // negative, Undo needs a nonempty stack, and the next entry claims the height op k leaves (the
  // last op may leave any height). It is a compiled predicate WITH A PRECONDITION: code may call
  // it, but only where |h| == |ops| and 0 <= k < |ops| are known.
  predicate Fits(ops: seq<Op>, h: seq<int>, k: int)
    requires |h| == |ops| && 0 <= k < |ops|
  {
    var after := match ops[k] case Skip => h[k] case Undo => h[k] - 1 case Push(_) => h[k] + 1;
    h[k] >= 0 && (ops[k].Undo? ==> h[k] > 0) && (k + 1 == |h| || h[k + 1] == after)
  }

  // AllFit(ops, h): one table entry per op, and every op fits. A ghost predicate: specs,
  // invariants and asserts may use it, code may not.
  ghost predicate AllFit(ops: seq<Op>, h: seq<int>)
  {
    |h| == |ops| && forall k :: 0 <= k < |ops| ==> Fits(ops, h, k)
  }

  // ==== Part R ===============================================================================

  // R1 · a test before a call `if |h| != |ops| || |ops| == 0 { return false; }` changes the GOAL
  // of the call: calling a function that has a `requires` makes the verifier prove that requires
  // right there, from what it knows at that point. After the test failed (and the method did not
  // return), |h| == |ops| and |ops| > 0 are known, so Fits(ops, h, 0) may be called. Before the
  // test they are not: order matters.
  method R1_first(ops: seq<Op>, h: seq<int>) returns (b: bool)
    ensures b ==> |ops| > 0 && |h| == |ops| && Fits(ops, h, 0)
  {
    // ? b := Fits(ops, h, 0);
    if |h| != |ops| || |ops| == 0 { return false; }   // ◀ R1
    // ? assert 0 < |h|;
    b := Fits(ops, h, 0);
  }

  // R2 · an "every item checked so far passed" invariant
  // `invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)` changes the GOAL LIST. It holds at
  // i = 0 (nothing checked), one pass keeps it because the body returns whenever item i fails,
  // and at i = |ops| it is the "every item passes" half of AllFit. Without it the loop forgets
  // every test it made.
  method R2_all(ops: seq<Op>, h: seq<int>) returns (ok: bool)
    requires |h| == |ops|
    ensures ok ==> AllFit(ops, h)
  {
    for i := 0 to |ops|
      invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)   // ◀ R2
    {
      // ? assert Fits(ops, h, i);
      if !Fits(ops, h, i) { return false; }
    }
    // ? assert AllFit(ops, h);
    ok := true;
  }

  // R3 · a `return` inside a loop changes the GOAL LIST. At the return the postconditions are
  // proved right there, from what is known at the current i and the test that just failed; the
  // invariant need not be kept on that path. On the paths that go on, item i passed, so the
  // invariant holds for i + 1. The failed call is also the witness the verifier needs to see
  // that the ghost "all pass" predicate is false.
  method R3_reject(ops: seq<Op>, h: seq<int>) returns (ok: bool)
    requires |h| == |ops|
    ensures !ok ==> !AllFit(ops, h)
  {
    for i := 0 to |ops|
      invariant forall j :: 0 <= j < i ==> Fits(ops, h, j)
    {
      if !Fits(ops, h, i) {
        // ? assert !AllFit(ops, h);
        return false;   // ◀ R3
      }
    }
    ok := true;
  }

  // R4 · building a table to match a ghost recursion, with two invariants
  // `invariant |hs| == i` and `invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)`,
  // changes the GOAL LIST. The length invariant is what lets the body read the previous entry
  // hs[i - 1] (and the other invariant mention hs[j]). The second says every entry so far is
  // the ghost function's. The body computes the new entry the way Height does, but from the
  // previous entry it BUILT (Height is ghost, so code may not call it); the second invariant
  // says that entry is Height's, and one unfolding of Height closes the step.
  method R4_table(ops: seq<Op>) returns (hs: seq<int>)
    ensures |hs| == |ops|
    ensures forall k :: 0 <= k < |ops| ==> hs[k] == Height(ops, k)
  {
    hs := [];
    for i := 0 to |ops|
      invariant |hs| == i   // ◀ R4
      invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)   // ◀ R4
    {
      // ? assert i > 0 ==> hs[i - 1] == Height(ops, i - 1);
      var h := if i == 0 then 0 else Do(ops[i - 1], hs[i - 1]);
      hs := hs + [h];
    }
    // ? assert hs == Heights(ops);
  }

  // R5 · a sequence equality `assert hs == Heights(ops);` changes the CONTEXT. Equal length and
  // equal entries are facts about the entries; they do not make hs and Heights(ops) one term.
  // The code's failed call is about hs, but the ghost AllFit(ops, Heights(ops)) is a forall
  // over Fits(ops, Heights(ops), k), and the verifier never invents the k that breaks it: it
  // needs that term itself. The assert compares the two entry by entry (it is provable), and
  // afterwards they are one term, so every fact about hs, the failed call included, is a fact
  // about Heights(ops). (Asserting the witness Fits term directly also works: the second probe.)
  method R5_same(ops: seq<Op>, hs: seq<int>, i: int)
    requires |hs| == |ops| && forall k :: 0 <= k < |ops| ==> hs[k] == Height(ops, k)
    requires 0 <= i < |ops| && !Fits(ops, hs, i)
    ensures !AllFit(ops, Heights(ops))
  {
    // ? assert hs[i] == Heights(ops)[i];
    // ? assert !Fits(ops, Heights(ops), i);
    assert hs == Heights(ops);   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5: build the height table from the log, then reject when op k does not fit it.
  //   the loop: the two R4 invariants, the new entry from the previous one built (R4);
  //   after the loop: the R5 equality, so the failed call on hs is a fact about Heights(ops).
  method W1_one(ops: seq<Op>, k: int) returns (ok: bool)
    requires 0 <= k < |ops|
    ensures !ok ==> !AllFit(ops, Heights(ops))
  {
    var hs := [];
    for i := 0 to |ops|
      invariant |hs| == i   // ◀ W1
      invariant forall j :: 0 <= j < i ==> hs[j] == Height(ops, j)   // ◀ W1
    {
      hs := hs + [if i == 0 then 0 else Do(ops[i - 1], hs[i - 1])];
    }
    assert hs == Heights(ops);   // ◀ W1
    ok := Fits(ops, hs, k);
  }
}
