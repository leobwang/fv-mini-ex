/* Guide for M210 (RC responder: in order, exactly once, one NAK per gap).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M210_rc_responder_epsn/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M210` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a game and a lift, not packets).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, `forall` and `exists`, datatypes).
*/
module M210Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A game. A player starts at level 0 and draws tokens one by one. A token equal to the current
  // level raises the level by one; any other token does nothing. GLevel(t) is the level after the
  // tokens of t. Like most recursive spec functions on sequences, it peels off the LAST token:
  // GLevel(t) is defined from GLevel(t[..|t| - 1]). It is ghost: code keeps its own counter.
  ghost function GLevel(t: seq<int>): nat
  {
    if |t| == 0 then 0
    else if t[|t| - 1] == GLevel(t[..|t| - 1]) then GLevel(t[..|t| - 1]) + 1
    else GLevel(t[..|t| - 1])
  }

  // A lift with a bell (R4, R5, W2). A command is true for "go up one floor" and false for "a
  // call button press". The bell writes the floor into log when it rings.

  // ==== Part R ===============================================================================

  // R1 · `assert t[..k + 1][..k] == t[..k];` changes the CONTEXT. GLevel(t[..k + 1]) is defined
  // from GLevel(t[..k + 1][..k]), and the verifier does not see by itself that this prefix of a
  // prefix is t[..k]. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards GLevel(t[..k + 1]) unfolds to a statement about GLevel(t[..k]).
  lemma R1_unfold(t: seq<int>, k: int)
    requires 0 <= k < |t|
    ensures GLevel(t[..k + 1]) == if t[k] == GLevel(t[..k]) then GLevel(t[..k]) + 1 else GLevel(t[..k])
  {
    // ? assert t[..k + 1][k] == t[k];
    assert t[..k + 1][..k] == t[..k];   // ◀ R1
  }

  // R2 · `assert t[..|t|] == t;` changes the CONTEXT. After a loop over t, an invariant about
  // GLevel(t[..i]) holds at i = |t|, so it talks about GLevel(t[..|t|]). The verifier knows the
  // two sequences have the same length, but GLevel(t[..|t|]) and GLevel(t) are different terms
  // to it until this extensionality step.
  lemma R2_whole(t: seq<int>, lv: nat)
    requires lv == GLevel(t[..|t|])
    ensures lv == GLevel(t)
  {
    // ? assert |t[..|t|]| == |t|;
    assert t[..|t|] == t;               // ◀ R2
  }

  // R3 · `invariant forall j :: 0 <= j < i ==> P(j, s[j])` on a sequence s that grows by
  // `s := s + [x]` changes the GOAL LIST: the invariant at i = |t| is the postcondition, and one
  // pass must keep it. Appending keeps every old element (`(s + [x])[j] == s[j]` for j < |s| is
  // known), so only the new entry j = i needs checking. Usually it is the postcondition with the
  // bound replaced by i, plus `|s| == i` so that s[j] is in range.
  method R3_grow(t: seq<int>) returns (big: seq<bool>)
    ensures |big| == |t|
    ensures forall j :: 0 <= j < |t| ==> (big[j] <==> t[j] > 10)
  {
    big := [];
    for i := 0 to |t|
      invariant |big| == i
      invariant forall j :: 0 <= j < i ==> (big[j] <==> t[j] > 10)   // ◀ R3
    {
      big := big + [t[i] > 10];
      // ? assert big[i] == (t[i] > 10);
    }
  }

  // R4 · `invariant flag <==> x in log` changes the GOAL LIST: a boolean that caches "x is
  // already in the log", so code tests the flag instead of searching the log. It survives an
  // append with no help, because `x in s + [y]` is known to mean `x in s || x == y`.
  method R4_flag(calls: seq<bool>, f: nat) returns (log: seq<nat>, rang: bool)
    ensures rang <==> f in log
  {
    log := [];
    rang := false;
    for i := 0 to |calls|
      invariant rang <==> f in log      // ◀ R4
    {
      if calls[i] && !rang {
        log := log + [f];
        rang := true;
      }
    }
  }

  // R5 · a bound invariant `forall k :: 0 <= k < |log| ==> log[k] <= f` changes the CONTEXT.
  // When the key f moves up (f := f + 1), the flag of R4 must become false: that is right only if
  // f + 1 is not in the log. The bound says every logged value is at most f, so f + 1 is not.
  method R5_bound(ups: seq<bool>) returns (log: seq<nat>, f: nat, rang: bool)
    ensures rang <==> f in log
  {
    log := [];
    f := 0;
    rang := false;
    for i := 0 to |ups|
      invariant forall k :: 0 <= k < |log| ==> log[k] <= f   // ◀ R5
      invariant rang <==> f in log
    {
      if ups[i] {
        // ? assert f + 1 !in log;
        f := f + 1;
        rang := false;
      } else if !rang {
        log := log + [f];
        rang := true;
      }
    }
  }

  // R6 · `x !in s` changes the CONTEXT for a pairwise-distinct fact. If the elements of s are
  // pairwise different and x is not among them, the elements of s + [x] are pairwise different:
  // the verifier checks the new pairs (j, |s|) from `x !in s` and the old pairs from s.
  lemma R6_distinct(s: seq<nat>, x: nat)
    requires forall j, k :: 0 <= j < k < |s| ==> s[j] != s[k]
    requires x !in s                    // ◀ R6
    ensures forall j, k :: 0 <= j < k < |s + [x]| ==> (s + [x])[j] != (s + [x])[k]
  {
  }

  // R7 · carrying an `exists` through an append changes the CONTEXT. An invariant
  // `forall j :: … ==> exists k :: … && s[k] == …` holds for the old s with some witness k. After
  // `s := s + [x]` the verifier tries only terms already in the proof as witnesses, and none of
  // them mentions the NEW s at an old witness. Two asserts supply the terms: the old entries are
  // unchanged (with a snapshot s0 of s from before the append), and the new last entry is x.
  method R7_marks(t: seq<int>) returns (marks: seq<int>)
    ensures |marks| == |t|
    ensures forall j :: 0 <= j < |t| && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j]
  {
    marks := [];
    for i := 0 to |t|
      invariant |marks| == i
      invariant forall j :: 0 <= j < i && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j]
    {
      var m := if t[i] > 0 then t[i] else 0;
      ghost var m0 := marks;
      marks := marks + [m];
      // ? assert forall j :: 0 <= j < i && t[j] > 0 ==> exists k :: 0 <= k <= j && marks[k] == t[j];
      assert forall k :: 0 <= k < i ==> marks[k] == m0[k];   // ◀ R7
      assert marks[i] == m;                                  // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: play the game with a counter lv, and record for every token whether it
  // raised the level.
  //   invariants: lv is the level of the prefix (R1 keeps it), and every recorded entry is right
  //   (R3); after the loop, R2 turns GLevel(t[..|t|]) into GLevel(t).
  method W1_record(t: seq<int>) returns (lv: nat, ups: seq<bool>)
    ensures lv == GLevel(t)
    ensures |ups| == |t|
    ensures forall j :: 0 <= j < |t| ==> (ups[j] <==> t[j] == GLevel(t[..j]))
  {
    lv := 0;
    ups := [];
    for i := 0 to |t|
      invariant lv == GLevel(t[..i])                                            // ◀ W1
      invariant |ups| == i
      invariant forall j :: 0 <= j < i ==> (ups[j] <==> t[j] == GLevel(t[..j]))  // ◀ W1
    {
      assert t[..i + 1][..i] == t[..i];                                         // ◀ W1
      ups := ups + [t[i] == lv];
      if t[i] == lv {
        lv := lv + 1;
      }
    }
    // ? assert lv == GLevel(t);
    assert t[..|t|] == t;                                                       // ◀ W1
  }

  // W2 · R4 + R5 + R6: the lift rings its bell at the first call on each floor, so no floor is
  // in the log twice, and after a call the current floor is in the log.
  //   invariants: the bound (R5), the flag (R4), the log is pairwise distinct (R6: a new entry
  //   is appended only when the flag says it is not in the log yet), and the last command.
  method W2_bell(cmds: seq<bool>) returns (log: seq<nat>, f: nat)
    ensures forall j, k :: 0 <= j < k < |log| ==> log[j] != log[k]
    ensures |cmds| > 0 && !cmds[|cmds| - 1] ==> f in log
  {
    log := [];
    f := 0;
    var rang := false;
    for i := 0 to |cmds|
      invariant forall k :: 0 <= k < |log| ==> log[k] <= f                // ◀ W2
      invariant rang <==> f in log                                        // ◀ W2
      invariant forall j, k :: 0 <= j < k < |log| ==> log[j] != log[k]    // ◀ W2
      invariant i > 0 && !cmds[i - 1] ==> f in log                        // ◀ W2
    {
      if cmds[i] {
        f := f + 1;
        rang := false;
      } else if !rang {
        // ? assert f !in log;
        log := log + [f];
        rang := true;
      }
    }
  }
}
