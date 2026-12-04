/* Guide for M180 (CHERI capabilities cannot be forged).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M180_cheri_capability_provenance/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M180` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no capabilities, no machine).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences and slices,
ghost functions), and the left folds of M172.
*/
module M180Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Walk(x, s): start at level x and add the numbers of s one by one, FRONT to back; a level that
  // would go below 0 stays at 0. Like the exercise's Run, it is a left fold: it does s[0] first
  // and recurses on the rest s[1..], carrying the state (the level) forward.
  ghost function Walk(x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..])
  }

  // A command log for an int stack: Skip does nothing, Undo drops the top (nothing at the
  // bottom), Push(v) puts v on top. Replay(st, ops) runs ops on st front to back.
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

  // Pos(st): every value on the stack is positive. PosLog(ops): every Push in the log pushes a
  // positive value.
  ghost predicate Pos(st: seq<int>) {
    forall k :: 0 <= k < |st| ==> st[k] > 0
  }

  ghost predicate PosLog(ops: seq<Op>) {
    forall j :: 0 <= j < |ops| && ops[j].Push? ==> ops[j].v > 0
  }

  // ==== Part R ===============================================================================
  // Every lemma below that calls itself carries {:induction false}: Dafny's own induction is off,
  // so the hypothesis is exactly the recursive call written in the body.

  // R1 · `requires I(x)` on a lemma about ANY start state changes the CONTEXT: I(x) is known at
  // the start, for an arbitrary x, and every call (the recursive one included) must prove I at
  // its own argument. A fact about a fold from one fixed start (Walk(0, s) >= 0) is generalized
  // to every start that satisfies the invariant (x >= 0). Without the requires, the claim is
  // false at s = [] for x < 0.
  lemma {:induction false} R1_any_start(x: int, s: seq<int>)
    requires x >= 0             // ◀ R1
    ensures Walk(x, s) >= 0
    decreases |s|
  {
    if |s| > 0 {
      R1_any_start(if x + s[0] < 0 then 0 else x + s[0], s[1..]);
    }
  }

  // R2 · a recursive call at the NEXT STATE, `L(<state after s[0]>, s[1..]);`, changes the
  // CONTEXT: the induction hypothesis, the ensures for the rest of the fold from the state the
  // first item leads to. Walk(x, s) unfolds to exactly that term, so the hypothesis closes the
  // goal. The call's requires (the next state is still >= 0) is one step of the fold, which the
  // verifier checks by itself.
  lemma {:induction false} R2_next_state(x: int, s: seq<int>)
    requires x >= 0
    ensures Walk(x, s) >= 0
    decreases |s|
  {
    if |s| > 0 {
      // ? assert Walk(x, s) == Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..]);
      // ? assert (if x + s[0] < 0 then 0 else x + s[0]) >= 0;
      R2_next_state(if x + s[0] < 0 then 0 else x + s[0], s[1..]);   // ◀ R2
    }
  }

  // R3 · `decreases |ops|` changes the GOAL LIST: the termination goal at the recursive call is
  // "|ops| got smaller". With no decreases, the measure is the parameters in order, and the
  // state parameter st comes first: at the call it is Do(st, ops[0]), which a Push makes longer.
  lemma {:induction false} R3_measure(st: seq<int>, ops: seq<Op>)
    ensures |Replay(st, ops)| <= |st| + |ops|
    decreases |ops|             // ◀ R3
  {
    if |ops| > 0 {
      R3_measure(Do(st, ops[0]), ops[1..]);
    }
  }

  // R4 · calling the general lemma at the fixed start, `R1_any_start(0, s);`, changes the
  // CONTEXT: its ensures at x = 0 is exactly the fixed-start claim. Its requires at 0 is the
  // invariant at the start state, a goal at the call.
  lemma R4_from_zero(s: seq<int>)
    ensures Walk(0, s) >= 0
  {
    // ? assert Walk(0, s) >= 0;
    R1_any_start(0, s);         // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Replay keeps "every value is positive", from ANY positive stack, when
  // the log pushes only positive values.
  //   requires: the invariant at the start state (R1), here with a condition on the log;
  //   body: when ops is not empty, one call from the state after ops[0] (R2);
  //   measure: |ops|, since the stack argument comes first (R3).
  lemma {:induction false} W1_replay_pos(st: seq<int>, ops: seq<Op>)
    requires Pos(st) && PosLog(ops)                // ◀ W1
    ensures Pos(Replay(st, ops))
    decreases |ops|
  {
    if |ops| > 0 {
      // ? assert Pos(Do(st, ops[0]));
      // ? assert PosLog(ops[1..]);
      W1_replay_pos(Do(st, ops[0]), ops[1..]);     // ◀ W1
    }
  }

  // W2 · R4: the fixed start, the empty stack.
  lemma W2_from_empty(ops: seq<Op>)
    requires PosLog(ops)
    ensures Pos(Replay([], ops))
  {
    // ? assert Pos([]);
    W1_replay_pos([], ops);                        // ◀ W2
  }
}
