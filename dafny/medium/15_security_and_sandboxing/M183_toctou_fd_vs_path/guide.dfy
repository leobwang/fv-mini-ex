/* Guide for M183 (TOCTOU: check the fd, not the path).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M183_toctou_fd_vs_path/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M183` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no files, no inodes, no fd).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences, maps,
ghost functions), and the run induction of M180.
*/
module M183Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Walk(x, s): start at level x and add the numbers of s one by one, FRONT to back; a level that
  // would go below 0 stays at 0. A left fold, like the exercise's Run.
  ghost function Walk(x: int, s: seq<int>): int
    decreases |s|
  {
    if |s| == 0 then x else Walk(if x + s[0] < 0 then 0 else x + s[0], s[1..])
  }

  // A till. price is the shelf's price board (item -> price), total the money taken, held the
  // price the cashier read when it scanned, armed whether a scan is waiting to be charged. Item
  // is the item being sold; like the exercise's Target, it has no given value.
  // Scan reads price[Item] and arms only when it is not negative. Charge takes the HELD price
  // (mode Held) or reads the board AGAIN (mode Reread). Reprice(k, p) is anybody changing the
  // board. Replay runs ops front to back.
  const Item: int

  datatype Till = Till(price: map<int, int>, total: int, held: int, armed: bool)

  datatype Op = Scan | Charge | Reprice(k: int, p: int)

  datatype Mode = Held | Reread

  ghost function Do(t: Till, o: Op, md: Mode): Till {
    match o
    case Scan =>
      if Item in t.price && t.price[Item] >= 0 then t.(held := t.price[Item], armed := true)
      else t.(armed := false)
    case Charge =>
      if !t.armed then t
      else if md == Held then t.(total := t.total + t.held, armed := false)
      else if Item in t.price then t.(total := t.total + t.price[Item], armed := false)
      else t.(armed := false)
    case Reprice(k, p) => t.(price := t.price[k := p])
  }

  ghost function Replay(t: Till, ops: seq<Op>, md: Mode): Till
    decreases |ops|
  {
    if |ops| == 0 then t else Replay(Do(t, ops[0], md), ops[1..], md)
  }

  // Opened: the till starts empty with nothing scanned. Good: no negative money taken.
  // TInv: Good, plus "a waiting scan holds a price that is not negative".
  ghost predicate Opened(t: Till) { t.total == 0 && !t.armed }

  ghost predicate Good(t: Till) { t.total >= 0 }

  ghost predicate TInv(t: Till) { Good(t) && (t.armed ==> t.held >= 0) }

  // ==== Part R ===============================================================================
  // Every lemma below that calls itself carries {:induction false}: Dafny's own induction is off,
  // so the hypothesis is exactly the recursive call written in the body.

  // R1 · a requires that is the INDUCTIVE invariant, not just the safety property, changes the
  // CONTEXT. Good(t) alone says nothing about held, so after it a Charge may add a negative
  // held: one step does not keep Good. Adding the fact about the waiting scan (TInv) gives a
  // predicate that one step keeps, and the verifier checks that by itself, case by case.
  // (In the exercise this requires is given to you: FdRun's frozen Inv.)
  lemma R1_good_alone(t: Till)
    requires Good(t)
  {
    // ? assert Good(Do(t, Charge, Held));
  }

  lemma R1_one_step(t: Till, o: Op)
    requires Good(t)
    requires t.armed ==> t.held >= 0       // ◀ R1
    ensures TInv(Do(t, o, Held))
  {
  }

  // R2 · induction on a schedule: a recursive call at the NEXT state,
  // `L(<state after s[0]>, s[1..]);`, changes the CONTEXT (the hypothesis for the rest of the
  // fold), and `decreases |s|` changes the GOAL LIST (the termination goal is "|s| got smaller";
  // the default measure starts with the state, which need not shrink). In the exercise the
  // measure and {:induction false} are given in FdRun's spec; the call is yours.
  lemma {:induction false} R2_run(x: int, s: seq<int>)
    requires x >= 0
    ensures Walk(x, s) >= 0
    decreases |s|                // ◀ R2
  {
    if |s| > 0 {
      R2_run(if x + s[0] < 0 then 0 else x + s[0], s[1..]);   // ◀ R2
    }
  }

  // R3 · calling the general lemma at the fixed start changes the CONTEXT: its ensures at that
  // start. Its requires there (the invariant holds at the start) is a goal at the call.
  lemma R3_from_start(s: seq<int>)
    ensures Walk(0, s) >= 0
  {
    R2_run(0, s);                // ◀ R3
  }

  // R4 · stepping-stone asserts through a fold on a CONCRETE list changes the CONTEXT. Replay
  // unfolds one op of a state whose map has the unknown key Item, but not two in a row. Name the
  // states the run passes through, then assert, from the last op back to the first, that Replay
  // from each state on the ops still to come equals the final state: each assert unfolds one op
  // and uses the assert before it.
  lemma R4_stepping_stones()
  {
    var t0 := Till(map[Item := 5], 0, 0, false);
    var t1 := t0.(price := map[Item := 7]);
    var t2 := t1.(held := 7, armed := true);
    // ? assert Replay(t0, [Reprice(Item, 7), Scan], Held) == t2;
    assert Replay(t1, [Scan], Held) == t2;                              // ◀ R4
    assert Replay(t0, [Reprice(Item, 7), Scan], Held) == t2;
  }

  // R5 · a WITNESS for an exists goal changes the CONTEXT: the verifier never invents one, it
  // tries only terms already in the proof. An assert about the term at concrete values puts it
  // in, and the exists follows.
  lemma R5_witness()
    ensures exists x: int, s: seq<int> :: x > 0 && Walk(x, s) == 0
  {
    assert Walk(3, [-5]) == 0;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the Held till never takes negative money, for ANY op sequence (any
  // repricing at any time) from an Opened till.
  //   the general lemma: requires the inductive invariant TInv (R1), one recursive call from the
  //   state after ops[0], and a measure on ops (R2);
  //   the fixed start: one call at t; Opened ==> TInv is its precondition (R3).
  lemma {:induction false} W1_run(t: Till, ops: seq<Op>)
    requires TInv(t)
    ensures Good(Replay(t, ops, Held))
    decreases |ops|
  {
    if |ops| > 0 {
      W1_run(Do(t, ops[0], Held), ops[1..]);    // ◀ W1
    }
  }

  lemma W1_from_open(t: Till, ops: seq<Op>)
    requires Opened(t)
    ensures Good(Replay(t, ops, Held))
  {
    W1_run(t, ops);                             // ◀ W1
  }

  // W2 · R4 + R5: the Reread till CAN take negative money. A price of 5 passes the scan, the
  // board changes to -9 between the scan and the charge, and the charge reads the board again.
  lemma W2_race()
    ensures exists t: Till, ops: seq<Op> :: Opened(t) && !Good(Replay(t, ops, Reread))
  {
    var t0 := Till(map[Item := 5], 0, 0, false);
    var t1 := t0.(held := 5, armed := true);
    var t2 := t1.(price := map[Item := -9]);
    var t3 := t2.(total := -9, armed := false);
    assert Replay(t2, [Charge], Reread) == t3;                                    // ◀ W2
    assert Replay(t1, [Reprice(Item, -9), Charge], Reread) == t3;                 // ◀ W2
    assert Replay(t0, [Scan, Reprice(Item, -9), Charge], Reread) == t3;           // ◀ W2
  }
}
