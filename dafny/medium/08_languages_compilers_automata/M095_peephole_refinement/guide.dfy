/* Guide for M095 (Peephole optimization is a refinement, not an equivalence).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M095_peephole_refinement/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M095` runs every experiment and prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a bank balance, not a stack).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences
and slices).
*/
module M095Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Res<T> is a result that may fail: Fail, or Ok(val) with a value. (Declared here: the
  // checker runs Dafny without its standard library.)
  datatype Res<T> = Fail | Ok(val: T)

  // A bank account. Dep(k) deposits k; Wd(k) withdraws k and FAILS when the balance b is
  // below k. RunOps(ops, b) runs the operations in order from balance b: Fail if any fails,
  // otherwise Ok(final balance).
  datatype Op = Dep(k: int) | Wd(k: int)

  function Do(o: Op, b: int): Res<int>
  {
    match o
    case Dep(k) => Ok(b + k)
    case Wd(k) => if b < k then Fail else Ok(b - k)
  }

  function RunOps(ops: seq<Op>, b: int): Res<int>
    decreases |ops|
  {
    if ops == [] then Ok(b)
    else
      match Do(ops[0], b)
      case Fail => Fail
      case Ok(b1) => RunOps(ops[1..], b1)
  }

  // ==== Part R ===============================================================================

  // R1 · `.val` on a result known to be Ok, then a recursive call from that state, changes the
  // CONTEXT. From RunOps(ops, b) == Ok(r) the verifier knows the first operation did not fail
  // (the first probe), so `.val` names the balance after it with no extra goal, and RunOps on
  // the rest from there is Ok(r) (the second probe). The call on ops[1..] is the induction
  // hypothesis; nothing else supplies it under {:induction false} (the third probe sits before
  // it). The lemma: a run that succeeds still succeeds with d more money, ending d higher.
  lemma {:induction false} R1_More(ops: seq<Op>, b: int, d: int, r: int)
    requires d >= 0 && RunOps(ops, b) == Ok(r)
    ensures RunOps(ops, b + d) == Ok(r + d)
  {
    if ops != [] {
      // ? assert Do(ops[0], b).Ok?;
      var b1 := Do(ops[0], b).val;
      // ? assert RunOps(ops[1..], b1) == Ok(r);
      // ? assert RunOps(ops[1..], b1 + d) == Ok(r + d);
      R1_More(ops[1..], b1, d, r);   // ◀ R1
    }
  }

  // R2 · `decreases |s|` on a lemma changes the GOAL LIST: every recursive call must make |s|
  // smaller (instead of the default measure, the parameters in order). Here the first
  // parameter, the accumulator acc, GROWS in the call, so the default measure fails at the
  // call even though s shrinks. AccSum(acc, s) adds the elements of s to acc from the left;
  // Sum(s) is their plain sum.
  function Sum(s: seq<int>): int
  {
    if s == [] then 0 else s[0] + Sum(s[1..])
  }

  function AccSum(acc: int, s: seq<int>): int
    decreases |s|
  {
    if s == [] then acc else AccSum(acc + s[0], s[1..])
  }

  lemma {:induction false} R2_Acc(acc: int, s: seq<int>)
    ensures AccSum(acc, s) == acc + Sum(s)
    decreases |s|   // ◀ R2
  {
    if s != [] {
      R2_Acc(acc + s[0], s[1..]);
    }
  }

  // R3 · an `assert` of a middle state changes the CONTEXT: it lets a recursive function unfold
  // further than it does by itself. From a known term RunOps(ops, b), Dafny unfolds about two
  // levels. Three operations run before ops[3..] here, so the step states where the run is
  // after the first one; from there two more levels reach the goal.
  lemma R3_DepDepWd(ops: seq<Op>, b: int, r: int)
    requires |ops| >= 3 && ops[0].Dep? && ops[1].Dep? && ops[2] == Wd(1)
    requires RunOps(ops, b) == Ok(r)
    ensures RunOps(ops[3..], b + ops[0].k + ops[1].k - 1) == Ok(r)
  {
    // ? assert RunOps(ops[3..], b + ops[0].k + ops[1].k - 1) == Ok(r);
    assert RunOps(ops[1..], b + ops[0].k) == Ok(r);   // ◀ R3
  }

  // R4 · a sequence equation written on `.val` changes the GOAL: `F(..).val == t` between two
  // sequences is proved element by element (equal lengths, equal elements) with no step. The
  // same equation wrapped in a constructor, `F(..) == Ok(t)`, is compared as a whole and is not
  // proved (the probe, before the step). Once the `.val` form is known, the `Ok` form follows.
  // Swap2(s) swaps the top two values (the last two elements); it fails on fewer than two.
  function Swap2(s: seq<int>): Res<seq<int>>
  {
    if |s| < 2 then Fail else Ok(s[..|s| - 2] + [s[|s| - 1], s[|s| - 2]])
  }

  lemma R4_SwapTwice(s: seq<int>)
    requires |s| >= 2
    ensures Swap2(Swap2(s).val) == Ok(s)
  {
    // ? assert Swap2(Swap2(s).val) == Ok(s);
    assert Swap2(Swap2(s).val).val == s;   // ◀ R4
  }

  // R5 · a witness `assert P(t);` changes the CONTEXT for an `exists` goal: the verifier never
  // invents a witness, it only tries terms already in the proof. Asserting the body at concrete
  // values puts them there. The values must really be a witness: the probe tries a balance on
  // which the withdrawal succeeds, and its assert fails.
  lemma R5_SomeFail()
    ensures exists ops, b :: RunOps(ops, b) == Fail
  {
    // ? assert RunOps([Wd(1)], 5) == Fail;
    assert RunOps([Wd(1)], 0) == Fail;   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on a smart constructor that REFINES. Tidy(o, ops) puts o in front of ops and
  // rewrites two patterns: Dep(a); Dep(c) becomes Dep(a + c) (and Tidy tries again), and
  // Wd(k); Dep(k) disappears. The second one is not an equivalence: on a balance below k the
  // original fails, the tidied program does not. What holds is refinement: every run that
  // succeeds keeps its result. The lemma's requires says the original run is Ok, and that rules
  // out the failing case (the probe in the Wd branch). The recursive call passes Dep(a + c),
  // which is not smaller than o, so the lemma needs `decreases |ops|` (R2). The calls use no
  // middle-state assert: each run reaches the rest after two levels.
  function Tidy(o: Op, ops: seq<Op>): seq<Op>
    decreases |ops|
  {
    match o
    case Dep(a) => if |ops| >= 1 && ops[0].Dep? then Tidy(Dep(a + ops[0].k), ops[1..]) else [o] + ops
    case Wd(k) => if |ops| >= 1 && ops[0] == Dep(k) then ops[1..] else [o] + ops
  }

  lemma {:induction false} W1_TidyOk(o: Op, ops: seq<Op>, b: int, r: int)
    requires RunOps([o] + ops, b) == Ok(r)
    ensures RunOps(Tidy(o, ops), b) == Ok(r)
    decreases |ops|   // ◀ W1
  {
    match o
    case Dep(a) =>
      if |ops| >= 1 && ops[0].Dep? {
        W1_TidyOk(Dep(a + ops[0].k), ops[1..], b, r);   // ◀ W1
      }
    case Wd(k) =>
      if |ops| >= 1 && ops[0] == Dep(k) {
        // ? assert b >= k;
      }
  }
}
