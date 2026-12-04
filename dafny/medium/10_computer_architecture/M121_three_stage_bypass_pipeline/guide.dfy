/* Guide for M121 (Three-stage pipeline with a bypass).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. Some steps are the first line of a two-line expression
    (`if … then … else` over two lines): commenting it out leaves the second line, a simpler
    function that still type-checks, and the lemmas that use it show what goes wrong.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M121_three_stage_bypass_pipeline/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M121` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined on a two-stage machine with ONE register (a serial shift-and-add unit),
  not on the exercise's pipeline: no register numbers, no x0, no fetch latch.
Assumed: Dafny basics (functions, lemmas, datatypes, `match`), E105 (Rd, Wr, x0, and a frozen
lemma with an empty body as a test of the functions it mentions: WrSpec, E105's W1).
*/
module M121Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Option<A>: a latch that is empty (None, a bubble) or holds one value (Some(v)).
  datatype Option<A> = None | Some(v: A)

  // The spec machine: a serial number reader. Digits ds arrive most significant first; each step
  // shifts the value left and adds the next digit, val := 2 * val + ds[i]. At i >= |ds| it halts
  // (changes nothing), like the exercise's IStep at the end of the program.
  datatype Num = Num(i: nat, val: int)

  function NStep(ds: seq<int>, s: Num): Num {
    if s.i < |ds| then Num(s.i + 1, 2 * s.val + ds[s.i]) else s
  }

  // n steps, peeling off the FIRST step: step once, then run n - 1 more. (The exercise's runs
  // peel off the last step instead: n - 1 steps, then one more.)
  function NRun(ds: seq<int>, s: Num, n: nat): Num
    decreases n                                         // ◀ R4
  {
    if n == 0 then s else NRun(ds, NStep(ds, s), n - 1)
  }

  // The same reader in two stages. acc is the register; the latch w holds the value EX computed
  // last cycle, which WB writes into acc this cycle. One cycle, SStep, works on the OLD m:
  //   WB: acc gets w's value, if any (Landed);
  //   EX: reads the register through Src and puts 2 * Src(m) + ds[i] into w.
  datatype Ser = Ser(i: nat, acc: int, w: Option<int>)

  // The register after this cycle's write-back.
  function Landed(m: Ser): int {
    match m.w
    case None => m.acc
    case Some(v) => v
  }

  // The bypass: the value EX reads. acc is one cycle behind while w is full.
  function Src(m: Ser): int {
    if m.w.Some? then m.w.v else                        // ◀ W1
    m.acc
  }

  function SStep(ds: seq<int>, m: Ser): Ser {
    if m.i < |ds| then Ser(m.i + 1, Landed(m), Some(2 * Src(m) + ds[m.i]))
    else Ser(m.i, Landed(m), None)
  }

  function SRun(ds: seq<int>, m: Ser, n: nat): Ser
    decreases n
  {
    if n == 0 then m else SRun(ds, SStep(ds, m), n - 1)
  }

  // Burch-Dill abstraction: the spec state this machine state stands for. Finish what is in
  // flight (the write in w), then read off i and the value.
  function Abs(m: Ser): Num {
    if m.w.Some? then Num(m.i, m.w.v) else              // ◀ W1
    Num(m.i, m.acc)
  }

  // A bypass that forgets the latch (wrong on purpose, for R2).
  function Stale(m: Ser): int { m.acc }

  // Pow2(n) = 2^n, with the LAST factor outermost (for R3).
  function Pow2(n: nat): int { if n == 0 then 1 else 2 * Pow2(n - 1) }

  // ==== Part R ===============================================================================

  // R1 · `if o.Some? then o.v else e` and `match o { case None => … case Some(v) => … }` read a
  // latch, and they change the CONTEXT: in the then-branch (or the Some arm) the verifier knows o
  // is a Some, so o.v is allowed there and nowhere else. A function over a latch unfolds to one
  // arm once the verifier knows which constructor the latch is; the requires below tells it.
  lemma R1_latch(m: Ser, k: int)
    requires m.w == Some(k)                             // ◀ R1
    ensures Src(m) == k && Landed(m) == k
  {
    // ? assert m.w.v == k;
  }

  // R2 · a `requires` that narrows a test changes the CONTEXT: the empty-bodied lemma now checks
  // one case only. A test lemma such as the exercise's Commute reports one error for all cases;
  // copy it under a new name, add a requires that picks a case, and the copy tells you whether
  // that case is right. Here: the stale read agrees with the bypass exactly when w is empty.
  lemma R2_one_case(m: Ser)
    requires m.w.None?                                  // ◀ R2
    ensures Stale(m) == Src(m)
  {}

  // R3 · a recursive call in a `{:induction false}` lemma changes the CONTEXT: it is the
  // induction hypothesis, the lemma's own ensures for a smaller argument. Pow2(n) unfolds to
  // 2 * Pow2(n - 1) by itself, but nothing is known about Pow2(n - 1) until the call.
  lemma {:induction false} R3_pos(n: nat)
    ensures Pow2(n) > 0
  {
    if n > 0 {
      // ? assert Pow2(n - 1) > 0;
      R3_pos(n - 1);                                    // ◀ R3
    }
  }

  // R4 · `decreases n` changes the GOAL LIST: every recursive call must make n smaller (and keep
  // it a nat). Without it Dafny compares all the arguments in order (ds, then s, then n), and s
  // does not get smaller, so termination cannot be proved. The step is on NRun above.

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the commuting diagram of the two-stage reader. One cycle of the machine, seen
  // through Abs, is one step of the spec machine. The body is empty: the verifier unfolds SStep,
  // Src, Landed, Abs and NStep. Turn off the bypass (the step in Src: EX reads acc, one cycle
  // old) or the abstraction's latch (the step in Abs: the write in flight is forgotten), and this
  // test fails.
  lemma W1_commute(ds: seq<int>, m: Ser)
    ensures Abs(SStep(ds, m)) == NStep(ds, Abs(m))
  {
    // ? assert SStep(ds, m).acc == Abs(m).val;
  }

  // W2 · R3 + R4: n cycles refine n spec steps. The runs peel off the FIRST step, so the
  // induction hypothesis is about the state after one cycle, SStep(ds, m), for n - 1 more cycles,
  // and the lemma needs `decreases n` (R4). The probe shows that the verifier sees W1's step by
  // unfolding, without a call to W1_commute.
  lemma {:induction false} W2_runs(ds: seq<int>, m: Ser, n: nat)
    ensures Abs(SRun(ds, m, n)) == NRun(ds, Abs(m), n)
    decreases n                                         // ◀ W2
  {
    if n > 0 {
      // ? assert Abs(SStep(ds, m)) == NStep(ds, Abs(m));
      W2_runs(ds, SStep(ds, m), n - 1);                 // ◀ W2
    }
  }
}
