/* Guide for H107 (Verified bytecode never gets stuck).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/15_security_and_sandboxing/H107_bytecode_verifier_soundness/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H107` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no instructions, no frames,
  no values or heap).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes with several constructors and
`match`, sequences and slices, ghost predicates), and M178 (a compiled predicate with a
precondition, used inside a ghost forall).
*/
module H107Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A command log for an int stack, as in M172 and M178: Skip does nothing, Undo drops the top,
  // Push(v) puts v on top.
  datatype Op = Skip | Undo | Push(v: int)

  // A machine that runs the log op by op. On(pc, st): about to run op pc with stack st.
  // Done: it ran past the last op. Crash: an Undo met an empty stack, or pc left the log.
  datatype Mach = On(pc: int, st: seq<int>) | Done | Crash

  // One op. Like the exercise's step function, every failed check gives Crash.
  function Tick(ops: seq<Op>, s: Mach): Mach
  {
    if !s.On? then s
    else if s.pc == |ops| then Done
    else if !(0 <= s.pc < |ops|) then Crash
    else
      match ops[s.pc]
      case Skip => On(s.pc + 1, s.st)
      case Undo => if |s.st| > 0 then On(s.pc + 1, s.st[..|s.st| - 1]) else Crash
      case Push(v) => On(s.pc + 1, s.st + [v])
  }

  // n ops from s (fuel n). Front-recursive: the first op runs first.
  function Spin(ops: seq<Op>, s: Mach, n: nat): Mach
    decreases n
  {
    if n == 0 then s else Spin(ops, Tick(ops, s), n - 1)
  }

  // h is a claimed height table, one entry per op plus one for the end: h[k] is the stack height
  // just before op k. Fits(ops, h, k) checks op k against the table alone: an Undo needs a
  // positive height, and the next entry is the height op k leaves. A compiled predicate WITH A
  // PRECONDITION, as in M178.
  predicate Fits(ops: seq<Op>, h: seq<int>, k: int)
    requires |h| == |ops| + 1 && 0 <= k < |ops|
  {
    match ops[k]
    case Skip => h[k + 1] == h[k]
    case Undo => h[k] > 0 && h[k + 1] == h[k] - 1
    case Push(_) => h[k + 1] == h[k] + 1
  }

  // AllFit(ops, h): the table has the right size, starts at height 0, and every op fits.
  ghost predicate AllFit(ops: seq<Op>, h: seq<int>)
  {
    |h| == |ops| + 1 && h[0] == 0 && forall k :: 0 <= k < |ops| ==> Fits(ops, h, k)
  }

  // ==== Part R ===============================================================================

  // R1 · a predicate body is checked on its own (well-formedness) changes the GOAL LIST: every
  // index in it must be in range from the conjuncts BEFORE it, for every argument, not only the
  // ones you will call it with. A size equation first makes the pointwise forall well-formed.
  ghost predicate R1_signs(xs: seq<int>, signs: seq<bool>)
  {
    |xs| == |signs| &&                                       // ◀ R1
    forall k :: 0 <= k < |xs| ==> (signs[k] <==> xs[k] >= 0)
  }

  // R2 · `assert F(t);` for a quantified fact `forall k :: … ==> F(k)` changes the CONTEXT: the
  // verifier uses the forall only at terms F(t) already in the proof. When the goal does not
  // mention F, nothing fires; asserting F at the point you need (here op p) instantiates it, and
  // its body unfolds.
  lemma R2_instantiate(ops: seq<Op>, h: seq<int>, p: int)
    requires AllFit(ops, h) && 0 <= p < |ops| && ops[p].Undo?
    ensures h[p] > 0
  {
    // ? assert h[p] > 0;
    assert Fits(ops, h, p);                                  // ◀ R2
  }

  // R3 · pointwise facts survive push, pop and update with no step. A predicate that says
  // something of every entry of a stack (here: every entry is >= 0) is known for xs + [v], for
  // xs without its last entry, for xs[i := v] and for a pop followed by a push, as soon as v
  // itself has the property. The verifier unfolds the predicate and matches the indices.
  ghost predicate NonNeg(xs: seq<int>) { forall k :: 0 <= k < |xs| ==> xs[k] >= 0 }

  lemma R3_pointwise(xs: seq<int>, v: int, i: int)
    requires NonNeg(xs) && v >= 0 && 0 <= i < |xs|
  {
    // ? assert NonNeg(xs + [v]);
    // ? assert NonNeg(xs[..|xs| - 1]);
    // ? assert NonNeg(xs[i := v]);
    // ? assert NonNeg(xs[..|xs| - 1] + [v]);
    // ? assert NonNeg(xs[..|xs| - 1] + [-1]);
  }

  // R4 · induction on fuel for a front-recursive run. Spin(ops, s, n) is Spin(ops, Tick(ops, s),
  // n - 1): the hypothesis is needed at the NEXT state, so the lemma is stated for every s, and
  // the recursive call passes Tick(ops, s). `decreases n` changes the GOAL LIST: the default
  // measure is the parameters in order, and s does not get smaller. `{:induction false}` keeps
  // Dafny from making the call for you (it would, and the step would be silently redundant).
  // The property here: a running machine's stack is never taller than its pc.
  ghost predicate Low(s: Mach) { s.On? ==> |s.st| <= s.pc }

  lemma {:induction false} R4_run(ops: seq<Op>, s: Mach, n: nat)
    requires Low(s)
    ensures Low(Spin(ops, s, n))
    decreases n                                              // ◀ R4
  {
    if n > 0 {
      R4_run(ops, Tick(ops, s), n - 1);                      // ◀ R4
    }
  }

  // R5 · using the general lemma at the start state changes the CONTEXT: a call at a concrete s
  // gives the property of Spin from there. The statement about the start alone has no usable
  // induction (Spin from the start is Spin from the NEXT state, which is not the start).
  lemma R5_from_start(ops: seq<Op>, n: nat)
    ensures Low(Spin(ops, On(0, []), n))
  {
    R4_run(ops, On(0, []), n);                               // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4 + R5: a log whose height table checks never crashes. The invariant GInv
  // is the shape of the proof: Done, or On with pc in 0 .. |ops| and the stack exactly as tall as
  // the table says. Its well-formedness needs the sizes first (R1).
  ghost predicate GInv(ops: seq<Op>, h: seq<int>, s: Mach)
  {
    s.Done? ||                                               // ◀ W1
    (s.On? && |h| == |ops| + 1 && 0 <= s.pc <= |ops|
     && |s.st| == h[s.pc]                                    // ◀ W1
    )
  }

  // Inv and one op give Inv: Tick unfolds by itself, but the table's check of op pc is a forall
  // (R2).
  lemma GStep(ops: seq<Op>, h: seq<int>, s: Mach)
    requires AllFit(ops, h) && GInv(ops, h, s)
    ensures GInv(ops, h, Tick(ops, s))
  {
    if s.On? && s.pc < |ops| {
      assert Fits(ops, h, s.pc);                             // ◀ W1
    }
  }

  // Inv along the whole run: GStep for this op, then the induction at the next state (R4).
  lemma {:induction false} GRun(ops: seq<Op>, h: seq<int>, s: Mach, n: nat)
    requires AllFit(ops, h) && GInv(ops, h, s)
    ensures GInv(ops, h, Spin(ops, s, n))
    decreases n
  {
    if n > 0 {
      GStep(ops, h, s);                                      // ◀ W1
      GRun(ops, h, Tick(ops, s), n - 1);
    }
  }

  // The payoff (R5): GInv at the start holds by itself, and GInv rules out Crash.
  lemma GSafe(ops: seq<Op>, h: seq<int>, n: nat)
    requires AllFit(ops, h)
    ensures !Spin(ops, On(0, []), n).Crash?
  {
    // ? assert GInv(ops, h, On(0, []));
    GRun(ops, h, On(0, []), n);                              // ◀ W1
    // ? assert GInv(ops, h, Spin(ops, On(0, []), n));
  }
}
