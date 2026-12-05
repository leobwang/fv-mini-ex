/* Guide for M215 (Fence: SEND after READ sees the read data).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M215_fence_read_then_send/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M215` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a reader walking along a tape
of numbers, not a send queue).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences, maps,
`exists` and `forall`).
*/
module M215Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A tape of numbers xs. LastNeg(xs, i) is the index of the last negative number among
  // xs[..i], or -1 if there is none. Like the exercise's LastRead, it recurses on the INDEX i: it
  // looks at position i - 1, then falls back to LastNeg(xs, i - 1). No slices, so no
  // extensionality step is ever needed to unfold it.
  function LastNeg(xs: seq<int>, i: int): int
    requires 0 <= i <= |xs|
    ensures -1 <= LastNeg(xs, i) < i
  {
    if i == 0 then -1 else if xs[i - 1] < 0 then i - 1 else LastNeg(xs, i - 1)
  }

  // NonNeg(xs, lo, hi): no negative number among positions lo .. hi - 1.
  ghost predicate NonNeg(xs: seq<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= |xs|
  {
    forall k :: lo <= k < hi ==> xs[k] >= 0
  }

  // A reader walks along xs. GState(pos, mark): it has passed xs[..pos] and remembers mark.
  // Walk passes one number and marks its position if it is negative. Skip(to) jumps ahead to
  // position to, allowed only over nonnegative numbers. Next is "some step"; GIsTrace is a run
  // from GInit.
  datatype GState = GState(pos: nat, mark: int)
  datatype GStep = Walk | Skip(to: nat)

  ghost predicate GInit(g: GState)
  {
    g == GState(0, -1)
  }

  ghost predicate GNextStep(xs: seq<int>, g: GState, g': GState, st: GStep)
  {
    match st
    case Walk => g.pos < |xs| && g' == GState(g.pos + 1, if xs[g.pos] < 0 then g.pos else g.mark)
    case Skip(to) => g.pos <= to <= |xs| && NonNeg(xs, g.pos, to) && g' == g.(pos := to)
  }

  ghost predicate GNext(xs: seq<int>, g: GState, g': GState)
  {
    exists st :: GNextStep(xs, g, g', st)
  }

  ghost predicate GIsTrace(xs: seq<int>, t: seq<GState>)
  {
    0 < |t| && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(xs, t[k], t[k + 1])
  }

  // GInv: the reader's mark is the last negative number it has passed.
  ghost predicate GInv(xs: seq<int>, g: GState)
  {
    g.pos <= |xs| && g.mark == LastNeg(xs, g.pos)
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus the recursive call `L(xs, lo, hi - 1);` changes the CONTEXT.
  // Induction on the upper end hi of a range (L is the lemma itself, here R1_stable): the call is
  // the induction hypothesis, L's ensures for the shorter range lo .. hi - 1. The verifier
  // unfolds LastNeg(xs, hi) one level by itself (position hi - 1 is not negative, so it falls
  // back to LastNeg(xs, hi - 1)); the call links that to LastNeg(xs, lo).
  // Without {:induction false}, Dafny would prove this lemma alone.
  lemma {:induction false} R1_stable(xs: seq<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= |xs| && NonNeg(xs, lo, hi)
    ensures LastNeg(xs, hi) == LastNeg(xs, lo)
  {
    if lo < hi {
      // ? assert LastNeg(xs, hi) == LastNeg(xs, hi - 1);
      // ? assert LastNeg(xs, hi - 1) == LastNeg(xs, lo);
      R1_stable(xs, lo, hi - 1);              // ◀ R1
    }
  }

  // R2 · `st :| GNextStep(xs, g, g', st);` changes the CONTEXT. Next is an `exists` over step
  // labels. Naming the label lets the proof branch on WHICH step was taken (`match st`) and use
  // that step's guard and parameter (here `to`) in code, such as a lemma call. Here st is
  // declared first (as Walk) only so that the file still resolves with the step commented out;
  // usually you write `var st :| GNextStep(xs, g, g', st);`.
  lemma R2_name(xs: seq<int>, g: GState, g': GState)
    requires g.pos <= |xs| && GNext(xs, g, g')
    ensures g'.pos == g.pos + 1 || LastNeg(xs, g'.pos) == LastNeg(xs, g.pos)
  {
    var st: GStep := Walk;
    st :| GNextStep(xs, g, g', st);           // ◀ R2
    match st
    case Walk =>
    case Skip(to) =>
      // ? assert NonNeg(xs, g.pos, to);
      R1_stable(xs, g.pos, to);
  }

  // R3 · a forall statement `forall i | P(i) ensures Q(i) { L(i); }` changes the GOAL LIST: it
  // proves `forall i :: P(i) ==> Q(i)` by proving Q(i) for one arbitrary i with P(i) known. In
  // its body you may call a lemma at that i, which an ensures `forall` alone never does.
  lemma R3_forall(xs: seq<int>)
    ensures forall i :: 0 <= i <= |xs| && NonNeg(xs, 0, i) ==> LastNeg(xs, i) == -1
  {
    forall i | 0 <= i <= |xs| && NonNeg(xs, 0, i)
      ensures LastNeg(xs, i) == -1
    {
      R1_stable(xs, 0, i);                    // ◀ R3
    }
  }

  // R4 · `assert GNextStep(xs, g0, g1, Walk);` changes the CONTEXT. A run is a witness for an
  // `exists t :: GIsTrace(xs, t) && ...` goal: write its states down, then prove each link
  // GNext(xs, g0, g1). GNext is an `exists` over step labels, and the verifier never invents
  // the label: asserting GNextStep at the label that was taken supplies it. Then asserting
  // GIsTrace at the concrete list puts the term in for the outer `exists`.
  lemma R4_run()
    ensures exists t: seq<GState> :: GIsTrace([3, -1], t) && t[|t| - 1].mark == 1
  {
    var xs := [3, -1];
    var g0 := GState(0, -1);
    var g1 := GState(1, -1);
    var g2 := GState(2, 1);
    // ? assert GNext(xs, g0, g1);
    assert GNextStep(xs, g0, g1, Walk);       // ◀ R4
    assert GNextStep(xs, g1, g2, Walk);       // ◀ R4
    assert GIsTrace(xs, [g0, g1, g2]);        // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1: GInv is kept by every step. Name the step (R2). A Walk keeps GInv with no
  // help: LastNeg(xs, pos + 1) unfolds one level by itself. A Skip moves pos over nonnegative
  // numbers only, so the stability lemma (R1) says LastNeg did not change.
  lemma W1_inv_step(xs: seq<int>, g: GState, g': GState)
    requires GInv(xs, g) && GNext(xs, g, g')
    ensures GInv(xs, g')
  {
    var st :| GNextStep(xs, g, g', st);
    if st.Skip? {
      R1_stable(xs, g.pos, st.to);            // ◀ W1
    }
  }

  // W2 · R3 + R1: from GInv to a plain statement of "the mark is the last negative": for every
  // negative position j with no negative after it before pos, mark == j. One forall statement
  // over j; in its body, LastNeg(xs, j + 1) == j by one unfolding, and R1 on j + 1 .. pos.
  lemma W2_mark_is_last(xs: seq<int>, g: GState)
    requires GInv(xs, g)
    ensures forall j :: 0 <= j < g.pos && xs[j] < 0 && NonNeg(xs, j + 1, g.pos) ==> g.mark == j
  {
    forall j | 0 <= j < g.pos && xs[j] < 0 && NonNeg(xs, j + 1, g.pos)
      ensures g.mark == j
    {
      // ? assert LastNeg(xs, j + 1) == j;
      R1_stable(xs, j + 1, g.pos);            // ◀ W2
    }
  }
}
