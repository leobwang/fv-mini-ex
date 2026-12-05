/* Guide for H128 (Lossless dateline ring never gets stuck).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H128_lossless_ring_deadlock_freedom/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H128` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a conveyor belt, not a ring;
  one row of slots, not two lanes).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes with
`.Ctor?` tests and fields, sequences and sequence update `b[i := x]`, `forall`/`exists`) and a
protocol as a ghost state machine (Init, one predicate per step, Next, a safety predicate, the
three obligations of an inductive invariant).
*/
module H128Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A conveyor belt: a sequence of slots 0 .. |b| - 1, carried from left to right. A slot is Free
  // or holds a Box tagged with its exit, the slot where the box is taken off the belt.
  //   GLoad(i, x):  put a box with exit x on the free slot i; its exit is i or later, and never
  //                 the last slot.
  //   GAdvance(i):  the box on slot i, if slot i is not its exit, moves on to slot i + 1, which
  //                 must be free.
  //   GUnload(i):   the box on slot i, if slot i is its exit, leaves the belt.
  // GSafe: the last slot is always free (nothing ever falls off the end).
  datatype Slot = Free | Box(exit: nat)

  ghost predicate GInit(b: seq<Slot>)
  {
    |b| >= 2 && forall i :: 0 <= i < |b| ==> b[i] == Free
  }

  ghost predicate GLoad(b: seq<Slot>, b': seq<Slot>, i: nat, x: nat)
  {
    i < |b| && b[i] == Free && i <= x < |b| - 1 && b' == b[i := Box(x)]
  }

  ghost predicate GAdvance(b: seq<Slot>, b': seq<Slot>, i: nat)
  {
    && i + 1 < |b| && b[i].Box? && b[i].exit != i && b[i + 1] == Free
    && b' == b[i := Free][i + 1 := b[i]]
  }

  ghost predicate GUnload(b: seq<Slot>, b': seq<Slot>, i: nat)
  {
    i < |b| && b[i].Box? && b[i].exit == i && b' == b[i := Free]
  }

  ghost predicate GNext(b: seq<Slot>, b': seq<Slot>)
  {
    || (exists i: nat, x: nat :: GLoad(b, b', i, x))
    || (exists i: nat :: GAdvance(b, b', i))
    || (exists i: nat :: GUnload(b, b', i))
  }

  ghost predicate GTrace(t: seq<seq<Slot>>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  ghost predicate GSafe(b: seq<Slot>)
  {
    |b| >= 1 && b[|b| - 1] == Free
  }

  // GCan(b, i): the box on slot i can make a move (unload, or advance into a free slot).
  ghost predicate GCan(b: seq<Slot>, i: int)
  {
    && 0 <= i < |b| && b[i].Box?
    && (b[i].exit == i || (i + 1 < |b| && b[i + 1] == Free))
  }

  ghost predicate GEmpty(b: seq<Slot>)
  {
    forall j :: 0 <= j < |b| ==> b[j] == Free
  }

  ghost predicate GMoves(b: seq<Slot>)
  {
    exists j :: GCan(b, j)
  }

  // Two rows of equal length read as ONE row: index j < |top| is top[j], index |top| + x is
  // bot[x].
  datatype Two = Two(top: seq<int>, bot: seq<int>)

  ghost function Flat(g: Two, j: int): int
    requires |g.top| == |g.bot| && 0 <= j < 2 * |g.top|
  {
    if j < |g.top| then g.top[j] else g.bot[j - |g.top|]
  }

  // ==== Part R ===============================================================================

  // R1 · a conjunct about every occupied slot changes the GOAL LIST: Inv is assumed before a
  // step and must be proved after it, conjunct by conjunct. GSafe alone is not kept: GAdvance
  // can move a box from the second-to-last slot onto the last one, and GSafe says nothing about
  // where boxes are headed. The second conjunct says it for every box: its exit is at or after
  // its slot, and before the last slot. Then a box on the second-to-last slot is at its exit and
  // can only leave.
  ghost predicate GInv(b: seq<Slot>)
  {
    && GSafe(b)
    && (forall i :: 0 <= i < |b| && b[i].Box? ==> i <= b[i].exit < |b| - 1)   // ◀ R1
  }

  lemma R1_step(b: seq<Slot>, b': seq<Slot>)
    requires GInv(b) && GNext(b, b')
    ensures GInv(b')
  {
  }

  // R2 · a lemma that RETURNS a value, by recursion on a bound, changes the CONTEXT at the call:
  // the caller gets a value i and the ensures about it. Here i is the LAST index below r where a
  // is negative, or -1 if there is none, and the third ensures says nothing above i (below r) is
  // negative. Start from i := r - 1 (right when r == 0, or when a[r - 1] is negative); otherwise
  // the recursive call, one below r, gives the ensures for r - 1, and a[r - 1] >= 0 extends them
  // to r.
  lemma R2_last(a: seq<int>, r: int) returns (i: int)
    requires 0 <= r <= |a|
    ensures -1 <= i < r
    ensures i >= 0 ==> a[i] < 0
    ensures forall j :: i < j < r ==> a[j] >= 0
  {
    i := r - 1;
    if r > 0 && a[r - 1] >= 0 {
      i := R2_last(a, r - 1);   // ◀ R2
    }
  }

  // R3 · `assert P(w);` before an `ensures exists j :: P(j)` changes the CONTEXT: it puts the term
  // P(w) in front of the verifier, and the exists is proved with w as the witness. The verifier
  // never invents a witness, even when every fact P needs at w is already known (the probe).
  lemma R3_some(b: seq<Slot>, i: int)
    requires 0 <= i < |b| - 1 && b[i].Box? && b[i + 1] == Free
    ensures exists j :: GCan(b, j)
  {
    // ? assert b[i].Box? && b[i + 1] == Free;
    assert GCan(b, i);   // ◀ R3
  }

  // R4 · naming the term a `forall` is about changes the CONTEXT. A known fact
  // `forall j :: … ==> Flat(g, j) == 0` is used only at the j for which the term Flat(g, j)
  // appears. The goal says bot[x], not Flat(g, |g.top| + x), so the verifier never tries that j.
  // The assert writes the term (and says it IS bot[x]); then the forall fires.
  lemma R4_name(g: Two, lo: int, x: int)
    requires |g.top| == |g.bot| && 0 <= x < |g.bot| && -1 <= lo < |g.top| + x
    requires forall j :: lo < j < 2 * |g.top| ==> Flat(g, j) == 0
    ensures g.bot[x] == 0
  {
    // ? assert Flat(g, |g.top| + x) == 0;
    assert Flat(g, |g.top| + x) == g.bot[x];   // ◀ R4
  }

  // R5 · `forall x | R(x) ensures Q(x) { … }` (a forall statement) changes the CONTEXT: its body
  // proves Q(x) for an arbitrary x with R(x), and afterwards `forall x :: R(x) ==> Q(x)` is known.
  // The body is where per-x steps go: here the R4 step, once for each row.
  lemma R5_all(g: Two)
    requires |g.top| == |g.bot|
    requires forall j :: 0 <= j < 2 * |g.top| ==> Flat(g, j) == 0
    ensures forall x :: 0 <= x < |g.top| ==> g.top[x] == 0 && g.bot[x] == 0
  {
    forall x | 0 <= x < |g.top| ensures g.top[x] == 0 && g.bot[x] == 0 {
      assert Flat(g, x) == g.top[x] && Flat(g, |g.top| + x) == g.bot[x];   // ◀ R5
    }
  }

  // R6 · induction on the index of a run changes the CONTEXT. The recursive call at k - 1 gives
  // GInv(t[k - 1]); GTrace gives GNext(t[k - 1], t[k]) (the probe); with R1_step's empty body,
  // the verifier then proves GInv(t[k]) by itself. At k == 0, GInit gives GInv directly. The
  // lemma carries {:induction false}, so the induction is yours and the step is needed.
  lemma {:induction false} R6_at(t: seq<seq<Slot>>, k: nat)
    requires GTrace(t) && k < |t|
    ensures GInv(t[k])
  {
    if k > 0 {
      R6_at(t, k - 1);   // ◀ R6
      // ? assert GNext(t[k - 1], t[k]);
    }
  }

  // R7 · a witness run: one `assert` of a step predicate per step changes the CONTEXT. GTrace
  // hides an `exists` inside GNext for every pair of neighbouring states, and the verifier does
  // not guess the step's arguments. Asserting the step predicate at its two states and its
  // arguments gives the witness.
  lemma R7_run() returns (t: seq<seq<Slot>>)
    ensures GTrace(t) && |t[|t| - 1]| == 3 && t[|t| - 1][1] == Box(1)
  {
    var s0 := [Free, Free, Free];
    var s1 := s0[0 := Box(1)];
    var s2 := s1[0 := Free][1 := Box(1)];
    assert GLoad(s0, s1, 0, 1);    // ◀ R7
    assert GAdvance(s1, s2, 0);    // ◀ R7
    t := [s0, s1, s2];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R1 + R3: on a belt where GInv holds, either every slot is free or some box can
  // move. Take the box on the HIGHEST occupied slot (R2, on slots). If it is not at its exit,
  // GInv says its exit is further on, so slot i + 1 exists, and it is free because i is the
  // highest occupied slot. Then GCan holds at i (R3). With no box at all (i == -1), the third
  // ensures of W1_top is the first disjunct.
  lemma W1_top(b: seq<Slot>, r: int) returns (i: int)
    requires 0 <= r <= |b|
    ensures -1 <= i < r
    ensures i >= 0 ==> b[i].Box?
    ensures forall j :: i < j < r ==> b[j] == Free
  {
    i := r - 1;
    if r > 0 && b[r - 1] == Free {
      i := W1_top(b, r - 1);   // ◀ W1
    }
  }

  lemma W1_moves(b: seq<Slot>)
    requires GInv(b)
    ensures GEmpty(b) || GMoves(b)
  {
    var i := W1_top(b, |b|);
    if i >= 0 {
      assert GCan(b, i);   // ◀ W1
    }
  }

  // W2 · R6 + W1: the LAST state of every run is free or has a box that can move. The run's
  // last state satisfies GInv (R6 at index |t| - 1), and W1 turns GInv into the conclusion.
  lemma W2_last(t: seq<seq<Slot>>)
    requires GTrace(t)
    ensures GEmpty(t[|t| - 1]) || GMoves(t[|t| - 1])
  {
    R6_at(t, |t| - 1);   // ◀ W2
    W1_moves(t[|t| - 1]);   // ◀ W2
  }
}
