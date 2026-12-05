/* Guide for M225 (Barrier divergence: misplaced and early-exit __syncthreads).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M225_barrier_divergence/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M225` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on the hikers' roll calls (no traces, no threads, no BLOCK).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, sequences, `forall`
in specs).
*/
module M225Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // N = 40 hikers, numbered 0 .. N - 1, walk a trail in legs: a leg of length k, then k / 3,
  // then k / 9, ..., until the length is 0. After each leg the group holds a roll call.
  // Roll(h, k) lists the legs (by their length) after which hiker h answers a roll call when
  // everybody waits for it. Waits(h, k) is the same when only the even-numbered hikers wait
  // (the odd ones walk on). A crew map f gives every hiker a list, and InStep(f) says all N
  // hikers have the same list. Leaves(h, m, k): the first m hikers (h < m) go home before the
  // hike (an empty list), the others walk the trail with everybody's roll calls.
  const N: int := 40

  function Roll(h: int, k: int): seq<int>
    decreases k
  {
    if k <= 0 then [] else [k] + Roll(h, k / 3)
  }

  function Waits(h: int, k: int): seq<int>
    decreases k
  {
    if k <= 0 then [] else (if h % 2 == 0 then [k] else []) + Waits(h, k / 3)
  }

  function Leaves(h: int, m: int, k: int): seq<int> {
    if h < m then [] else Roll(h, k)
  }

  ghost predicate InStep(f: int -> seq<int>) {
    forall h, g :: 0 <= h < N && 0 <= g < N ==> f(h) == f(g)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call `R1_same(h, g, k / 3);` changes the CONTEXT: it is the induction
  // hypothesis, the lemma's own ensures at the shorter leg k / 3. With it, Roll(h, k) and
  // Roll(g, k) unfold one level to [k] followed by two lists now known to be equal. The call
  // sits under `if k > 0`, where k / 3 < k, so it terminates. The lemma carries
  // {:induction false}, so Dafny does not do this induction by itself: the call is needed.
  lemma {:induction false} R1_same(h: int, g: int, k: int)
    ensures Roll(h, k) == Roll(g, k)
  {
    // ? assert k > 0 ==> Roll(h, k) == [k] + Roll(h, k / 3);
    // ? assert Roll(h, k / 3) == Roll(g, k / 3);
    if k > 0 { R1_same(h, g, k / 3); }   // ◀ R1
  }

  // R2 · `forall h, g ensures F(h) == F(g) { L(h, g); }` changes the CONTEXT, and that proves a
  // predicate of a lambda. A lambda passed as an argument, `h => Roll(h, k)`, is applied by the
  // verifier itself: InStep(h => Roll(h, k)) means Roll(h, k) == Roll(g, k) for every pair of
  // hikers. One lemma call gives that for ONE pair; the forall statement gives it for all.
  lemma R2_lift(k: int)
    ensures InStep(h => Roll(h, k))
  {
    // ? assert (h => Roll(h, k))(5) == Roll(5, k);
    // ? assert Roll(0, k) == Roll(N - 1, k);
    forall h, g ensures Roll(h, k) == Roll(g, k) { R1_same(h, g, k); }   // ◀ R2
  }

  // R3 · `var f := h => Waits(h, 1); assert f(0) != f(N - 1);` changes the CONTEXT: it puts two
  // APPLICATIONS of the crew map into the proof. To prove !InStep(f) the verifier needs a pair
  // of hikers where the forall inside InStep fails, and it tries only pairs that occur as
  // applications of that map. The line above the step states the same fact about Waits
  // directly: it verifies, but it mentions no application, so the goal stays unproved.
  lemma R3_witness()
    ensures !InStep(h => Waits(h, 1))
  {
    // ? assert Waits(N - 1, 1) == [];
    assert Waits(0, 1) != Waits(N - 1, 1);
    var f := h => Waits(h, 1); assert f(0) != f(N - 1);   // ◀ R3
  }

  // R4 · `if C { <witness> }` in a proof of `A <==> B` changes the GOAL LIST. An iff is two
  // goals, A ==> B and B ==> A, and each path through the `if` is checked against both. Here
  // B ==> A (everybody gets [1], or nobody does) needs no step. A ==> B is proved by
  // contraposition: in the one case where B fails, 0 < m < N, a witness (R3) refutes A. The
  // witnesses here are the two hikers on either side of the boundary, m - 1 and m.
  lemma R4_iff(m: int)
    ensures InStep(h => if h < m then [1] else []) <==> (m <= 0 || N <= m)
  {
    // ? assert m <= 0 ==> InStep(h => if h < m then [1] else []);
    // ? assert N <= m ==> InStep(h => if h < m then [1] else []);
    var f := h => if h < m then [1] else [];
    if 0 < m < N { assert f(m - 1) != f(m); }   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: when only the even-numbered hikers wait, the crew falls out of step for every
  // first leg k >= 1. An odd hiker never waits (an induction, R1; the requires is about h only,
  // so it holds at the recursive call by itself); hiker 0 waits after the first leg (one
  // unfolding); and hikers 0 and 1 are named as applications of the crew map (R3).
  lemma {:induction false} W1_never_waits(h: int, k: int)
    requires h % 2 == 1
    ensures Waits(h, k) == []
  {
    if k > 0 { W1_never_waits(h, k / 3); }   // ◀ W1
  }

  lemma W1_out_of_step(k: int)
    requires k >= 1
    ensures !InStep(h => Waits(h, k))
  {
    // ? assert Waits(0, k)[0] == k;
    W1_never_waits(1, k);                                // ◀ W1
    var f := h => Waits(h, k); assert f(0) != f(1);      // ◀ W1
  }

  // W2 · R4 + R3 + R2: the crew stays in step exactly when nobody or everybody goes home. The
  // case 0 < m < N gets a witness, a hiker who goes home and one who walks (R4, R3);
  // m <= 0 (everybody walks) needs Roll lifted to all pairs (R2); N <= m (everybody goes home)
  // needs no step.
  lemma W2_leavers(m: int, k: int)
    requires k >= 1
    ensures InStep(h => Leaves(h, m, k)) <==> (m <= 0 || N <= m)
  {
    var f := h => Leaves(h, m, k);
    if 0 < m < N { assert f(0) != f(N - 1); }                              // ◀ W2
    forall h, g ensures Roll(h, k) == Roll(g, k) { R1_same(h, g, k); }     // ◀ W2
  }
}
