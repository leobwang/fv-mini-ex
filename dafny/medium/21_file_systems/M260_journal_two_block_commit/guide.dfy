/* Guide for M260 (Two-block journaled transaction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M260_journal_two_block_commit/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M260` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a parking garage, no disk).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `for` loops with
invariants, sequences and slices).
*/
module M260Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(ns) = the sum of the numbers in ns, peeled from the FRONT: ns[0] + Total(ns[1..]).
  function Total(ns: seq<int>): int {
    if |ns| == 0 then 0 else ns[0] + Total(ns[1..])
  }

  // After(ns, k) = the total of the first k numbers only. It is not recursive: it unfolds by
  // itself to Total(ns[..k]), as the exercise's Crash(d, ws, k) unfolds to Apply(d, ws[..k]).
  function After(ns: seq<int>, k: nat): int
    requires k <= |ns|
  {
    Total(ns[..k])
  }

  // Till(c, ts) = a cash till that starts at c and takes the payments ts[0], ts[1], ... in order.
  // Like Apply in the exercise, the running value is the FIRST parameter and it changes:
  // Till(c, ts) is Till(c + ts[0], ts[1..]).
  function Till(c: int, ts: seq<int>): int
    decreases ts
  {
    if |ts| == 0 then c else Till(c + ts[0], ts[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (ns + [x])[1..] == ns[1..] + [x];` changes the CONTEXT. A function that peels
  // the FRONT unfolds by itself on ns + [x] (first probe), but to its tail (ns + [x])[1..], and
  // the verifier does not see that this tail is ns[1..] + [x], the shape the induction hypothesis
  // talks about (second probe). The assert compares the two element by element
  // (extensionality); then the recursive call's ensures fits. `{:induction false}` turns off
  // Dafny's automatic induction, so the hypothesis exists only where the call is.
  lemma {:induction false} R1_snoc(ns: seq<int>, x: int)
    ensures Total(ns + [x]) == Total(ns) + x
  {
    if |ns| > 0 {
      // ? assert Total(ns + [x]) == ns[0] + Total((ns + [x])[1..]);
      // ? assert Total((ns + [x])[1..]) == Total(ns[1..] + [x]);
      assert (ns + [x])[1..] == ns[1..] + [x];   // ◀ R1
      R1_snoc(ns[1..], x);                       // ◀ R1
    }
  }

  // R2 · `decreases ts` changes the GOAL LIST: every recursive call must make ts smaller, in
  // place of Dafny's default measure, the parameters in order (c first, then ts). Here the call
  // passes c + ts[0], which is not smaller than c, so the default measure fails. ts[1..] is
  // shorter than ts, so `decreases ts` holds. The line goes between the contract and the body.
  lemma {:induction false} R2_till(c: int, ts: seq<int>)
    ensures Till(c, ts) == c + Total(ts)
    decreases ts   // ◀ R2
  {
    if |ts| > 0 {
      // ? assert Till(c, ts) == Till(c + ts[0], ts[1..]);
      R2_till(c + ts[0], ts[1..]);
    }
  }

  // R3 · `assert ns[..k + 1] == ns[..k] + [ns[k]];` together with a call of a lemma about
  // `s + [x]` changes the CONTEXT. A lemma about "one more element at the back" (R1) talks about
  // ns[..k] + [ns[k]], while the next prefix is written ns[..k + 1]: the verifier does not see
  // that they are the same sequence (probe). The assert says so, and the call R1_snoc(ns[..k],
  // ns[k]) then gives the prefix of length k + 1 from the prefix of length k.
  lemma R3_prefix(ns: seq<int>, k: nat)
    requires k < |ns|
    ensures Total(ns[..k + 1]) == Total(ns[..k]) + ns[k]
  {
    // ? assert Total(ns[..k + 1]) == Total(ns[..k] + [ns[k]]);
    R1_snoc(ns[..k], ns[k]);                   // ◀ R3
    assert ns[..k + 1] == ns[..k] + [ns[k]];   // ◀ R3
  }

  // R4 · a loop in a lemma, `for k := 0 to n`, with invariants `cur == F(k)` and
  // `forall j: nat :: j < k ==> P(j)`, changes the GOAL LIST. A lemma's body is ghost, so it may
  // hold a loop; the loop proves a `forall k` ensures one point at a time. The variable cur
  // carries the value at the current point k (it is updated by one step per pass, R3); the
  // facts about cur are what the pass needs to prove P at k; the second invariant collects
  // P at every point already passed. After the loop (k = n) the passed points are j < n, and
  // the facts about cur cover the last point n.
  lemma R4_loop(ns: seq<int>)
    requires forall i: nat :: i < |ns| ==> ns[i] >= 0
    ensures forall k: nat :: k <= |ns| ==> Total(ns[..k]) >= 0
  {
    var cur := 0;
    for k := 0 to |ns|
      invariant cur == Total(ns[..k])                            // ◀ R4
      invariant cur >= 0                                         // ◀ R4
      invariant forall j: nat :: j < k ==> Total(ns[..j]) >= 0   // ◀ R4
    {
      // ? assert Total(ns[..k]) >= 0;
      R3_prefix(ns, k);
      cur := cur + ns[k];
    }
  }

  // R5 · per-phase invariants `x == (if 1 <= k < 3 then 1 else 0)` change the GOAL LIST. When
  // a loop runs a FIXED plan, each variable is written at known passes, so at the loop head of
  // pass k (passes 0 .. k - 1 done) its value is a function of k alone: the old value before
  // its write, the written value after. A variable written twice (set, then cleared) gets a
  // range. Without such an invariant the loop forgets the variable's value. Here a kettle:
  // pass 0 turns the lamp on, pass 1 fills it to level 2, pass 2 turns the lamp off.
  method R5_phase() returns (lamp: int, level: int)
    ensures lamp == 0 && level == 2
  {
    lamp, level := 0, 0;
    for k := 0 to 4
      invariant lamp == (if 1 <= k < 3 then 1 else 0)   // ◀ R5
      invariant level == (if k >= 2 then 2 else 0)      // ◀ R5
    {
      // ? assert k == 2 ==> lamp == 1;
      if k == 0 { lamp := 1; } else if k == 1 { level := 2; } else if k == 2 { lamp := 0; }
    }
  }

  // R6 · a witness `assert P(t);` before an `exists` goal changes the CONTEXT. The verifier never
  // invents a witness: it tries only terms already in the proof (probe: the exists is not known
  // yet). Asserting the property at a concrete point puts the term After(p, 3) in, and
  // `exists k :: … After(p, k) < 0` follows. Here the list is a literal, so its total at the
  // point unfolds by itself; in the exercise the disk d is not a literal, and the disk at the
  // crash point first needs an R3 step.
  lemma R6_witness()
    ensures exists k: nat :: k <= 4 && After([4, 2, -9, 1], k) < 0
  {
    var p := [4, 2, -9, 1];
    // ? assert exists k: nat :: k <= 4 && After(p, k) < 0;
    assert After(p, 3) < 0;     // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 + R5: a parking garage with 5 spaces and a fixed day of events P (cars in > 0,
  // cars out < 0). After k events it holds Total(P[..k]) cars; prove it is never negative and
  // never over 5. One ghost loop over the points (R4), one R3 step per pass, and the exact count
  // at point k as a per-phase invariant (R5), here a table lookup. This time the loop checks
  // the point it has just reached (j <= k), not the one it is leaving.
  lemma W1_garage()
    ensures forall k: nat :: k <= 4 ==> 0 <= Total([3, 2, -4, 1][..k]) <= 5
  {
    var p := [3, 2, -4, 1];
    var cur := 0;
    for k := 0 to 4
      invariant cur == Total(p[..k])                                  // ◀ W1
      invariant cur == [0, 3, 5, 1, 2][k]                             // ◀ W1
      invariant forall j: nat :: j <= k ==> 0 <= Total(p[..j]) <= 5   // ◀ W1
    {
      R3_prefix(p, k);                                                // ◀ W1
      cur := cur + p[k];
    }
  }
}
