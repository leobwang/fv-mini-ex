/* Guide for M272 (Clamped log-odds occupancy updates).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M272_log_odds_clamped_fusion/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M272` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a queue's backlog, floored at
0 only, not a log-odds value clamped at both ends).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, recursive functions,
`exists` in specs).
*/
module M272Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A queue served once per tick. ds[k] is the net change on tick k: arrivals minus what the
  // server can serve. The backlog never goes below 0, so one tick takes w to Max0(w + d)
  // (Lindley's recursion). Back(w, ds) is the backlog after the ticks ds, in order, from w: like
  // the exercise's Fold it peels off the FIRST entry, and the backlog so far is the accumulator
  // w. Sum(ds) is the plain sum of ds, also from the front.
  function Max0(x: int): int { if x < 0 then 0 else x }

  function Back(w: int, ds: seq<int>): int
    decreases |ds|
  {
    if |ds| == 0 then w else Back(Max0(w + ds[0]), ds[1..])
  }

  function Sum(ds: seq<int>): int
  {
    if |ds| == 0 then 0 else ds[0] + Sum(ds[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call `L(next, ds[1..]);` changes the CONTEXT: the
  // call is the induction hypothesis, L's ensures at the next accumulator and the rest of the
  // sequence. Back(w, ds) unfolds to Back(Max0(w + ds[0]), ds[1..]), so the hypothesis is
  // needed at Max0(w + ds[0]), not at w. That works because w is a parameter: the lemma speaks
  // about every start value, and the call picks one. The call's requires (w >= 0 at the next
  // value) is a goal at the call; Max0 gives it. The `decreases` line is R2's step.
  lemma {:induction false} R1_nonneg(w: int, ds: seq<int>)
    requires w >= 0
    ensures Back(w, ds) >= 0
    decreases |ds|
  {
    if |ds| > 0 {
      // ? assert Back(Max0(w + ds[0]), ds[1..]) >= 0;
      // ? assert Max0(w + ds[0]) >= 0;
      R1_nonneg(Max0(w + ds[0]), ds[1..]);   // ◀ R1
    }
  }

  // R2 · `decreases |ds|` on a lemma changes the GOAL LIST: each recursive call must make |ds|
  // smaller (and it is never negative). Without it Dafny uses its default measure, the
  // parameters in order, and the first one is the accumulator w, which the call can make larger
  // (here Max0(w + ds[0]) > w when ds[0] > 0). The length of the sequence is what goes down.
  lemma {:induction false} R2_aboveSum(w: int, ds: seq<int>)
    ensures Back(w, ds) >= w + Sum(ds)
    decreases |ds|   // ◀ R2
  {
    if |ds| > 0 {
      R2_aboveSum(Max0(w + ds[0]), ds[1..]);
    }
  }

  // R3 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier
  // never invents a witness, it only tries terms already in the proof. The assert puts the
  // witness in. On short literal sequences it evaluates Back by itself (the first probe).
  // A wrong witness fails at the assert (the second probe), not at the ensures.
  lemma R3_drain()
    ensures exists w, d :: w > 0 && Back(w, [d]) == 0
  {
    // ? assert Back(4, [-6, 2]) == 2;
    // ? assert Back(4, [-3]) == 0;
    assert Back(4, [-6]) == 0;   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on two sequences in lockstep: a backlog that starts no lower and gets at least
  // as much net arrival on every tick is never lower. Both accumulators move to their next
  // value, both sequences to their rest. The call's requires hold by themselves (the probes):
  // Max0 is monotone, and the rests are still pointwise ordered.
  lemma {:induction false} W1_mono(w1: int, w2: int, ds: seq<int>, es: seq<int>)
    requires w1 <= w2
    requires |ds| == |es|
    requires forall k :: 0 <= k < |ds| ==> ds[k] <= es[k]
    ensures Back(w1, ds) <= Back(w2, es)
    decreases |ds|
  {
    if |ds| > 0 {
      // ? assert Max0(w1 + ds[0]) <= Max0(w2 + es[0]);
      // ? assert forall k :: 0 <= k < |ds[1..]| ==> ds[1..][k] <= es[1..][k];
      W1_mono(Max0(w1 + ds[0]), Max0(w2 + es[0]), ds[1..], es[1..]);   // ◀ W1
    }
  }
}
