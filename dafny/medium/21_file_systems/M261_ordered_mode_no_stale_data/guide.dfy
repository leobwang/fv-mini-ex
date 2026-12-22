/* Guide for M261 (Ordered mode never exposes stale data).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M261_ordered_mode_no_stale_data/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M261` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no disks, no blocks, no writes).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences and slices, recursion).
*/
module M261Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An elevator starts at floor f and makes a planned list of moves ms (+3 = up three floors,
  // -1 = down one). Ride(f, ms) is the floor after all the moves, taken FRONT to back: it does
  // ms[0], then calls itself on the rest ms[1..] from the new floor.
  ghost function Ride(f: int, ms: seq<int>): int
    decreases ms
  {
    if |ms| == 0 then f else Ride(f + ms[0], ms[1..])
  }

  // Stop(f, ms, k) is the floor after only the first k moves: the elevator stopped part-way.
  ghost function Stop(f: int, ms: seq<int>, k: nat): int
    requires k <= |ms|
  {
    Ride(f, ms[..k])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call whose FIRST argument changes, with `decreases ms`, changes the GOAL
  // LIST. The call R1_up(f + ms[0], ms[1..]) is the induction hypothesis for the rest of the moves
  // from the new floor. Without a `decreases`, Dafny measures the parameters in order, f first, and
  // f + ms[0] is not smaller, so the call has a termination goal it cannot prove. `decreases ms`
  // (ms[1..] is a slice of ms) names what does get smaller. `{:induction false}` turns off Dafny's
  // automatic induction, so the hypothesis is known only through the call.
  lemma {:induction false} R1_up(f: int, ms: seq<int>)
    requires forall i: nat :: i < |ms| ==> ms[i] >= 0
    ensures Ride(f, ms) >= f
    decreases ms                       // ◀ R1
  {
    if |ms| > 0 {
      R1_up(f + ms[0], ms[1..]);       // ◀ R1
    }
  }

  // R2 · `assert s[..k][1..] == s[1..][..k - 1];` changes the CONTEXT. Stop(f, ms, k) unfolds to
  // Ride on ms[..k], and Ride peels off the FIRST move, which leaves ms[..k][1..]. That is the same
  // sequence as ms[1..][..k - 1], the first k - 1 moves of the rest, but the verifier does not see
  // it by itself (the probes: it knows the length and the first element). The assert makes it
  // compare the two element by element; afterwards Stop part-way through ms is Stop part-way
  // through the rest of the moves, from the floor after the first.
  lemma R2_peel(f: int, ms: seq<int>, k: nat)
    requires 0 < k <= |ms|
    ensures Stop(f, ms, k) == Stop(f + ms[0], ms[1..], k - 1)
  {
    // ? assert |ms[..k][1..]| == k - 1;
    // ? assert ms[..k][0] == ms[0];
    assert ms[..k][1..] == ms[1..][..k - 1];     // ◀ R2
  }

  // R3 · a stepping-stone `assert Ride(f, ms[..1]) == f + ms[0];` changes the CONTEXT. Stop is not
  // recursive, so Stop(f, ms, 1) unfolds to Ride(f, ms[..1]) by itself (the probe). But Ride on a
  // one-move plan must unfold TWICE (one move, then the empty rest), and Ride reached only through
  // Stop's body unfolds once. Written directly in an assert, the Ride term unfolds twice; after
  // the assert the fact is known, and Stop(f, ms, 1) follows.
  lemma R3_first(f: int, ms: seq<int>)
    requires |ms| > 0
    ensures Stop(f, ms, 1) == f + ms[0]
  {
    // ? assert Stop(f, ms, 1) == Ride(f, ms[..1]);
    // ? assert Stop(f, ms, 1) == f + ms[0];
    assert Ride(f, ms[..1]) == f + ms[0];        // ◀ R3
  }

  // R4 · a lemma call at each point of a fixed plan changes the CONTEXT. A call adds the lemma's
  // `ensures` at the arguments given, and only there. To know the floor at every stop
  // k = 0, 1, 2 of the plan [3, -1], pin each stop down with calls at literal arguments: stop 0
  // needs none (Ride of the empty prefix is f), stop 1 is R3, stop 2 is R2 (stop 1 of the rest)
  // and then R3 on the rest. With every stop known, the verifier splits k <= 2 into the three cases
  // by itself: no `if k == 0 … else …` is needed.
  lemma R4_every_stop(f: int, ms: seq<int>, k: nat)
    requires ms == [3, -1] && k <= 2
    ensures Stop(f, ms, k) >= f
  {
    // ? assert Stop(f, ms, 0) == f;
    // ? assert Stop(f, ms, 1) == f + 3;
    R3_first(f, ms);                   // ◀ R4
    R2_peel(f, ms, 2);                 // ◀ R4
    R3_first(f + ms[0], ms[1..]);      // ◀ R4
  }

  // R5 · a lemma with `returns (k: nat)` changes the GOAL LIST: its `ensures` mention k, so the body
  // must give k a value that makes them true, and the goals are checked at that value. That is how
  // a lemma proves "there is a k such that …" with the value in hand: the verifier never searches
  // for k itself. Here the elevator must reach f + 2 with one move. k := 0 (the placeholder
  // a stub uses) is wrong (the probe); k := 2 is the choice.
  lemma R5_pick(f: int) returns (k: nat)
    ensures k < 4 && Ride(f, [k]) == f + 2
  {
    k := 0;
    // ? assert Ride(f, [k]) == f + 2;
    k := 2;                            // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: one more move at the END of the plan, written with `+` instead of a prefix.
  // Ride peels from the front, so the proof is an induction on ms (R1). The step case peels ms[0]
  // off ms + [m], and needs the R2-style fact that what is left is ms[1..] + [m]. The base case
  // needs no step: Ride(f, ms + [m]) is written directly in the `ensures`, not reached through a
  // wrapper such as Stop, so its two unfoldings happen by themselves (the probe; compare R3).
  lemma {:induction false} W1_snoc(f: int, ms: seq<int>, m: int)
    ensures Ride(f, ms + [m]) == Ride(f, ms) + m
    decreases ms                                     // ◀ W1
  {
    if |ms| == 0 {
      // ? assert Ride(f, ms + [m]) == f + m;
    } else {
      assert (ms + [m])[1..] == ms[1..] + [m];       // ◀ W1
      W1_snoc(f + ms[0], ms[1..], m);                // ◀ W1
    }
  }

  // W2 · R4 + R5: the same two moves in the other order, [-1, 3], dip below the starting floor at
  // stop 1. The lemma returns that stop (R5) and pins its floor down with one call (R4). Stop 2 is
  // back above f, so returning it fails (the probe). Compare R4: [3, -1] never goes below f.
  lemma W2_dip(f: int) returns (k: nat)
    ensures k <= 2 && Stop(f, [-1, 3], k) < f
  {
    k := 1;
    // ? k := 2;
    R3_first(f, [-1, 3]);              // ◀ W2
  }
}
