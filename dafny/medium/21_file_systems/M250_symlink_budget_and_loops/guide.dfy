/* Guide for M250 (Symlinks: ELOOP is a budget, not a cycle detector).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M250_symlink_budget_and_loops/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M250` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no paths, no links).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices,
datatypes).
*/
module M250Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ferry shuttles across a river. Ferry(n) is the shore it is at after n crossings, starting
  // West. Each crossing flips the shore, so the ferry is back West after every even number.
  datatype Shore = West | East

  function Other(s: Shore): Shore { if s == West then East else West }

  ghost function Ferry(n: nat): Shore
  {
    if n == 0 then West else Other(Ferry(n - 1))
  }

  // A round-robin ready queue: each time slice, the process at the front runs and goes to the
  // back. Turns(q, n) is the queue after n slices. Like the exercise's resolver, it recurses on a
  // REBUILT first argument, q[1..] + [q[0]], which is no shorter than q: `decreases n` says what
  // goes down.
  ghost function Turns(q: seq<string>, n: nat): seq<string>
    decreases n
  {
    if n == 0 || |q| == 0 then q else Turns(q[1..] + [q[0]], n - 1)
  }

  // A printer queue: each tick prints (removes) the front job. Left(q, t) is what is still queued
  // after t ticks. It stops early when the queue is empty, as the resolver stops at a file.
  ghost function Left(q: seq<string>, t: nat): seq<string>
  {
    if t == 0 || |q| == 0 then q else Left(q[1..], t - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call on n - 2, `if n >= 2 { R1_even(n - 2); }`, changes the CONTEXT:
  // the lemma's own `ensures` at n - 2 (the induction hypothesis) becomes known. A step of 2 fits
  // a property that repeats every two steps: the IH at n - 1 is about an odd n - 1, where the
  // lemma says nothing (the probe: its `requires` fails). `{:induction false}` turns off Dafny's
  // automatic induction, so the IH is known only through this call. The guard keeps n - 2 a nat;
  // the cases n == 0 (and n == 1, ruled out) need no call. The verifier unfolds Ferry two levels by
  // itself (the first probe), so Ferry(n) == Ferry(n - 2) needs no step.
  lemma {:induction false} R1_even(n: nat)
    requires n % 2 == 0
    ensures Ferry(n) == West
  {
    if n >= 2 {
      // ? assert Ferry(n) == Ferry(n - 2);
      // ? R1_even(n - 1);
      R1_even(n - 2);     // ◀ R1
    }
  }

  // R2 · a sequence-identity assert `assert ["vi", "ed"][1..] + ["vi"] == ["ed", "vi"];` changes
  // the CONTEXT: an equation between two sequences becomes known. The verifier unfolds Turns two
  // levels by itself (the first probe: it reaches Turns at n - 2 on the queue as rebuilt), so the
  // number of unfoldings is not what is missing. What is missing is that this rebuilt queue IS
  // ["ed", "vi"] (the second probe fails): two sequences are proved equal only when an `==`
  // between them is asked for. The assert asks, for the queue the LAST slice builds; afterwards
  // the two calls of Turns have equal arguments. The identity for the first slice,
  // ["ed", "vi"][1..] + ["ed"] == ["vi", "ed"], does not help: the verifier already handles it.
  lemma R2_identity(n: nat)
    requires n >= 2
    ensures Turns(["ed", "vi"], n) == Turns(["ed", "vi"], n - 2)
  {
    // ? assert Turns(["ed", "vi"], n) == Turns(["vi", "ed"][1..] + ["vi"], n - 2);
    // ? assert Turns(["ed", "vi"], n) == Turns(["ed", "vi"], n - 2);
    assert ["vi", "ed"][1..] + ["vi"] == ["ed", "vi"];     // ◀ R2
  }

  // R3 · an induction where BOTH arguments shrink, `R3_drain(q[1..], t - 1)`, changes the CONTEXT:
  // the IH at the shorter queue and the smaller budget. One tick prints one job, so the budget
  // and the queue go down together, and the threshold in the `ensures` (t >= |q|) holds for
  // (q, t) exactly when it holds for (q[1..], t - 1): the IH is the same statement, one step on.
  // The guard `|q| > 0 && t > 0` is the case where Left takes a step; in the other cases Left
  // stops and the `ensures` holds by unfolding once. Without `{:induction false}` Dafny proves
  // this lemma by itself, and toggling the step would show nothing.
  lemma {:induction false} R3_drain(q: seq<string>, t: nat)
    ensures |Left(q, t)| == (if t >= |q| then 0 else |q| - t)
  {
    // ? if t > 0 { R3_drain(q[1..], t - 1); }
    // ? if |q| > 0 { R3_drain(q[1..], t - 1); }
    if |q| > 0 && t > 0 { R3_drain(q[1..], t - 1); }     // ◀ R3
  }

  // R4 · calling a general lemma at a value, `R3_drain(q, 10);`, changes the CONTEXT: its
  // `ensures` becomes known at THOSE arguments only. A conclusion at t and one at 10 need two
  // calls. On literal arguments the verifier computes a recursive function by itself (the last
  // probe), so a lemma's `requires` on a literal instance usually needs no step; on a symbolic q
  // it computes nothing (the first probe).
  lemma R4_twice(q: seq<string>, t: nat)
    requires |q| == 3
    ensures |Left(q, t)| == (if t >= 3 then 0 else 3 - t)
    ensures |Left(q, 10)| == 0
  {
    // ? assert |Left(q, 10)| == 0;
    R3_drain(q, t);       // ◀ R4
    R3_drain(q, 10);      // ◀ R4
    // ? assert Left(["lp", "scan"], 1) == ["scan"];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: after an even number of slices the queue is as it started, after an odd number
  // it is swapped. Induction with a step of 2, the length of the cycle (R1), and one identity for
  // the queue the second slice builds, so that the IH at n - 2 applies (R2). The base cases
  // n == 0 and n == 1 need no step.
  lemma {:induction false} W1_swap(n: nat)
    ensures Turns(["ed", "vi"], n) == (if n % 2 == 0 then ["ed", "vi"] else ["vi", "ed"])
  {
    if n >= 2 {
      assert ["vi", "ed"][1..] + ["vi"] == ["ed", "vi"];     // ◀ W1
      W1_swap(n - 2);                                        // ◀ W1
    }
  }
}
