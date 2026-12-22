/* Guide for E139 (Untouched blocks survive a crash).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E139_untouched_block_survives_crash/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a row of lamps, no disk).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences and slices).
*/
module E139Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(ns) = the sum of the numbers in ns, peeled from the FRONT: ns[0] + Total(ns[1..]).
  // TotalUpto(ns, k) = the sum of the first k numbers only; it is not recursive.
  function Total(ns: seq<nat>): nat {
    if |ns| == 0 then 0 else ns[0] + Total(ns[1..])
  }

  function TotalUpto(ns: seq<nat>, k: nat): nat
    requires k <= |ns|
  {
    Total(ns[..k])
  }

  // Add(x, ns) = start from x and add ns[0], ns[1], ... in order. Like Apply in the exercise, the
  // running value is the FIRST parameter and it changes: Add(x, ns) is Add(x + ns[0], ns[1..]).
  function Add(x: nat, ns: seq<nat>): nat
    decreases ns
  {
    if |ns| == 0 then x else Add(x + ns[0], ns[1..])
  }

  // Run(l, ps) = a row of lamps l (l[j] true means lamp j is on) after pressing the buttons
  // ps[0], ps[1], ... in order; pressing button p flips lamp p.
  function Run(l: seq<bool>, ps: seq<nat>): seq<bool>
    requires forall i: nat :: i < |ps| ==> ps[i] < |l|
    ensures |Run(l, ps)| == |l|
    decreases ps
  {
    if |ps| == 0 then l else Run(l[ps[0] := !l[ps[0]]], ps[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_zeros(ns[1..]);` changes the CONTEXT: the lemma's own ensures
  // at ns[1..] becomes known (the induction hypothesis). The call must meet the lemma's requires
  // at ns[1..]: a `forall` over every element of ns gives that by itself (first probe). The call
  // sits under `if |ns| > 0` (ns[1..] needs a first element); the other path is the base case.
  // `{:induction false}` turns off Dafny's automatic induction, which would otherwise supply
  // this call by itself (and the step would teach nothing).
  lemma {:induction false} R1_zeros(ns: seq<nat>)
    requires forall i: nat :: i < |ns| ==> ns[i] == 0
    ensures Total(ns) == 0
  {
    if |ns| > 0 {
      // ? assert forall i: nat :: i < |ns[1..]| ==> ns[1..][i] == 0;
      // ? assert ns[0] == 0;
      // ? assert Total(ns[1..]) == 0;
      R1_zeros(ns[1..]);   // ◀ R1
    }
  }

  // R2 · `decreases ns` changes the GOAL LIST: every recursive call must make ns smaller, in
  // place of Dafny's default measure, the parameters in order (x first, then ns). Here the call
  // passes x + ns[0], which is not smaller than x, so the default measure fails. ns[1..] is
  // shorter than ns, so `decreases ns` holds. The line goes between the contract and the body.
  lemma {:induction false} R2_grows(x: nat, ns: seq<nat>)
    ensures Add(x, ns) >= x
    decreases ns   // ◀ R2
  {
    if |ns| > 0 {
      // ? assert Add(x, ns) == Add(x + ns[0], ns[1..]);
      R2_grows(x + ns[0], ns[1..]);
    }
  }

  // R3 · a lemma call on a prefix `R1_zeros(ns[..k]);` changes the CONTEXT: the lemma's ensures
  // at ns[..k] becomes known. Its requires at ns[..k] follow by themselves from the same facts
  // about all of ns (first probe). TotalUpto is not recursive, so it unfolds by itself (second
  // probe), and the call's ensures is then exactly the goal.
  lemma R3_prefix(ns: seq<nat>, k: nat)
    requires k <= |ns|
    requires forall i: nat :: i < |ns| ==> ns[i] == 0
    ensures TotalUpto(ns, k) == 0
  {
    // ? assert forall i: nat :: i < |ns[..k]| ==> ns[..k][i] == 0;
    // ? assert TotalUpto(ns, k) == Total(ns[..k]);
    R1_zeros(ns[..k]);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a lamp whose button is never pressed keeps its state. Induction on the
  // presses ps (R1): Run(l, ps) unfolds by itself to Run of the row after the first press, with
  // ps[1..]; call the lemma there. That row is a different row, not a smaller one, so the
  // measure is the presses (R2).
  lemma {:induction false} W1_unpressed(l: seq<bool>, ps: seq<nat>, j: nat)
    requires forall i: nat :: i < |ps| ==> ps[i] < |l|
    requires j < |l|
    requires forall i: nat :: i < |ps| ==> ps[i] != j
    ensures Run(l, ps)[j] == l[j]
    decreases ps                                         // ◀ W1
  {
    if |ps| > 0 {
      // ? assert Run(l, ps) == Run(l[ps[0] := !l[ps[0]]], ps[1..]);
      // ? assert l[ps[0] := !l[ps[0]]][j] == l[j];
      W1_unpressed(l[ps[0] := !l[ps[0]]], ps[1..], j);   // ◀ W1
    }
  }
}
