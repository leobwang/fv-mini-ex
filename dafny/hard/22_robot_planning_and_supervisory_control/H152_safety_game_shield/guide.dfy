/* Guide for H152 (Solve a safety game, then shield an agent).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/22_robot_planning_and_supervisory_control/H152_safety_game_shield/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H152` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (software packages and radio
channels, not game states and actions).
Assumed: Dafny basics (methods, functions, lemmas, `requires`/`ensures`, `while` and `for` loops
with invariants, sequences, sets with `|S|` for their size, and `forall`/`exists` in specs).
*/
module H152Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Packages are numbers 0, 1, 2, … .
  // mirrors[p] lists the servers that host package p; up is the set of servers that are online.
  // deps[p] is the set of packages that package p needs. Closed(deps, C): every package of C is a
  // real package (p < |deps|) and has all its dependencies inside C, so C can be installed alone.
  // noise[c] is the noise level on radio channel c; channel c is clear when noise[c] <= cap.
  // AnyClear(noise, cap): some channel is clear. Both predicates are ghost: they quantify, and
  // only specs use them.
  ghost predicate Closed(deps: seq<set<nat>>, C: set<nat>)
  {
    forall p :: p in C ==> p < |deps| && deps[p] <= C
  }

  ghost predicate AnyClear(noise: seq<int>, cap: int)
  {
    exists c :: 0 <= c < |noise| && noise[c] <= cap
  }

  // ==== Part R ===============================================================================

  // R1 · `set p | p in S && exists k :: lo <= k < hi && P(p, k)` (a set comprehension with a
  // bounded exists inside) changes the CONTEXT: p is a member exactly when p is in S and some k
  // in lo .. hi - 1 satisfies P. Compiled code may compute it, because p ranges over the finite
  // set S and k over an integer range. Its condition is checked like any expression: an index
  // inside it must be in range for every p in S, which is what the requires gives.
  function R1_fetchable(mirrors: seq<seq<nat>>, S: set<nat>, up: set<nat>): (F: set<nat>)
    requires forall p :: p in S ==> p < |mirrors|                     // ◀ R1
    ensures forall p :: p in F <==> p in S && exists k :: 0 <= k < |mirrors[p]| && mirrors[p][k] in up
  {
    set p | p in S && exists k :: 0 <= k < |mirrors[p]| && mirrors[p][k] in up
  }

  method R1_use(mirrors: seq<seq<nat>>, S: set<nat>, up: set<nat>, p: nat)
    requires forall q :: q in S ==> q < |mirrors|
    requires p in S && |mirrors[p]| > 0 && mirrors[p][0] in up
  {
    var F := R1_fetchable(mirrors, S, up);
    // ? assert p in F;
    // ? assert F <= S;
  }

  // R2 · `while true` with `decreases S` (S a set) changes the GOAL LIST. A `while true` loop has
  // no guard to guess a measure from, so you write one. A set measure goes down when the new set
  // is a PROPER subset of the old one (S' < S). The loop is left only by `return`. Dafny also
  // knows, at the loop head, that S is a subset of its value on entry, with no invariant: that is
  // the "measure at most its entry value" fact, for a set.
  method R2_halve(S0: set<nat>) returns (S: set<nat>)
    ensures S <= S0
    ensures forall x :: x in S ==> x / 2 in S
  {
    S := S0;
    while true
      decreases S                                                     // ◀ R2
    {
      // ? assert S <= S0;
      var S' := set x | x in S && x / 2 in S;
      if S' == S { return; }
      // ? assert S' < S;
      // ? assert |S'| < |S|;
      S := S';
    }
  }

  // R3 · an invariant that quantifies over SETS, `invariant forall C :: Good(C) ==> C <= S`,
  // changes the GOAL LIST: it says that no good set C ever loses a member, whatever C is. It
  // holds at the start when S starts as everything allowed, and one pass keeps it when the pass
  // removes only elements that no good C contains.
  ghost predicate Avoids(C: set<nat>, bad: seq<nat>)
  {
    forall j :: 0 <= j < |bad| ==> bad[j] !in C
  }

  method R3_remove(S0: set<nat>, bad: seq<nat>) returns (S: set<nat>)
    ensures forall C :: C <= S0 && Avoids(C, bad) ==> C <= S
  {
    S := S0;
    for i := 0 to |bad|
      invariant forall C :: C <= S0 && Avoids(C, bad) ==> C <= S      // ◀ R3
    {
      S := S - {bad[i]};
    }
  }

  // R4 · a recursive search function changes the GOAL LIST twice. `decreases |v| - k` gives the
  // termination goal a measure: k goes up, so |v| - k goes down (the default measure, the
  // parameters in order, does not). `requires exists i :: k <= i < |v| && …` promises that a
  // hit exists from k on: it keeps v[k] in range, gives the ensures something to find, and holds
  // again at the recursive call, because the promised i is not k when v[k] is not a hit.
  function R4_find(v: seq<int>, cap: int, k: nat): (j: nat)
    requires k <= |v|
    requires exists i :: k <= i < |v| && v[i] <= cap                  // ◀ R4
    ensures k <= j < |v| && v[j] <= cap
    decreases |v| - k                                                 // ◀ R4
  {
    if v[k] <= cap then k
    else
      // ? assert exists i :: k + 1 <= i < |v| && v[i] <= cap;
      R4_find(v, cap, k + 1)
  }

  // R5 · a `for` loop inside a lemma, with `assert x[i] in S;` in its body, changes the CONTEXT.
  // The loop is an induction along the sequence: the invariant "every element up to i is in S"
  // is kept one index at a time. The requires about step i is a forall, and the verifier uses
  // it only at terms it has seen. Writing `xs[i] in S` (already known from the invariant at
  // j = i) puts that term into the proof, so the requires is used at i.
  function Near(S: set<int>, x: int): set<int>
  {
    set y | y in S && x - 2 <= y <= x + 2
  }

  lemma R5_patrol(S: set<int>, xs: seq<int>)
    requires |xs| >= 1 && xs[0] in S
    requires forall i :: 0 <= i < |xs| - 1 && xs[i] in S ==> xs[i + 1] in Near(S, xs[i])
    ensures forall i :: 0 <= i < |xs| ==> xs[i] in S
  {
    for i := 0 to |xs| - 1
      invariant forall j :: 0 <= j <= i ==> xs[j] in S                // ◀ R5
    {
      assert xs[i] in S;                                              // ◀ R5
      // ? assert xs[i + 1] in S;
    }
  }

  // R6 · a lemma that calls itself on smaller sets, after `var x :| x in A;`, changes the
  // CONTEXT: it is an induction on the size of a set. Dafny knows only a few size facts by
  // itself (|A - {x}| == |A| - 1 when x is in A); a size bound between two different sets needs
  // a step: `assert B == A + (B - A);` when A <= B, such a lemma for sets like these.
  // `var x :| x in A;` names one member (A is not empty in that branch); the recursive call is
  // the induction hypothesis on A - {x}, and its requires must hold there.
  // Here: if doubling sends every member of A into B, then A has at most as many members as B.
  lemma R6_doubles(A: set<nat>, B: set<nat>)
    requires forall x :: x in A ==> 2 * x in B
    ensures |A| <= |B|
  {
    if A != {} {
      var x :| x in A;
      // ? assert |B - {2 * x}| == |B| - 1;
      // ? assert forall y :: y in A - {x} ==> 2 * y in B - {2 * x};
      R6_doubles(A - {x}, B - {2 * x});                               // ◀ R6
    }
  }

  // R7 · a loop counter tied to the work done, with two invariants, changes the GOAL LIST.
  // `invariant S == Strip(S0, bad, i)` says S is a ghost function of the counter: the verifier
  // unfolds Strip(S0, bad, i + 1) one level by itself, so one pass keeps it. `invariant |S| + r
  // <= |S0|` makes a second counter r pay with the size of S: r goes up only when S loses a
  // member, so r can never pass |S0|. Without them, what the loop did is forgotten after it.
  // Strip(S, bad, k): S with bad[0], …, bad[k - 1] removed.
  ghost function Strip(S: set<nat>, bad: seq<nat>, k: nat): set<nat>
    requires k <= |bad|
  {
    if k == 0 then S else Strip(S, bad, k - 1) - {bad[k - 1]}
  }

  method R7_strip(S0: set<nat>, bad: seq<nat>) returns (S: set<nat>, r: nat)
    ensures S == Strip(S0, bad, |bad|)
    ensures r <= |S0|
  {
    S, r := S0, 0;
    for i := 0 to |bad|
      invariant S == Strip(S0, bad, i)                                // ◀ R7
      invariant |S| + r <= |S0|                                       // ◀ R7
    {
      if bad[i] in S {
        // ? assert |S - {bad[i]}| == |S| - 1;
        r := r + 1;
      }
      S := S - {bad[i]};
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the largest set of packages inside avail that can be installed alone.
  // Start from every available real package; each pass keeps the packages whose dependencies are
  // all still in S (a comprehension, R1), until nothing changes (R2). The invariant: no closed
  // set inside avail ever loses a package (R3). At the fixpoint, every package in S has its
  // dependencies in S, which is Closed(deps, S): the verifier sees that by itself.
  method W1_installable(deps: seq<set<nat>>, avail: set<nat>) returns (S: set<nat>)
    ensures S <= avail && Closed(deps, S)
    ensures forall C :: C <= avail && Closed(deps, C) ==> C <= S
  {
    S := set p | p in avail && p < |deps|;
    while true
      invariant forall C :: C <= avail && Closed(deps, C) ==> C <= S  // ◀ W1
      decreases S                                                     // ◀ W1
    {
      // ? assert forall p :: p in S ==> p < |deps|;
      var S' := set p | p in S && deps[p] <= S;
      if S' == S { return; }
      S := S';
    }
  }

  // W2 · R4 + a requires that the caller must establish: pick a radio channel. Keep the
  // requested channel c when it is clear; otherwise search from channel 0 (R4). The search's
  // requires (a clear channel from 0 on) is AnyClear, so W2 must require AnyClear itself.
  function W2_pick(noise: seq<int>, cap: int, c: nat): (d: nat)
    requires c < |noise|
    requires AnyClear(noise, cap)                                     // ◀ W2
    ensures d < |noise| && noise[d] <= cap
    ensures noise[c] <= cap ==> d == c
  {
    if noise[c] <= cap then c else R4_find(noise, cap, 0)
  }
}
