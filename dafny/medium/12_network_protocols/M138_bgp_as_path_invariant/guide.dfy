/* Guide for M138 (AS-path loop detection keeps BGP routes simple).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M138_bgp_as_path_invariant/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ASes, no adjacency, no network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive predicates, `if`, sequences and
slices `s[1..]`, `forall`).
*/
module M138Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two ways to say the same thing about a sequence of ints. Down(p) is checked one step at a
  // time, as a recursion: p[0] is above p[1], then the same for the rest p[1..]. Falls(p) is the
  // global description: every element is above every later one. Going from the first to the
  // second takes an induction along p.
  ghost predicate Down(p: seq<int>)
  {
    |p| <= 1 || (p[0] > p[1] && Down(p[1..]))
  }

  ghost predicate Falls(p: seq<int>)
  {
    forall i, j :: 0 <= i < j < |p| ==> p[i] > p[j]
  }

  // Hops(x, p): p is a walk that starts at x and ends at 0, in steps of 1 up or down. It has two
  // parameters, and the recursion passes p[1] for x: x does not get smaller, p does.
  ghost predicate Hops(x: int, p: seq<int>)
    decreases |p|
  {
    && |p| >= 1
    && p[0] == x
    && if |p| == 1 then x == 0 else (p[1] == x + 1 || p[1] == x - 1) && Hops(p[1], p[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `R1_falls(p[1..]);` changes the CONTEXT: the lemma's `ensures` at
  // the rest, Falls(p[1..]), becomes known (the induction hypothesis). With it and the step's own
  // check p[0] > p[1], Dafny gets Falls(p) by itself. `{:induction false}` keeps Dafny from
  // finding the hypothesis on its own, so the call is visibly the step.
  lemma {:induction false} R1_falls(p: seq<int>)
    requires Down(p)
    ensures Falls(p)
  {
    if |p| > 1 {
      // ? assert Falls(p[1..]);
      R1_falls(p[1..]);   // ◀ R1
    }
  }

  // R2 · `decreases |p|` changes the GOAL LIST. With no `decreases`, the measure is the parameters
  // in order, (x, p), and x comes first: the call passes p[1] for x, which need not be smaller.
  // `decreases |p|` says the path gets shorter, which it does. The same measure decides which
  // hypotheses automatic induction (no `{:induction false}`, empty body) may assume: only those
  // at smaller arguments, so with the default (y, q) it has none for (q[1], q[1..]).
  lemma {:induction false} R2_call(x: int, p: seq<int>)
    requires Hops(x, p)
    ensures p[|p| - 1] == 0
    decreases |p|   // ◀ R2
  {
    if |p| > 1 {
      R2_call(p[1], p[1..]);
    }
  }

  lemma R2_auto(y: int, q: seq<int>)
    requires Hops(y, q)
    ensures q[|q| - 1] == 0
    decreases |q|   // ◀ R2
  {
  }

  // R3 · `forall k | R(k) { L(k); }` changes the CONTEXT: it calls the lemma L at every k with
  // R(k) at once, and `forall k :: R(k) ==> (L's ensures at k)` becomes known. Here it turns
  // "every row is Down" into "every row Falls".
  lemma R3_all(t: seq<seq<int>>)
    requires forall k :: 0 <= k < |t| ==> Down(t[k])
    ensures forall k :: 0 <= k < |t| ==> Falls(t[k])
  {
    // ? assert forall k :: 0 <= k < |t| ==> Falls(t[k]);
    forall k | 0 <= k < |t| { R1_falls(t[k]); }   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: climbs. Climb(x, p) is a climb from x up to 10, built one step at a time:
  // [10] at the top, or x in front of a climb from p[1] when x < p[1]. Rising(x, p) is the
  // global description: it starts at x, ends at 10, and every element is below every later one.
  // A team is a list of start points and a climb from each. W1_climb proves Climb implies Rising
  // by induction (R1) on a decreasing |p| (R2); W1_team uses it for every member at once (R3).
  ghost predicate Climb(x: int, p: seq<int>)
    decreases |p|
  {
    && |p| >= 1
    && p[0] == x
    && if |p| == 1 then x == 10 else x < p[1] && Climb(p[1], p[1..])
  }

  ghost predicate Rising(x: int, p: seq<int>)
  {
    && |p| >= 1
    && p[0] == x
    && p[|p| - 1] == 10
    && (forall i, j :: 0 <= i < j < |p| ==> p[i] < p[j])
  }

  lemma {:induction false} W1_climb(x: int, p: seq<int>)
    requires Climb(x, p)
    ensures Rising(x, p)
    decreases |p|                          // ◀ W1
  {
    if |p| > 1 {
      W1_climb(p[1], p[1..]);              // ◀ W1
    }
  }

  datatype Team = Team(start: seq<int>, path: seq<seq<int>>)

  lemma W1_team(t: Team)
    requires |t.start| == |t.path|
    requires forall k :: 0 <= k < |t.path| ==> Climb(t.start[k], t.path[k])
    ensures forall k :: 0 <= k < |t.path| ==> Rising(t.start[k], t.path[k])
  {
    forall k | 0 <= k < |t.path| { W1_climb(t.start[k], t.path[k]); }   // ◀ W1
  }
}
