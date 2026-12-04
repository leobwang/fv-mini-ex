/* Guide for M072 (Long walks repeat a vertex).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    piece of code rather than an `assert` shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M072_long_walks_repeat/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M072` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a flat edge list and its
sources; no graphs, no walks).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, sequences and slices, sets), and
induction with `{:induction false}` on a natural number (E017) and on a sequence prefix (E093).
*/
module M072Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // e: seq<(nat, nat)> is a flat edge list: e[k] is the pair (source, target) of edge k, and
  // e[k].0 its source. Sources(e) is the SET of sources: it peels off the LAST pair, like M020's
  // Sum. A set forgets order and repeats: two edges with the same source give one member.
  // Linked(E, p): each pair of neighbours (p[i], p[i + 1]) of the sequence p is in the edge set E.
  ghost function Sources(e: seq<(nat, nat)>): set<nat> {
    if |e| == 0 then {} else Sources(e[..|e| - 1]) + {e[|e| - 1].0}
  }

  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive function that builds a SET changes the CONTEXT only one level at a time:
  // the verifier unfolds Sources(e) once (the last pair's source is a member), but "every member
  // is the source of some pair" holds for all lengths, so it needs an induction: a lemma that
  // calls itself on the prefix e[..|e| - 1]. `{:induction false}` makes the call yours.
  lemma {:induction false} R1_members(e: seq<(nat, nat)>)
    ensures forall x :: x in Sources(e) ==> exists k :: 0 <= k < |e| && e[k].0 == x
    decreases |e|
  {
    if |e| > 0 {
      // ? assert e[|e| - 1].0 in Sources(e);
      // ? assert forall x :: x in Sources(e[..|e| - 1]) ==> exists k :: 0 <= k < |e| - 1 && e[k].0 == x;
      R1_members(e[..|e| - 1]);                         // ◀ R1
    }
  }
  // ? lemma R1_auto(e: seq<(nat, nat)>) ensures forall x :: x in Sources(e) ==> exists k :: 0 <= k < |e| && e[k].0 == x { }

  // R2 · the size `|S|` of a set. The CONTEXT holds a few size facts with no step: adding a value
  // that is absent adds one, removing a value that is present removes one. It never knows a
  // size from where the members lie: "every member is below n" does not give |S| <= n.
  lemma R2_sizes(S: set<nat>, x: nat, y: nat, n: nat)
    requires x !in S && y in S
    requires forall z :: z in S ==> z < n
  {
    // ? assert |S + {x}| == |S| + 1;
    // ? assert |S - {y}| == |S| - 1;
    // ? assert |S + {y}| == |S|;
    // ? assert |S| <= n;
  }

  // R3 · induction on the width of a range changes the CONTEXT: remove one end value (here lo)
  // from the set, call the lemma on the rest and the narrower range lo + 1 .. hi, and add the
  // value back: R2's "removing a present value removes one" closes the step. The measure is the
  // width hi - lo, not the set.
  lemma {:induction false} R3_range(S: set<nat>, lo: nat, hi: nat)
    requires lo <= hi
    requires forall z :: z in S ==> lo <= z < hi
    ensures |S| <= hi - lo
    decreases hi - lo
  {
    if lo < hi {
      // ? R3_range(S - {lo}, lo, hi);
      R3_range(S - {lo}, lo + 1, hi);                   // ◀ R3
    }
  }

  // R4 · a branch that cannot happen (proof by contradiction). To prove `exists z :: P(z)`,
  // split on its negation `forall z :: !P(z)`. In that branch, call lemmas until the facts clash:
  // the verifier then knows false, and the branch needs nothing more. On the other path the
  // negation is false, so the `exists` is known, and it was all the goal asked.
  lemma R4_outside(S: set<nat>, lo: nat, hi: nat)
    requires lo <= hi && |S| > hi - lo
    ensures exists z :: z in S && (z < lo || z >= hi)
  {
    if forall z :: z in S ==> lo <= z < hi {
      // ? assert false;
      R3_range(S, lo, hi);                              // ◀ R4
      // ? assert |S| <= hi - lo < |S|;
    }
  }

  // R5 · a segment of a sequence, p[i..j + 1], changes the CONTEXT with no step: its length is
  // j - i + 1, its first element p[i] and its last p[j], and a property defined by a `forall`
  // over neighbouring positions (Linked, the exercise's IsWalk) holds for it by itself.
  lemma R5_segment(E: set<(int, int)>, p: seq<int>, i: nat, j: nat)
    requires Linked(E, p) && i < j < |p|
  {
    // ? assert |p[i..j + 1]| == j - i + 1;
    // ? assert p[i..j + 1][0] == p[i] && p[i..j + 1][j - i] == p[j];
    // ? assert Linked(E, p[i..j + 1]);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: when no two pairs share a source, Sources(e) has one member per pair.
  // Induct on the prefix (R1). The last pair's source is new: R1's lemma on the prefix says
  // every member of Sources(e[..|e| - 1]) is an earlier pair's source, and those all differ
  // from it. Then R2's "adding an absent value adds one" gives the size.
  lemma {:induction false} W1_one_each(e: seq<(nat, nat)>)
    requires forall j, k :: 0 <= j < k < |e| ==> e[j].0 != e[k].0
    ensures |Sources(e)| == |e|
    decreases |e|
  {
    if |e| > 0 {
      W1_one_each(e[..|e| - 1]);                        // ◀ W1
      // ? assert e[|e| - 1].0 !in Sources(e[..|e| - 1]);
      R1_members(e[..|e| - 1]);                         // ◀ W1
      // ? assert |Sources(e)| == |Sources(e[..|e| - 1])| + 1;
    }
  }

  // W2 · R1 + R3: when every source is below n, Sources(e) has at most n members. R1's lemma
  // moves the bound from the pairs to the members of the set, then R3 with the range 0 .. n.
  lemma W2_at_most(e: seq<(nat, nat)>, n: nat)
    requires forall k :: 0 <= k < |e| ==> e[k].0 < n
    ensures |Sources(e)| <= n
  {
    R1_members(e);                                      // ◀ W2
    R3_range(Sources(e), 0, n);                         // ◀ W2
  }
}
