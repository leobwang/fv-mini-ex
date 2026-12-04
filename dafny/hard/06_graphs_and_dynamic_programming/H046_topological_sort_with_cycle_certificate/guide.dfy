/* Guide for H046 (Topological sort with a cycle certificate).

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
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H046_topological_sort_with_cycle_certificate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H046` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (an edge set of integer
pairs and number sequences; no adjacency matrix, no vertex numbering, no topological order).
Assumed: Dafny basics (methods, lemmas, `for` loops with invariants, sequences and slices, sets),
induction with `{:induction false}` (E093), and the counting lemmas of M072.
*/
module H046Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // E: set<(int, int)> is an edge set: (u, x) in E is an edge u -> x between integers.
  // Linked(E, p): each pair of neighbours (p[i], p[i + 1]) of the sequence p is an edge.
  // Loop(E, c): c is linked, has >= 2 entries, and ends where it starts.
  // Fed(E, S, x): some member u of the set S has an edge u -> x into x.
  // Vals(s): the SET of the values of s, peeling off the last entry (M072's Elems).
  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  ghost predicate Loop(E: set<(int, int)>, c: seq<int>) {
    |c| >= 2 && Linked(E, c) && c[0] == c[|c| - 1]
  }

  ghost predicate Fed(E: set<(int, int)>, S: set<int>, x: int) {
    exists u :: u in S && (u, x) in E
  }

  ghost function Vals(s: seq<int>): set<int> {
    if |s| == 0 then {} else Vals(s[..|s| - 1]) + {s[|s| - 1]}
  }

  // ==== Part R ===============================================================================

  // R1 · `S := S + {x}` in a loop builds a set whose size the verifier knows. Two invariants
  // change the GOAL LIST: membership (every member is below x, so x is new) and the size
  // |S| == x. Adding an absent value adds one to the size; adding a present one adds nothing.
  method R1_range(n: nat) returns (S: set<int>)
    ensures |S| == n
  {
    S := {};
    for x := 0 to n
      invariant forall y :: y in S ==> 0 <= y < x            // ◀ R1
      invariant |S| == x                                      // ◀ R1
    {
      // ? assert x !in S;
      S := S + {x};
    }
  }

  // R2 · `S := S - {v}` changes the CONTEXT: when v is a member, |S - {v}| == |S| - 1, and every
  // fact "for all y in S" still holds for the smaller set. A size above 0 (or a known member)
  // gives exists y :: y in S, so `var y :| y in S;` may pick one. Removing v may empty the set.
  lemma R2_remove(S: set<int>, v: int, n: nat)
    requires v in S && |S| == n
    requires forall y :: y in S ==> y < 100
  {
    // ? assert |S - {v}| == n - 1;
    // ? assert forall y :: y in S - {v} ==> y < 100;
    // ? assert exists y :: y in S;
    // ? assert exists y :: y in S - {v};
  }

  // R3 · a flag with two invariants changes the GOAL LIST of a search. `found` starts false and
  // becomes true at a hit. One invariant per value of the flag: when true, what the hit proved;
  // when false, that nothing scanned so far was a hit.
  method R3_flag(E: set<(int, int)>, S: set<int>, x: int, n: nat) returns (found: bool)
    requires forall u :: u in S ==> 0 <= u < n
    ensures found ==> Fed(E, S, x)
    ensures !found ==> forall u :: u in S ==> (u, x) !in E
  {
    found := false;
    for u := 0 to n
      invariant found ==> Fed(E, S, x)                                        // ◀ R3
      invariant !found ==> forall w :: w in S && w < u ==> (w, x) !in E       // ◀ R3
    {
      if u in S && (u, x) in E { found := true; }
    }
  }

  // R4 · a named predicate around an `exists` changes the CONTEXT it can grow. Written inline,
  // `forall y :: y in S ==> exists u :: u in S && (u, y) in E` is a matching loop: every member
  // gives a new member u, which gives another, and the verifier runs out of resource. Wrapped as
  // Fed(E, S, y), the `exists` opens only where Fed(E, S, y) is used for one y. A pick
  // `var u :| P(u);` knows P(u) and nothing more: leave a conjunct out and u may not have it.
  lemma R4_named(E: set<(int, int)>, S: set<int>, x: int)
    requires x in S
    requires forall y :: y in S ==> Fed(E, S, y)
  {
    // ? assert Fed(E, S, x);
    // ? assert exists u :: u in S && (u, x) in E;
    // ? var u :| u in S && (u, x) in E; assert Fed(E, S, u);
    // ? var u :| (u, x) in E; assert u in S;
  }
  // ? lemma {:induction false} R4_inline(E: set<(int, int)>, S: set<int>, x: int, k: nat) returns (c: seq<int>) requires x in S requires forall y :: y in S ==> exists u :: u in S && (u, y) in E ensures |c| == k + 1 && c[k] == x && Linked(E, c) decreases k { if k == 0 { c := [x]; } else { var u :| u in S && (u, x) in E; var d := R4_inline(E, S, u, k - 1); c := d + [x]; } }

  // R5 · a lemma with an out-parameter, `lemma L(..) returns (c: seq<int>)`, changes the GOAL
  // LIST: its ensures are proved about c, and a caller (`var d := L(..);`, or `c := L(..);`)
  // knows them about what it got. A lemma that calls itself builds the result by recursion, one
  // entry per call: the call on k - 1 gives a sequence of k entries, and `c := c + [x];` adds the
  // last one. Here: k + 1 entries ending at x, each at most x (the numbers x - k, …, x).
  lemma {:induction false} R5_down(x: int, k: nat) returns (c: seq<int>)
    ensures |c| == k + 1 && c[k] == x
    ensures forall i :: 0 <= i < |c| ==> c[i] <= x
    decreases k
  {
    if k == 0 {
      c := [x];
    } else {
      c := R5_down(x - 1, k - 1);
      // ? assert c[k - 1] == x - 1 && |c| == k;
      c := c + [x];                                         // ◀ R5
    }
  }

  // R5, called from a method (compiled code): the call is its own statement and its result
  // goes in a ghost variable. `var c := …` is accepted too: Dafny infers c is ghost from the
  // lemma call. The ensures are known about c right after the call.
  method R5_call(x: int)
  {
    ghost var c := R5_down(x, 2);
    // ? assert |c| == 3 && c[2] == x && c[0] <= x;
  }

  // R6 · a goal `exists c :: P(c)` needs the witness written down: `assert P(t);` puts the term
  // t in the CONTEXT, and the verifier then finds the `exists`. A segment p[i..j + 1] keeps
  // every property defined by a `forall` over neighbours (Linked) with no step.
  lemma R6_witness(E: set<(int, int)>, p: seq<int>, i: nat, j: nat)
    requires Linked(E, p) && i < j < |p| && p[i] == p[j]
    ensures exists c :: Loop(E, c)
  {
    // ? assert Linked(E, p[i..j + 1]);
    assert Loop(E, p[i..j + 1]);                            // ◀ R6
  }

  // R7 · counting values (M072) changes the CONTEXT one induction at a time. With no repeated
  // value, |Vals(s)| == |s|; a set inside lo .. hi - 1 has at most hi - lo members. Together: a
  // sequence of more than hi - lo values inside lo .. hi - 1 repeats one. ValsIn needs no step
  // (it keeps Dafny's automatic induction); the other two are yours to write.
  lemma ValsIn(s: seq<int>)
    ensures forall y :: y in Vals(s) ==> y in s
  {
  }

  lemma {:induction false} ValsCard(s: seq<int>)
    requires forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
    ensures |Vals(s)| == |s|
    decreases |s|
  {
    if |s| > 0 {
      ValsCard(s[..|s| - 1]);                               // ◀ R7
      ValsIn(s[..|s| - 1]);                                 // ◀ R7
    }
  }

  lemma {:induction false} CardRange(S: set<int>, lo: int, hi: int)
    requires lo <= hi && forall y :: y in S ==> lo <= y < hi
    ensures |S| <= hi - lo
    decreases hi - lo
  {
    if lo < hi {
      CardRange(S - {lo}, lo + 1, hi);                      // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: empty a set one member per round. |S| == n - k says a member is left while
  // k < n (R2's `exists`), and every round removes one (R2's size).
  method W1_drain(n: nat) returns (S: set<int>)
    ensures S == {}
  {
    S := R1_range(n);
    for k := 0 to n
      invariant |S| == n - k                                // ◀ W1
    {
      assert |S| > 0;
      var y :| y in S;
      S := S - {y};
    }
  }

  // W2 · R3 + R4: look for a member of S that is not fed from S. Outer loop over the candidates,
  // R3's flag search inside it, an early `return` at the first one that is not fed. The outer
  // invariant "every member below x is fed" uses the named Fed (R4).
  method W2_unfed(E: set<(int, int)>, S: set<int>, n: nat) returns (found: bool, v: int)
    requires forall u :: u in S ==> 0 <= u < n
    ensures found ==> v in S && forall u :: u in S ==> (u, v) !in E
    ensures !found ==> forall y :: y in S ==> Fed(E, S, y)
  {
    for x := 0 to n
      invariant forall y :: y in S && y < x ==> Fed(E, S, y)     // ◀ W2
    {
      if x in S {
        var fed := R3_flag(E, S, x, n);
        if !fed {
          // ? assert forall u :: u in S ==> (u, x) !in E;
          return true, x;
        }
      }
    }
    return false, 0;
  }

  // W3 · R6 + R7: a linked sequence of more than hi - lo values inside lo .. hi - 1 contains a
  // loop. Split on "no value repeats": that branch is impossible by R7's counting (the verifier
  // then knows false); after it, some p[i] == p[j] with i < j, picked by `:|`, and R6's witness.
  lemma W3_loop(E: set<(int, int)>, p: seq<int>, lo: int, hi: int)
    requires lo <= hi && |p| > hi - lo && Linked(E, p)
    requires forall i :: 0 <= i < |p| ==> lo <= p[i] < hi
    ensures exists c :: Loop(E, c)
  {
    if forall a, b :: 0 <= a < b < |p| ==> p[a] != p[b] {
      ValsIn(p);                                            // ◀ W3
      ValsCard(p);                                          // ◀ W3
      CardRange(Vals(p), lo, hi);                           // ◀ W3
    }
    assert exists a, b :: 0 <= a < b < |p| && p[a] == p[b];
    var i, j :| 0 <= i < j < |p| && p[i] == p[j];
    assert Loop(E, p[i..j + 1]);                            // ◀ W3
  }
}
