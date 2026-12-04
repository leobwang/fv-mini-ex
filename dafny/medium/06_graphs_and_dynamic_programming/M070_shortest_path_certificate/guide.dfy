/* Guide for M070 (Shortest-path certificate).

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
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M070_shortest_path_certificate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M070` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an edge set on the integers,
no adjacency lists, no distance table).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, sequences and slices `s[..k]`), walk
induction on the prefix (E093), lemmas with an out-parameter (E048) and `:|` (E026).
*/
module M070Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sequences of ints, with properties stated by a `forall` over the positions i, i + 1:
  //   Slow(p)        = each element is at most one more than the one before it;
  //   Linked(E, p)   = each pair of neighbours (p[i], p[i + 1]) is an edge in the edge set E.
  // Climb(E): every edge (a, b) of E goes up by 0 or 1.
  // HasBelow(E, D, k): some j in the set D with 0 <= j < k has an edge (j, k). It is a NAMED
  // predicate around an `exists`, like the exercise's HasParent.
  // Grounded(E, D): every positive k in D has such a j.
  ghost predicate Slow(p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> p[i + 1] <= p[i] + 1
  }

  ghost predicate Linked(E: set<(int, int)>, p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> (p[i], p[i + 1]) in E
  }

  ghost predicate Climb(E: set<(int, int)>) {
    forall a, b :: (a, b) in E ==> a <= b <= a + 1
  }

  ghost predicate HasBelow(E: set<(int, int)>, D: set<int>, k: int) {
    exists j :: 0 <= j < k && j in D && (j, k) in E
  }

  ghost predicate Grounded(E: set<(int, int)>, D: set<int>) {
    forall k :: k in D && k > 0 ==> HasBelow(E, D, k)
  }

  // ==== Part R ===============================================================================

  // R1 · walk induction with a bound that counts steps. The call on the prefix p[..|p| - 1]
  // changes the CONTEXT: the lemma's ensures at the prefix becomes known, and the prefix is one
  // element shorter, so the bound it gives has |p| - 2 where the goal has |p| - 1. The last pair
  // adds at most 1, which closes the gap. Guard the call with `if |p| > 1` (E093).
  // `{:induction false}`: the call is yours.
  lemma {:induction false} R1_slow(p: seq<int>)
    requires |p| >= 1 && Slow(p)
    ensures p[|p| - 1] <= p[0] + |p| - 1
    decreases |p|
  {
    if |p| > 1 {
      // ? assert p[|p| - 2] <= p[0] + |p| - 2;
      R1_slow(p[..|p| - 1]);                         // ◀ R1
      // ? assert p[|p| - 2] <= p[0] + |p| - 2 && p[|p| - 1] <= p[|p| - 2] + 1;
    }
  }

  // R2 · a lemma with an out-parameter that calls itself: `var q := L(smaller);` changes the
  // CONTEXT (L's ensures about the smaller argument and q become known: the induction
  // hypothesis, about a value the lemma built), and adds the GOAL that the call lowers the
  // lemma's `decreases` measure. Here the argument goes UP (k + 1), so the default measure (the
  // parameter k) fails; `decreases 100 - k` is the measure that goes down. The measure may be
  // any expression, such as the exercise's dist[v]: the call must make it smaller, and it must
  // be >= 0 where the call is made.
  lemma {:induction false} R2_up(k: int) returns (p: seq<int>)
    requires k <= 100
    ensures |p| == 101 - k && p[0] == k && p[|p| - 1] == 100
    decreases 100 - k                                // ◀ R2
  {
    if k == 100 {
      p := [100];
    } else {
      // ? var r := R2_up(k);
      var q := R2_up(k + 1);
      // ? assert |q| == 100 - k && q[|q| - 1] == 100;
      p := [k] + q;
    }
  }

  // R3 · `x :| P(x);` changes the GOAL, then the CONTEXT: first `exists x :: P(x)` must be known,
  // then P(x) is known and nothing else. Here the exists comes from Grounded, a `forall` whose
  // body is the named predicate HasBelow: the verifier instantiates it at k (k in D is a term it
  // has) and unfolds HasBelow, but only where the forall's guard holds: k > 0 is known, m > 0 is
  // not (the probes on m). In the exercise the guard is v != s, which a case split supplies.
  // The first line gives j a start value, so the `:|` can be toggled alone.
  lemma R3_pick(E: set<(int, int)>, D: set<int>, k: int, m: int) returns (j: int)
    requires Grounded(E, D) && k in D && k > 0 && m in D
    ensures 0 <= j < k && j in D && (j, k) in E
  {
    j := 0;
    // ? assert HasBelow(E, D, k);
    // ? assert exists i :: 0 <= i < k && i in D && (i, k) in E;
    // ? var i :| 0 <= i < m && i in D && (i, m) in E;
    // ? assert m > 0 ==> HasBelow(E, D, m);
    j :| 0 <= j < k && j in D && (j, k) in E;        // ◀ R3
    // ? assert j == k - 1;
  }

  // R4 · appending one element, `q + [k]`, changes the CONTEXT with no step: the verifier knows
  // |q + [k]| == |q| + 1, the elements of q in their places and k last. So a property defined by
  // a `forall` over neighbours (Linked here, IsWalk in the exercise) holds for q + [k] by itself
  // once the new last pair (q[|q| - 1], k) is an edge. The first element stays q[0]. Putting k in
  // FRONT does not keep it: the new first pair is (k, q[0]).
  lemma R4_append(E: set<(int, int)>, q: seq<int>, k: int)
    requires |q| >= 1 && Linked(E, q) && (q[|q| - 1], k) in E
  {
    // ? assert Linked(E, q + [k]);
    // ? assert (q + [k])[0] == q[0];
    // ? assert Linked(E, [k] + q);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 with an edge set: a sequence that follows the edges of E, where every edge goes up by
  // 0 or 1, ends between its first element and its first element plus its number of steps.
  // Induction on the prefix (R1); the last edge is one use of Climb, which the verifier makes by
  // itself.
  lemma {:induction false} W1_climb(E: set<(int, int)>, p: seq<int>)
    requires Climb(E) && |p| >= 1 && Linked(E, p)
    ensures p[0] <= p[|p| - 1] <= p[0] + |p| - 1
    decreases |p|
  {
    if |p| > 1 {
      W1_climb(E, p[..|p| - 1]);                     // ◀ W1
      // ? assert (p[|p| - 2], p[|p| - 1]) in E;
    }
  }

  // W2 · R2 + R3 + R4: build a sequence that follows E from 0 up to k, inside D. k == 0: the
  // one-element sequence [0]. k > 0: pick an edge (j, k) from below (R3), build the sequence up to
  // j by the recursive call (R2: j < k lowers the measure k), and append k (R4).
  // The first line gives p a start value, so the append can be toggled alone.
  lemma {:induction false} W2_chain(E: set<(int, int)>, D: set<int>, k: int) returns (p: seq<int>)
    requires Grounded(E, D) && k in D && k >= 0
    ensures |p| >= 1 && p[0] == 0 && p[|p| - 1] == k && Linked(E, p)
    decreases k
  {
    p := [0];
    if k > 0 {
      var j :| 0 <= j < k && j in D && (j, k) in E;
      var q := W2_chain(E, D, j);
      // ? assert q[|q| - 1] == j && (j, k) in E;
      p := q + [k];                                  // ◀ W2
    }
  }
}
