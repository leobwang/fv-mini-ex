/* Guide for H045 (Dijkstra on a dense graph).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H045_dijkstra_dense/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H045` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers and positions on a
number line: no graphs, no weight matrices, no paths between vertices, no distances d).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences, sets, ghost variables), E024 (`forall` statements), E060 (`break`), H013
(`while true` with a `decreases`), H005 (a `decreases` on a set's size), M068 (nested loops
restate the outer invariants), M072 (the set-size lemma below) and E094 (a front-recursive sum
past an append).
*/
module H045Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Dist(a, b): how far apart the positions a and b are on a number line.
  function Dist(a: int, b: int): nat {
    if a <= b then b - a else a - b
  }

  // Travel(q): the distance walked through the positions q[0], q[1], …, summed from the FRONT
  // (the first step, then the rest of the route), like the exercise's Weight.
  ghost function Travel(q: seq<int>): nat {
    if |q| <= 1 then 0 else Dist(q[0], q[1]) + Travel(q[1..])
  }

  // Walked(w): some route walks exactly w. The `exists` is wrapped in a named predicate.
  ghost predicate Walked(w: nat) {
    exists q :: |q| >= 1 && Travel(q) == w
  }

  // Size: a set whose members all lie in lo .. hi - 1 has at most hi - lo members (M072).
  lemma {:induction false} Size(S: set<nat>, lo: nat, hi: nat)
    requires lo <= hi
    requires forall z :: z in S ==> lo <= z < hi
    ensures |S| <= hi - lo
    decreases hi - lo
  {
    if lo < hi { Size(S - {lo}, lo + 1, hi); }
  }

  // ==== Part R ===============================================================================

  // R1 · a minimum scan with a sentinel changes the GOAL LIST: three invariants describe the
  // index m found so far. m starts at |a|, an index that is not a position ("none yet"). The
  // first says m stays a position or the sentinel; the second, that while m is the sentinel
  // every position scanned was used; the third, that a real m is unused and no larger than any
  // unused value scanned. After the loop the two cases give the two answers.
  method R1_scan(a: seq<int>, used: seq<bool>) returns (m: nat)
    requires |used| == |a|
    ensures m <= |a|
    ensures m == |a| ==> forall x :: 0 <= x < |a| ==> used[x]
    ensures m < |a| ==> !used[m] && forall x :: 0 <= x < |a| && !used[x] ==> a[m] <= a[x]
  {
    m := |a|;
    for v := 0 to |a|
      invariant m <= |a|                                                                 // ◀ R1
      invariant m == |a| ==> forall x :: 0 <= x < v ==> used[x]                         // ◀ R1
      invariant m < |a| ==> !used[m] && forall x :: 0 <= x < v && !used[x] ==> a[m] <= a[x]   // ◀ R1
    {
      if !used[v] && (m == |a| || a[v] < a[m]) { m := v; }
    }
  }

  // R2 · `while true` with `decreases n - |S|` changes the GOAL LIST. The loop's only exit is a
  // `break`, so Dafny can guess no measure: write one. Here each pass adds a new member m to the
  // ghost set S, so n - |S| goes down; it is >= 0 when the pass starts because the size lemma,
  // called on S + {m} (all below n), gives |S| + 1 <= n. After the loop, what held at the break
  // is known (the invariants are not checked there).
  method R2_take_all(n: nat) returns (used: seq<bool>)
    ensures |used| == n && forall x :: 0 <= x < n ==> used[x]
  {
    used := seq(n, _ => false);
    ghost var S: set<nat> := {};
    while true
      invariant |used| == n
      invariant forall x :: x in S ==> x < n
      invariant forall x :: 0 <= x < n ==> (x in S <==> used[x])
      decreases n - |S|                                     // ◀ R2
    {
      var m := 0;
      while m < n && used[m]
        invariant m <= n && forall x :: 0 <= x < m ==> used[x]
      {
        m := m + 1;
      }
      if m == n { break; }
      // ? assert |S| < n;
      Size(S + {m}, 0, n);                                  // ◀ R2
      used := used[m := true];
      S := S + {m};
    }
    // ? assert forall x :: 0 <= x < n ==> used[x];
  }

  // R3 · `{:trigger R[x]}` changes the CONTEXT: the fact is used only at an x for which a term
  // R[x] is in the proof. Dafny's own pick here is {a[x]} or {R[x]}: every read of a fires the
  // fact, which in a long loop with many reads of a runs out of resource. With the trigger
  // R[x], a goal that mentions a[x] but not R[x] (like Walked(a[x]), whose route is hidden in
  // an `exists`) needs one line that mentions R[x].
  method R3_auto(a: array<nat>, R: seq<seq<int>>)
    requires |R| == a.Length
    requires forall x :: 0 <= x < a.Length ==> |R[x]| >= 1 && Travel(R[x]) == a[x]
    ensures forall x :: 0 <= x < a.Length ==> Walked(a[x])
  {
    // ? assert forall x :: 0 <= x < a.Length ==> Walked(a[x]);
  }

  method R3_trigger(a: array<nat>, R: seq<seq<int>>)
    requires |R| == a.Length
    requires forall x {:trigger R[x]} :: 0 <= x < a.Length ==> |R[x]| >= 1 && Travel(R[x]) == a[x]
    ensures forall x :: 0 <= x < a.Length ==> Walked(a[x])
  {
    // ? assert forall y :: 0 <= y < a.Length ==> Walked(a[y]);
    forall x | 0 <= x < a.Length
      ensures Walked(a[x])
    {
      assert |R[x]| >= 1 && Travel(R[x]) == a[x];          // ◀ R3
    }
  }

  // R4 · a lemma with an out-parameter that calls itself on q[1..] changes the CONTEXT: the
  // call's `ensures` holds of the index it returns, but that index counts positions of q[1..].
  // Position j of q[1..] is position j + 1 of q, so add one before returning.
  lemma {:induction false} R4_cross(q: seq<int>) returns (k: nat)
    requires |q| >= 1 && q[0] >= 0 && q[|q| - 1] < 0
    ensures k + 1 < |q| && q[k] >= 0 && q[k + 1] < 0
    decreases |q|
  {
    if q[1] < 0 {
      k := 0;
    } else {
      k := R4_cross(q[1..]);
      // ? assert q[1..][k] == q[k + 1];
      k := k + 1;                                           // ◀ R4
    }
  }

  // R5 · `assert q[..k + 1][1..] == q[1..][..k];` changes the CONTEXT. Travel peels the FIRST
  // step, so Travel(q[..k + 1]) unfolds to the first step plus Travel(q[..k + 1][1..]), a slice
  // of a slice. To use a fact about q[1..] (an induction hypothesis, say), the verifier needs
  // that slice written as q[1..][..k]; the assert compares the two element by element.
  lemma R5_prefix(q: seq<int>, k: nat)
    requires 1 <= k < |q|
    ensures Travel(q[..k + 1]) == Dist(q[0], q[1]) + Travel(q[1..][..k])
  {
    // ? assert Travel(q[..k + 1]) == Dist(q[0], q[1]) + Travel(q[..k + 1][1..]);
    assert q[..k + 1][1..] == q[1..][..k];                  // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: take the indices of a in order of value, the least unused one each round.
  // The scan is R1, inline; the main loop is R2. The order is sorted by value because of one
  // invariant: every value taken so far is <= every value not yet taken, so the least unused
  // value is >= all of them.
  method W1_take_in_order(a: seq<int>) returns (order: seq<nat>)
    ensures forall i :: 0 <= i < |order| ==> order[i] < |a|
    ensures forall i, j :: 0 <= i < j < |order| ==> a[order[i]] <= a[order[j]]
    ensures forall x :: 0 <= x < |a| ==> x in order
  {
    var n := |a|;
    var used := seq(n, _ => false);
    ghost var S: set<nat> := {};
    order := [];
    while true
      invariant |used| == n
      invariant forall x :: x in S ==> x < n
      invariant forall x :: 0 <= x < n ==> (x in S <==> used[x])
      invariant forall i :: 0 <= i < |order| ==> order[i] < n && used[order[i]]
      invariant forall x :: 0 <= x < n && used[x] ==> x in order
      invariant forall i, j :: 0 <= i < j < |order| ==> a[order[i]] <= a[order[j]]
      invariant forall i, x :: 0 <= i < |order| && 0 <= x < n && !used[x] ==> a[order[i]] <= a[x]   // ◀ W1
      decreases n - |S|
    {
      var m := n;
      for v := 0 to n
        invariant m <= n
        invariant m == n ==> forall x :: 0 <= x < v ==> used[x]
        invariant m < n ==> !used[m] && forall x :: 0 <= x < v && !used[x] ==> a[m] <= a[x]
      {
        if !used[v] && (m == n || a[v] < a[m]) { m := v; }
      }
      if m == n { break; }
      Size(S + {m}, 0, n);                                  // ◀ W1
      used := used[m := true];
      S := S + {m};
      order := order + [m];
    }
  }

  // W2 · R4 + R5: a route that starts at a position >= 0 and ends below 0 walks at least 1.
  // Cut it where it crosses (R4) into the part up to the crossing and the part from it; the
  // second part starts with the crossing step, which is at least 1 long. The cut is a lemma by
  // induction on k with R5's assert; the suffix needs none, since q[1..][k - 1..] is q[k..]
  // to the verifier by itself. The forall statement proves it for every route, one at a time.
  lemma {:induction false} W2_split(q: seq<int>, k: nat)
    requires k < |q|
    ensures Travel(q) == Travel(q[..k + 1]) + Travel(q[k..])
    decreases k
  {
    if k > 0 {
      assert q[..k + 1][1..] == q[1..][..k];                // ◀ W2
      W2_split(q[1..], k - 1);                              // ◀ W2
    }
  }

  lemma W2_cross_costs()
    ensures forall q :: |q| >= 1 && q[0] >= 0 && q[|q| - 1] < 0 ==> Travel(q) >= 1
  {
    forall q | |q| >= 1 && q[0] >= 0 && q[|q| - 1] < 0
      ensures Travel(q) >= 1
    {
      var k := R4_cross(q);
      W2_split(q, k);                                       // ◀ W2
      // ? assert Travel(q[k..]) >= Dist(q[k], q[k + 1]);
    }
  }
}
