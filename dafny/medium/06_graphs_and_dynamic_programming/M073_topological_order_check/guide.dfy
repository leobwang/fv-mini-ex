/* Guide for M073 (Topological order check).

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
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M073_topological_order_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lists of numbers, no graphs,
no adjacency lists, no walks).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays and
`new`, sequences, slices, `x in s`), and induction on a sequence by dropping its last element
(E093).
*/
module M073Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s: seq<nat> is a list of numbers, n a bound.
  //   Below(s, n)    = every entry of s is < n, so it can index an array of length n;
  //   Unique(s)      = no entry occurs twice;
  //   Covers(s, n)   = every number v < n occurs in s.
  // With all three and |s| == n, s lists 0..n-1 in some order.
  //   Where(s, v)    = SOME position k with s[k] == v (a ghost function, R5).
  //   StrictUp(p)    = each element of the int list p is < the next one;
  //   Rising(s, p)   = every element of p occurs in s, and each one's position in s (Where) is
  //                    below the next one's.
  ghost predicate Below(s: seq<nat>, n: nat) {
    forall k :: 0 <= k < |s| ==> s[k] < n
  }

  ghost predicate Unique(s: seq<nat>) {
    forall a, b :: 0 <= a < b < |s| ==> s[a] != s[b]
  }

  ghost predicate Covers(s: seq<nat>, n: nat) {
    forall v :: 0 <= v < n ==> v in s
  }

  ghost function Where(s: seq<nat>, v: nat): nat
    requires v in s
  {
    var k :| 0 <= k < |s| && s[k] == v; k
  }

  ghost predicate StrictUp(p: seq<int>) {
    forall i :: 0 <= i < |p| - 1 ==> p[i] < p[i + 1]
  }

  ghost predicate Rising(s: seq<nat>, p: seq<nat>) {
    (forall i :: 0 <= i < |p| ==> p[i] in s) &&
    (forall i :: 0 <= i < |p| - 1 ==> Where(s, p[i]) < Where(s, p[i + 1]))
  }

  // ==== Part R ===============================================================================

  // R1 · the inverse array: `slot[s[k]] := k` in a loop changes the CONTEXT one cell at a time,
  // and the invariant "slot inverts the part scanned", forall l :: 0 <= l < k ==> slot[s[l]] == l,
  // carries it. Writing cell s[k] keeps the cells s[l] of earlier l only if they are different
  // cells: Unique(s) in the context says so.
  method R1_invert(s: seq<nat>, n: nat) returns (slot: array<nat>)
    requires |s| == n && Below(s, n)
    requires Unique(s)                                         // ◀ R1
    ensures slot.Length == n
    ensures forall l :: 0 <= l < n ==> slot[s[l]] == l
  {
    slot := new nat[n];
    for k := 0 to n
      invariant forall l :: 0 <= l < k ==> slot[s[l]] == l     // ◀ R1
    {
      // ? assert forall l :: 0 <= l < k ==> s[l] != s[k];
      slot[s[k]] := k;
    }
  }

  // R2 · `assert v in s;` changes the CONTEXT: `v in s` means "some index l has s[l] == v", and
  // asserting it makes the verifier use Covers at v and name such an l. With the inverse facts
  // slot[s[l]] == l, that l is slot[v], so s[slot[v]] == v: the inverse read the other way.
  // Without the assert, Covers is never used at v.
  method R2_lookup(s: seq<nat>, slot: array<nat>, n: nat, v: nat)
    requires |s| == n && slot.Length == n && Below(s, n) && Covers(s, n)
    requires forall l :: 0 <= l < n ==> slot[s[l]] == l
    requires v < n
    ensures slot[v] < n && s[slot[v]] == v
  {
    // ? assert exists l :: 0 <= l < n && s[l] == v;
    assert v in s;                                             // ◀ R2
  }

  // R3 · `return false` inside a loop, under `ensures ok <==> P`, changes the GOAL LIST: every
  // return is checked against the postcondition where it stands. At the early return the goal is
  // "not P": a counterexample, which the verifier finds when it knows one (here s[i] itself). At
  // the final return the goal is P, from the invariant "the part scanned so far passes" at the end.
  method R3_all_pos(s: seq<int>) returns (ok: bool)
    ensures ok <==> forall k :: 0 <= k < |s| ==> s[k] > 0
  {
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> s[k] > 0           // ◀ R3
    {
      if s[i] <= 0 {
        // ? assert !(forall k :: 0 <= k < |s| ==> s[k] > 0);
        return false;
      }
    }
    return true;
  }

  // R4 · a nested loop whose inner loop assigns NOTHING the outer invariant mentions (here only
  // its own counter) changes nothing in the CONTEXT about those facts: the outer invariant, and
  // facts about arrays no loop writes, are still known inside. The inner loop needs only its own
  // invariant, row u up to i, which carries the outer invariant from u to u + 1.
  method R4_rows(L: seq<seq<int>>, c: array<int>) returns (ok: bool)
    requires c.Length > 0 && c[0] == 5
    ensures ok <==> forall x, j :: 0 <= x < |L| && 0 <= j < |L[x]| ==> L[x][j] > 0
  {
    for u := 0 to |L|
      invariant forall x, j :: 0 <= x < u && 0 <= j < |L[x]| ==> L[x][j] > 0
    {
      for i := 0 to |L[u]|
        invariant forall j :: 0 <= j < i ==> L[u][j] > 0      // ◀ R4
      {
        // ? assert forall x, j :: 0 <= x < u && 0 <= j < |L[x]| ==> L[x][j] > 0;
        // ? assert c[0] == 5;
        if L[u][i] <= 0 { return false; }
      }
    }
    return true;
  }

  // R5 · a ghost function with `var k :| P(k); k` (Where above) changes the CONTEXT wherever it is
  // used: the verifier knows the result satisfies P (here s[Where(s, v)] == v), and that equal
  // arguments give equal results, but not WHICH k it is. Its `requires v in s` says such a k
  // exists; every use must prove it.
  lemma R5_where(s: seq<nat>, v: nat, w: nat)
    requires v in s && w in s
  {
    // ? assert Where(s, v) < |s| && s[Where(s, v)] == v;
    // ? assert Where(s, v) < Where(s, w) ==> v != w;
    // ? assert s[0] == v ==> Where(s, v) == 0;
  }

  // R6 · strengthening: when the `ensures` is not inductive, the call on the prefix gives a fact
  // that does not reach the last element. "First != last" is such an ensures: p[0] != p[|p| - 2]
  // says nothing about p[|p| - 1] (the R6_direct probe). Prove a stronger statement by induction
  // (here first < last, kept by each step), then the weak one from it with one call. The call
  // changes the CONTEXT: its ensures becomes known.
  lemma {:induction false} R6_ends_differ(p: seq<int>)
    requires |p| >= 2 && StrictUp(p)
    ensures p[0] != p[|p| - 1]
  {
    R6_rises(p);                                               // ◀ R6
  }

  lemma {:induction false} R6_rises(p: seq<int>)
    requires |p| >= 2 && StrictUp(p)
    ensures p[0] < p[|p| - 1]
    decreases |p|
  {
    if |p| > 2 { R6_rises(p[..|p| - 1]); }                     // ◀ R6
  }
  // ? lemma {:induction false} R6_direct(p: seq<int>) requires |p| >= 2 && StrictUp(p) ensures p[0] != p[|p| - 1] decreases |p| { if |p| > 2 { R6_direct(p[..|p| - 1]); } }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: is s the identity list (s[k] == k everywhere)? Answered through its
  // inverse: build slot (R1), then test slot[v] == v for every v (R3). At the early return the
  // counterexample is the position k = slot[v], where s[k] == v != k; the verifier needs
  // s[slot[v]] == v, which R2's assert supplies.
  method W1_identity(s: seq<nat>, n: nat) returns (ok: bool)
    requires |s| == n && Below(s, n) && Unique(s) && Covers(s, n)
    ensures ok <==> forall k :: 0 <= k < n ==> s[k] == k
  {
    var slot := new nat[n];
    for k := 0 to n
      invariant forall l :: 0 <= l < k ==> slot[s[l]] == l     // ◀ W1
    {
      slot[s[k]] := k;
    }
    for v := 0 to n
      invariant forall x :: 0 <= x < v ==> slot[x] == x        // ◀ W1
    {
      if slot[v] != v {
        assert v in s;                                         // ◀ W1
        return false;
      }
    }
    return true;
  }

  // W2 · R5 + R6: a list p whose positions in s rise from each element to the next (Rising)
  // never ends where it starts. The potential is Where(s, ·) (R5). The stronger statement "the
  // position rises from p[0] to the last element" is proved by the induction of R6; the weak one
  // follows by one call, because equal elements would have equal positions (R5's second probe).
  lemma {:induction false} W2_no_return(s: seq<nat>, p: seq<nat>)
    requires |p| >= 2 && Rising(s, p)
    ensures p[0] != p[|p| - 1]
  {
    W2_rises(s, p);                                            // ◀ W2
  }

  lemma {:induction false} W2_rises(s: seq<nat>, p: seq<nat>)
    requires |p| >= 2 && Rising(s, p)
    ensures Where(s, p[0]) < Where(s, p[|p| - 1])
    decreases |p|
  {
    if |p| > 2 { W2_rises(s, p[..|p| - 1]); }                  // ◀ W2
    // ? assert Where(s, p[|p| - 2]) < Where(s, p[|p| - 1]);
  }
}
