/* Guide for H010 (Merge sort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H010_merge_sort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H010` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorting, no merging).
Assumed: Dafny basics (methods, `requires`/`ensures`, loops with invariants, sequences, slices,
`multiset(s)`).
*/
module H010Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Asc(t): t never goes down, comparing ANY two positions p < q (not only neighbours).
  predicate Asc(t: seq<int>) { forall p, q :: 0 <= p < q < |t| ==> t[p] <= t[q] }

  // ==== Part R ===============================================================================

  // R1 · a recursive METHOD on the two halves s[..mid] and s[mid..] changes the GOAL LIST: every
  // recursive call must make the termination measure (`decreases |s|`) smaller, and must meet the
  // method's own `requires`. Both halves are shorter than s only when |s| >= 2, so a base case must
  // catch the short inputs first. After a call `var x := M(t);`, M's `ensures` at t are known (CONTEXT).
  method R1_max(s: seq<int>) returns (m: int)
    requires |s| > 0
    ensures forall k :: 0 <= k < |s| ==> s[k] <= m
    ensures m in s
    decreases |s|
  {
    if |s| == 1 { return s[0]; }                  // ◀ R1
    var mid := |s| / 2;
    var x := R1_max(s[..mid]);
    // ? assert x in s[..mid];
    // ? var z := R1_max(s);
    var y := R1_max(s[mid..]);
    m := if x >= y then x else y;
  }

  // R2 · `assert t == t[..m] + t[m..];` changes the CONTEXT. The verifier knows
  // multiset(u + v) == multiset(u) + multiset(v) by itself, but it does not see that t is the
  // concatenation of its two slices. The assert makes it compare the sequences element by element
  // (extensionality); afterwards facts about multiset(t) split into facts about the two slices.
  lemma R2_rotate(t: seq<int>, m: nat)
    requires m <= |t|
    ensures multiset(t[m..] + t[..m]) == multiset(t)
  {
    // ? assert multiset(t[m..] + t[..m]) == multiset(t[m..]) + multiset(t[..m]);
    // ? assert multiset(t[..m] + t[m..]) == multiset(t);
    assert t == t[..m] + t[m..];                  // ◀ R2
  }

  // R3 · `decreases e` on a loop whose guard has two counters changes the GOAL LIST. Dafny guesses a
  // measure from a guard like `i < n`, but not from `x > 0 || y > 0`. With `decreases x + y` the
  // goal is: every pass makes x + y smaller, and it stays >= 0.
  method R3_down(x0: nat, y0: nat) returns (x: nat, y: nat)
    ensures x == 0 && y == 0
  {
    x, y := x0, y0;
    while x > 0 || y > 0
      decreases x + y                             // ◀ R3
    {
      // ? assert x + y > 0;
      if x > 0 { x := x - 1; } else { y := y - 1; }
    }
  }

  // R4 · `assert a[..i + 1] == a[..i] + [a[i]];` changes the CONTEXT. A loop invariant about
  // multiset(a[..i]) must be re-proved for a[..i + 1]; the verifier does not see that a[..i + 1] is
  // a[..i] with a[i] appended. After the assert, multiset(a[..i + 1]) splits as in R2. After the
  // loop, `assert a[..|a|] == a;` turns the invariant at i = |a| into a fact about the whole of a.
  method R4_reverse(a: seq<int>) returns (v: seq<int>)
    ensures multiset(v) == multiset(a)
  {
    v := [];
    for i := 0 to |a|
      invariant multiset(v) == multiset(a[..i])
    {
      // ? assert multiset(a[..i + 1]) == multiset(a[..i]) + multiset{a[i]};
      assert a[..i + 1] == a[..i] + [a[i]];       // ◀ R4
      v := [a[i]] + v;
    }
    // ? assert multiset(v) == multiset(a[..|a|]);
    // ? assert multiset(v) == multiset(a);
    assert a[..|a|] == a;                         // ◀ R4
  }

  // R5 · a BOUND invariant changes the GOAL LIST of a loop that appends to an ascending sequence.
  // Asc(c + [v]) needs every element of c to be <= v. Asc(c) alone says nothing about v, so the loop
  // keeps an extra invariant "every element of c is <= <the next value to be appended>".
  method R5_running_max(a: seq<int>) returns (c: seq<int>)
    requires |a| > 0
    ensures Asc(c) && |c| == |a|
  {
    var m := a[0];
    c := [];
    for i := 0 to |a|
      invariant Asc(c) && |c| == i
      invariant forall k :: 0 <= k < |c| ==> c[k] <= m   // ◀ R5
    {
      if a[i] > m { m := a[i]; }
      // ? assert Asc(c + [m]);
      // ? assert Asc(c + [a[i]]);
      c := c + [m];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: keep the even elements, by recursion on the two halves.
  //   base case first (R1); the recursive calls give facts about the halves (R1);
  //   the split assert turns them into a fact about t (R2).
  method W1_evens(t: seq<int>) returns (u: seq<int>)
    ensures forall k :: 0 <= k < |u| ==> u[k] % 2 == 0
    ensures multiset(u) <= multiset(t)
    decreases |t|
  {
    if |t| <= 1 { return if |t| == 1 && t[0] % 2 == 0 then t else []; }   // ◀ W1
    var mid := |t| / 2;
    var x := W1_evens(t[..mid]);
    var y := W1_evens(t[mid..]);
    // ? assert multiset(x) <= multiset(t[..mid]);
    // ? assert multiset(x + y) <= multiset(t);
    assert t == t[..mid] + t[mid..];              // ◀ W1
    u := x + y;
  }

  // W2 · R4 + R5: keep each element that is >= everything kept so far (the "record highs").
  //   Asc(c) is kept because of the bound invariant c[k] <= hi (R5);
  //   multiset(c) <= multiset(a[..i]) is kept because of the growing-prefix step (R4);
  //   after the loop, a[..|a|] is a (R4 again).
  method W2_records(a: seq<int>, lo: int) returns (c: seq<int>)
    ensures Asc(c)
    ensures multiset(c) <= multiset(a)
  {
    var hi := lo;
    c := [];
    for i := 0 to |a|
      invariant Asc(c)
      invariant forall k :: 0 <= k < |c| ==> c[k] <= hi     // ◀ W2
      invariant multiset(c) <= multiset(a[..i])             // ◀ W2
    {
      assert a[..i + 1] == a[..i] + [a[i]];                  // ◀ W2
      if a[i] >= hi { c := c + [a[i]]; hi := a[i]; }
    }
    assert a[..|a|] == a;                                    // ◀ W2
  }
}
