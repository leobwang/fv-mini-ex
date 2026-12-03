/* Guide for M028 (Merge two sorted sequences).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M028_merge_sorted/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M028` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no merging, no two inputs).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
sequences, slices, `multiset(s)`).
*/
module M028Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Asc(t): t never goes down, comparing ANY two positions p < q (not only neighbours).
  predicate Asc(t: seq<int>) { forall p, q :: 0 <= p < q < |t| ==> t[p] <= t[q] }

  // ==== Part R ===============================================================================

  // R1 · `decreases e` on a loop whose guard is `x < m || y < n` changes the GOAL LIST. Dafny
  // guesses a termination measure from a guard like `x < m`, but not from a disjunction of two
  // counters. With `decreases e` the goal is: every pass makes e smaller, and e stays >= 0. The sum
  // of what is left on both sides shrinks by one whichever counter moves.
  method R1_both(m: nat, n: nat) returns (s: nat)
    ensures s == m + n
  {
    var x, y := 0, 0;
    s := 0;
    while x < m || y < n
      invariant x <= m && y <= n && s == x + y
      decreases (m - x) + (n - y)                // ◀ R1
    {
      // ? assert x < m || y < n;
      if x < m { x := x + 1; } else { y := y + 1; }
      s := s + 1;
    }
  }

  // R2 · `assert a[..i + 1] == a[..i] + [a[i]];` changes the CONTEXT. The verifier knows
  // multiset(u + v) == multiset(u) + multiset(v) by itself, but it does not see that a[..i + 1] is
  // a[..i] with a[i] appended. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards multiset(a[..i + 1]) splits into multiset(a[..i]) and a[i]. After
  // the loop, `assert a[..|a|] == a;` does the same for "the scanned part is all of a".
  method R2_split(a: seq<int>) returns (ev: seq<int>, od: seq<int>)
    ensures multiset(ev) + multiset(od) == multiset(a)
  {
    ev, od := [], [];
    for i := 0 to |a|
      invariant multiset(ev) + multiset(od) == multiset(a[..i])
    {
      // ? assert multiset(ev + [a[i]]) == multiset(ev) + multiset([a[i]]);
      // ? assert multiset(a[..i + 1]) == multiset(a[..i]) + multiset{a[i]};
      assert a[..i + 1] == a[..i] + [a[i]];      // ◀ R2
      if a[i] % 2 == 0 { ev := ev + [a[i]]; } else { od := od + [a[i]]; }
    }
    // ? assert multiset(ev) + multiset(od) == multiset(a[..|a|]);
    // ? assert multiset(ev) + multiset(od) == multiset(a);
    assert a[..|a|] == a;                        // ◀ R2
  }

  // R3 · a BOUND invariant changes the GOAL LIST of a loop that appends to an ascending sequence.
  // `c := c + [v]` keeps Asc only if every element already in c is <= v. Asc(c) alone says nothing
  // about v, so the loop keeps a second invariant: every element of c is <= the value that will be
  // appended next. It must also survive the pass: the new last element must be <= the next value.
  method R3_ramp(n: nat, d: nat) returns (c: seq<int>)
    ensures Asc(c) && |c| == n
  {
    var v := 0;
    c := [];
    for i := 0 to n
      invariant Asc(c) && |c| == i
      invariant forall k :: 0 <= k < |c| ==> c[k] <= v   // ◀ R3
    {
      // ? assert Asc(c + [v]);
      c := c + [v];
      // ? assert c[|c| - 1] == v;
      v := v + d;
    }
  }

  // R4 · the guard `i < |a| ==>` on an invariant that names the NEXT element a[i] changes the GOAL:
  // the invariant to prove becomes an implication. It is checked after the last pass too, when
  // i == |a| and a[i] does not exist. With the guard it says nothing there; without it the
  // invariant is an index error. Here: copy an ascending a, keeping Asc(s) with a bound invariant
  // (R3) whose bound is the next element of a.
  method R4_copy(a: seq<int>) returns (s: seq<int>)
    requires Asc(a)
    ensures Asc(s) && |s| == |a|
  {
    s := [];
    for i := 0 to |a|
      invariant Asc(s) && |s| == i
      invariant forall k :: 0 <= k < |s| ==> (i < |a| ==> s[k] <= a[i])   // ◀ R4
      // ? invariant forall k :: 0 <= k < |s| ==> s[k] <= a[i]
    {
      s := s + [a[i]];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: split an ascending sequence into its even elements, kept ascending, and its
  //   odd elements, in any order. Asc(ev) is kept because every element of ev is <= the next
  //   element of a (R3), guarded for the last pass (R4); the multiset invariant is kept with the
  //   growing-prefix step, and after the loop a[..|a|] is a (R2).
  method W1_evens(a: seq<int>) returns (ev: seq<int>, od: seq<int>)
    requires Asc(a)
    ensures Asc(ev)
    ensures multiset(ev) + multiset(od) == multiset(a)
  {
    ev, od := [], [];
    for i := 0 to |a|
      invariant Asc(ev)
      invariant multiset(ev) + multiset(od) == multiset(a[..i])              // ◀ W1
      invariant forall k :: 0 <= k < |ev| ==> (i < |a| ==> ev[k] <= a[i])  // ◀ W1
    {
      assert a[..i + 1] == a[..i] + [a[i]];                                // ◀ W1
      if a[i] % 2 == 0 { ev := ev + [a[i]]; } else { od := od + [a[i]]; }
    }
    // ? assert multiset(od) + multiset(ev) == multiset(a);
    assert a[..|a|] == a;                                                  // ◀ W1
  }
}
