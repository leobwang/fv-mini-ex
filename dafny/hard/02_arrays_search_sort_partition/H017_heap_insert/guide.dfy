/* Guide for H017 (Binary heap insert).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H017_heap_insert/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H017` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a sorted array, a total; no heap).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while`/`for` loops with invariants, arrays,
sequences and slices, `old`, `multiset`, lemma calls).
*/
module H017Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s) = s[0] + ... + s[|s| - 1], peeling off the LAST element.
  function Total(s: seq<int>): int { if |s| == 0 then 0 else Total(s[..|s| - 1]) + s[|s| - 1] }

  // Changing one element changes the total by (new - old). Dafny cannot see this by itself (it
  // needs induction), so code that wants it must call this lemma.
  lemma TotalUpdate(s: seq<int>, i: int, v: int)
    requires 0 <= i < |s|
    ensures Total(s[i := v]) == Total(s) - s[i] + v
  {
    if i < |s| - 1 {
      assert s[i := v][..|s| - 1] == s[..|s| - 1][i := v];
      TotalUpdate(s[..|s| - 1], i, v);
    }
  }

  // Sorted(s): every element is >= the one before it (the "parent" of i is i - 1 here).
  ghost predicate Sorted(s: seq<int>)
  {
    forall i :: 0 < i < |s| ==> s[i - 1] <= s[i]
  }

  // SortedExcept(s, k): sorted on every edge (i - 1, i) except the edge into k, and the bridge
  // over k is fine: the element before k is <= the element after k.
  ghost predicate SortedExcept(s: seq<int>, k: int)
    requires 0 <= k < |s|
  {
    (forall i :: 0 < i < |s| && i != k ==> s[i - 1] <= s[i]) &&
    (0 < k < |s| - 1 ==> s[k - 1] <= s[k + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · `a[i], a[j] := a[j], a[i];` (simultaneous assignment) changes the CONTEXT. Both right-hand
  // sides are read first, then both elements are written: afterwards a[i] is the old a[j], a[j] is
  // the old a[i], and every other element is unchanged. The verifier also knows by itself that a
  // swap keeps the multiset of the whole array.
  method R1_swap(a: array<int>, i: int, j: int)
    requires 0 <= i < a.Length && 0 <= j < a.Length
    modifies a
    ensures a[i] == old(a[j]) && a[j] == old(a[i])
  {
    a[i], a[j] := a[j], a[i];   // ◀ R1
    // ? assert multiset(a[..]) == multiset(old(a[..]));
  }

  // R2 · `invariant multiset(a[..m]) == multiset(old(a[..m]))` changes the GOAL LIST. A loop that
  // writes `a` forgets everything about a's contents that is not in an invariant, even that one
  // swap keeps the multiset. With this invariant, every pass must keep the multiset of the slice
  // (one swap inside the slice does), and after the loop it is known. It says nothing about the
  // elements outside the slice: that is R3's job.
  method R2_rotate(a: array<int>, m: int)
    requires 0 < m <= a.Length
    modifies a
    ensures multiset(a[..m]) == multiset(old(a[..m]))
  {
    for i := 0 to m - 1
      invariant multiset(a[..m]) == multiset(old(a[..m]))   // ◀ R2
    {
      a[i], a[i + 1] := a[i + 1], a[i];
    }
    // ? assert a[m..] == old(a[m..]);
  }

  // R3 · `invariant a[m..] == old(a[m..])` changes the GOAL LIST. Elements the loop never writes
  // are forgotten too: `modifies a` lets the loop write any element, so "the tail is unchanged"
  // must be an invariant. It holds at the start (nothing written) and every pass that writes only
  // below m keeps it.
  method R3_tail(a: array<int>, m: int)
    requires 0 <= m <= a.Length
    modifies a
    ensures a[m..] == old(a[m..])
  {
    for i := 0 to m
      invariant a[m..] == old(a[m..])   // ◀ R3
    {
      a[i] := 0;
    }
  }

  // R4 · a ghost snapshot `ghost var s := a[..m];` and a lemma about `s[i := v]` change the
  // CONTEXT. A lemma's statement is about sequences, not arrays: take a picture s of the slice
  // before writing, write, then call the lemma on s. Its ensures speak about `s[i := v]` (s with
  // element i replaced by v), which is the slice after the write. Here the verifier sees
  // `a[..m] == s[i := v]` by itself; in a busy loop body, state it with `assert` (extensionality)
  // so the lemma's facts reach the array.
  method R4_snapshot(a: array<int>, m: int, i: int, v: int)
    requires 0 <= i < m <= a.Length
    modifies a
    ensures Total(a[..m]) == old(Total(a[..m])) - old(a[i]) + v
  {
    ghost var s := a[..m];
    a[i] := v;
    // ? assert a[..m] == s[i := v];
    // ? assert Total(a[..m]) == Total(s) - s[i] + v;
    TotalUpdate(s, i, v);   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + an "except at k" invariant: insert y into the sorted b[..len] by writing it at len
  // and swapping it left while its left neighbour is bigger.
  //   invariant: sorted except on the edge into k, with the bridge over k fine (SortedExcept);
  //   the loop stops when k == 0 or the edge into k is fine (the negated guard);
  //   together they give Sorted.
  method W1_insert_sorted(b: array<int>, len: int, y: int)
    requires 0 <= len < b.Length && Sorted(b[..len])
    modifies b
    ensures Sorted(b[..len + 1])
  {
    b[len] := y;
    var k := len;
    while k > 0 && b[k - 1] > b[k]
      invariant 0 <= k <= len
      invariant SortedExcept(b[..len + 1], k)   // ◀ W1
    {
      b[k - 1], b[k] := b[k], b[k - 1];
      k := k - 1;
    }
    // ? assert k == 0 || b[k - 1] <= b[k];
  }

  // W2 · R1 + R4: swap two elements of the slice a[..m] and keep its total. The slice after the
  // swap is the snapshot with two updates, `s[i := s[j]][j := s[i]]`; one lemma call per update.
  method W2_swap_total(a: array<int>, m: int, i: int, j: int)
    requires 0 <= i < m <= a.Length && 0 <= j < m
    modifies a
    ensures Total(a[..m]) == old(Total(a[..m]))
  {
    ghost var s := a[..m];
    a[i], a[j] := a[j], a[i];
    // ? assert a[..m] == s[i := s[j]][j := s[i]];
    TotalUpdate(s, i, s[j]);                // ◀ W2
    TotalUpdate(s[i := s[j]], j, s[i]);     // ◀ W2
  }
}
