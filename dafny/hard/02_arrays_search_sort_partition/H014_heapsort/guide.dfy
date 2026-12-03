/* Guide for H014 (Heapsort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H014_heapsort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H014` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects (a TERNARY tree
ordered the other way, smallest at the root; descending order; an opaque "first is smallest").
Part W: the entries combined on a line instead of a tree: W1 sinks one element into a descending
array, W2 is an extraction loop that builds a descending array from the back.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`/`modifies`, loops with invariants,
arrays, slices, multisets), recursion along parents and explicit triggers (M011), `opaque` and
`reveal` (H007), ghost snapshots and `assert x in multiset(t);` (H012), the cross invariant of a
sorted part (M030), and `assert a[..a.Length] == a[..];` (M020).
*/
module H014Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Up(j): the parent of cell j > 0 in a ternary tree; the children of cell k are 3k + 1, 3k + 2
  // and 3k + 3.
  function Up(j: int): int { (j - 1) / 3 }

  // MinTree(t, m): the prefix t[..m] is a min-tree: no cell is SMALLER than its parent. The
  // quantifier has a two-term trigger (R1).
  ghost predicate MinTree(t: seq<int>, m: int)
    requires 0 <= m <= |t|
  {
    forall j {:trigger t[Up(j)], t[j]} :: 0 < j < m ==> t[Up(j)] <= t[j]
  }

  // Desc(t): t is in descending order, stated for every pair of positions p < q.
  ghost predicate Desc(t: seq<int>) { forall p, q :: 0 <= p < q < |t| ==> t[p] >= t[q] }

  // FirstMin(t): t[0] is the smallest element of t. It is opaque: its body is known only after
  // `reveal FirstMin();`.
  opaque ghost predicate FirstMin(t: seq<int>) { forall i :: 0 <= i < |t| ==> t[0] <= t[i] }

  // ==== Part R ===============================================================================

  // R1 · a two-term trigger `{:trigger t[Up(j)], t[j]}` changes the CONTEXT: the fact for the
  // edge (Up(j), j) is used only at a j for which BOTH t[Up(j)] and t[j] occur in the proof.
  // A one-term trigger t[j] would fire on t[Up(j)] too, then on t[Up(Up(j))], and so on: a
  // matching loop, silent here but costly. With two terms, mentioning the middle cell is a step.
  lemma R1_two_edges(t: seq<int>, m: int, j: int)
    requires 0 < j < m <= |t| && 0 < Up(j) && MinTree(t, m)
    ensures t[Up(Up(j))] <= t[j]
  {
    // ? assert t[Up(j)] <= t[j];
    var mid := t[Up(j)];   // ◀ R1
  }

  // R2 · `assert P by { reveal F(); }` changes the CONTEXT: P is known afterwards, but F's body
  // is known only inside the block. A plain `reveal F();` would make the body known on every
  // path after it, loops included, which is what opaque is there to avoid.
  lemma R2_local(t: seq<int>)
    requires 2 < |t| && FirstMin(t)
    ensures t[0] <= t[1]
  {
    assert t[0] <= t[1] by { reveal FirstMin(); }   // ◀ R2
    // ? assert t[0] <= t[2];
  }

  // SwapKeeps: swapping two cells other than the first keeps FirstMin. Its statement is about
  // the updated sequence t[i := t[j]][j := t[i]], not about an array.
  lemma SwapKeeps(t: seq<int>, i: int, j: int)
    requires 0 < i < |t| && 0 < j < |t| && FirstMin(t)
    ensures FirstMin(t[i := t[j]][j := t[i]])
  {
    reveal FirstMin();
  }

  // R3 · a ghost snapshot `ghost var t := b[..];` taken before a swap, and a lemma about
  // t[i := t[j]][j := t[i]] called after it, change the CONTEXT. The verifier sees by itself that
  // the array is now the updated snapshot, so the lemma's conclusion about the updated sequence
  // is a conclusion about b[..]. The lemma is how an opaque fact crosses the swap.
  method R3_snapshot(b: array<int>, i: int, j: int)
    requires 0 < i < b.Length && 0 < j < b.Length && FirstMin(b[..])
    modifies b
    ensures FirstMin(b[..])
  {
    ghost var t := b[..];
    b[i], b[j] := b[j], b[i];
    // ? assert b[..] == t[i := t[j]][j := t[i]];
    SwapKeeps(t, i, j);   // ◀ R3
  }

  // R4 · `for i := hi downto lo` changes the GOAL LIST. i runs from hi - 1 down to lo, and it is
  // already decreased in the body, so there lo <= i < hi. The invariant J(i) is proved at i = hi
  // on entry, is known as J(i + 1) at the start of the body (the pass before left it there), must
  // hold as J(i) at the end of the body, and holds as J(lo) after the loop.
  method R4_downto(b: array<int>)
    modifies b
    ensures forall k :: 0 <= k < b.Length ==> b[k] == 2 * k
  {
    for i := b.Length downto 0
      invariant forall k :: i <= k < b.Length ==> b[k] == 2 * k   // ◀ R4
    {
      // ? assert 0 <= i < b.Length;
      // ? assert forall k :: i + 1 <= k < b.Length ==> b[k] == 2 * k;
      b[i] := 2 * i;
    }
  }

  // SwapFirst names the swapped sequence u. Of u the caller knows its ensures and nothing else,
  // not even its length: the first ensures is what ties u to t.
  lemma SwapFirst(t: seq<int>, j: int) returns (u: seq<int>)
    requires 0 < j < |t| && forall i :: 0 <= i < |t| ==> t[j] <= t[i]
    ensures u == t[0 := t[j]][j := t[0]]   // ◀ R5
    ensures FirstMin(u)
  {
    u := t[0 := t[j]][j := t[0]];
    reveal FirstMin();
  }

  // R5 · a lemma with a result, `lemma L(..) returns (u: T)` called as `ghost var u := L(..);`,
  // changes the CONTEXT: L's ensures about u become known, with u naming the value L built. The
  // step is the ensures `u == …` in L's contract: without it u is any sequence with FirstMin(u),
  // and nothing connects it to the array.
  method R5_returns(b: array<int>, j: int)
    requires 0 < j < b.Length && forall i :: 0 <= i < b.Length ==> b[j] <= b[i]
    modifies b
    ensures FirstMin(b[..])
  {
    ghost var t := b[..];
    b[0], b[j] := b[j], b[0];
    ghost var u := SwapFirst(t, j);
    // ? assert b[..] == u;
  }

  // R6 · `assert u[..n + 1] == u[..n] + [u[n]];` changes the CONTEXT. The multiset of a
  // concatenation is the sum of the multisets, but only for a `+` that is written down: the
  // assert rewrites the longer prefix as the shorter one plus its last cell.
  lemma R6_snoc(u: seq<int>, n: int)
    requires 0 <= n < |u|
    ensures multiset(u[..n + 1]) == multiset(u[..n]) + multiset{u[n]}
  {
    assert u[..n + 1] == u[..n] + [u[n]];   // ◀ R6
  }

  // Front2(b, e) swaps the first two cells. Its contract speaks of the prefix b[..e] only, plus a
  // frame for the cells from e on (the shape of a method that works on a prefix).
  method Front2(b: array<int>, e: int)
    requires 2 <= e <= b.Length
    modifies b
    ensures multiset(b[..e]) == multiset(old(b[..e]))
    ensures forall k :: e <= k < b.Length ==> b[k] == old(b[k])
  {
    b[0], b[1] := b[1], b[0];
  }

  // R7 · three asserts around a call with a prefix contract change the CONTEXT: they turn
  // "the prefix is a permutation and the rest is unchanged" into "the whole array is a
  // permutation". Split the array after the call, split the snapshot t from before it, and equate
  // the two tails; the multiset of each `+` is then the sum of its parts.
  method R7_whole(b: array<int>, e: int)
    requires 2 <= e <= b.Length
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    ghost var t := b[..];
    Front2(b, e);
    assert b[..] == b[..e] + b[e..];   // ◀ R7
    assert t == t[..e] + t[e..];       // ◀ R7
    assert b[e..] == t[e..];           // ◀ R7
  }

  // ==== Part W ===============================================================================

  // DescExcept(t, k, n): the prefix t[..n] is descending except that t[k] may be too small:
  // every pair p < q < n that does not involve k is ordered, and every cell before k is >= t[k].
  opaque ghost predicate DescExcept(t: seq<int>, k: int, n: int)
    requires 0 <= n <= |t|
  {
    (forall p, q :: 0 <= p < q < n && p != k && q != k ==> t[p] >= t[q]) &&
    (forall p :: 0 <= p < k && k < n ==> t[p] >= t[k])
  }

  // One sink step: k is smaller than its right neighbour, swap them, and the exception moves on.
  lemma SinkStep(t: seq<int>, k: int, n: int)
    requires 0 <= k && k + 1 < n <= |t| && DescExcept(t, k, n) && t[k] < t[k + 1]
    ensures DescExcept(t[k := t[k + 1]][k + 1 := t[k]], k + 1, n)
  {
    reveal DescExcept();
  }

  // The last step: k is >= its right neighbour (or has none), so there is no exception left.
  lemma SinkDone(t: seq<int>, k: int, n: int)
    requires 0 <= k < n <= |t| && DescExcept(t, k, n)
    requires k + 1 < n ==> t[k] >= t[k + 1]
    ensures Desc(t[..n])
  {
    reveal DescExcept();
  }

  // W1 · R2 + R3 + an early `return`: b[1..] is descending; sink b[0] to its place by swapping it
  // with its right neighbour while it is smaller.
  //   before the loop: the requires, revealed locally, is the invariant at k = 0 (R2);
  //   invariant: descending except at k (opaque), and the multiset;
  //   in the body: snapshot, swap, then SinkStep on the snapshot (R3);
  //   `return` inside the loop: every ensures is a goal there and the invariant is not, so the
  //   lemma that turns the invariant into the ensures comes before the `return`; the same lemma
  //   is needed once more after the loop, for the other way out (there k is b.Length - 1).
  method W1_sink(b: array<int>)
    requires 0 < b.Length && forall p, q :: 1 <= p < q < b.Length ==> b[p] >= b[q]
    modifies b
    ensures Desc(b[..b.Length])
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    assert DescExcept(b[..], 0, b.Length) by { reveal DescExcept(); }   // ◀ W1
    var k := 0;
    while k + 1 < b.Length
      invariant 0 <= k < b.Length
      invariant DescExcept(b[..], k, b.Length)   // ◀ W1
      invariant multiset(b[..]) == multiset(old(b[..]))
    {
      if b[k] >= b[k + 1] {
        SinkDone(b[..], k, b.Length);   // ◀ W1
        return;
      }
      ghost var t := b[..];
      b[k], b[k + 1] := b[k + 1], b[k];
      SinkStep(t, k, b.Length);   // ◀ W1
      k := k + 1;
    }
    SinkDone(b[..], b.Length - 1, b.Length);   // ◀ W1
  }

  // MinToEnd(b, e) moves a smallest cell of b[..e], the one at m, to position e - 1. Its
  // contract has the shape of a method on a prefix: the new last cell is the old b[m] and is at
  // most every cell of the prefix, the prefix is a permutation, the cells from e on are unchanged.
  method MinToEnd(b: array<int>, e: int) returns (m: int)
    requires 1 <= e <= b.Length
    modifies b
    ensures 0 <= m < e && b[e - 1] == old(b[m])
    ensures forall k :: 0 <= k < e ==> b[k] >= b[e - 1]
    ensures multiset(b[..e]) == multiset(old(b[..e]))
    ensures forall k :: e <= k < b.Length ==> b[k] == old(b[k])
  {
    m := 0;
    for j := 1 to e
      invariant 0 <= m < j
      invariant forall k :: 0 <= k < j ==> b[m] <= b[k]
    {
      if b[j] < b[m] { m := j; }
    }
    b[m], b[e - 1] := b[e - 1], b[m];
  }

  // W2 · R7 + the cross invariant (M030): an extraction loop. e counts down; each pass moves a
  // smallest cell of b[..e] to e - 1, so the done part b[e..] grows to the LEFT.
  //   invariants: e in range (first: the others take slices at e), the done part is descending,
  //   everything before e is >= everything from e on, and the multiset;
  //   in the body: snapshot, the call, then R7's three asserts for the multiset;
  //   after the loop (e <= 1): the done part and the cross invariant cover the whole array.
  method W2_extract(b: array<int>)
    modifies b
    ensures Desc(b[..])
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    var e := b.Length;
    while e > 1
      invariant 0 <= e <= b.Length
      invariant Desc(b[e..])                                                  // ◀ W2
      invariant forall p, q :: 0 <= p < e <= q < b.Length ==> b[p] >= b[q]   // ◀ W2
      invariant multiset(b[..]) == multiset(old(b[..]))
    {
      ghost var t := b[..];
      var m := MinToEnd(b, e);
      // ? assert multiset(b[..]) == multiset(t);
      assert b[..] == b[..e] + b[e..];
      assert t == t[..e] + t[e..];
      assert b[e..] == t[e..];
      e := e - 1;
    }
  }
}
