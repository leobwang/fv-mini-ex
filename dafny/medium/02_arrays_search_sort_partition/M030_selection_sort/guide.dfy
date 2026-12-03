/* Guide for M030 (Selection sort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M030_selection_sort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M030` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects (descending order,
a smallest element of a PREFIX, and a done part that grows from the RIGHT).
Part W: the entries combined on a partial sort: only the k smallest elements are put in place, at
the end of the array, by a `while` loop that counts down.
Assumed: Dafny basics (methods, `requires`/`ensures`/`modifies`, `for` and `while` loops with
invariants, arrays and slices), the argmin scan (E080), a call as one step of a proof (E079), and
the multiset invariant kept by a one-line swap (M029).
*/
module M030Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Desc(s): s is in DESCENDING order, stated for every pair of positions p < q (not only
  // neighbours). The exercise's Sorted is the same shape with <=.
  predicate Desc(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q] }

  // MinBefore(b, hi): a position of a smallest element of the PREFIX b[0], …, b[hi - 1]. It scans
  // from the right with a `while` loop. It has NO `modifies` clause: it cannot write b, and its
  // callers know that.
  method MinBefore(b: array<int>, hi: int) returns (best: int)
    requires 0 < hi <= b.Length
    ensures 0 <= best < hi
    ensures forall k :: 0 <= k < hi ==> b[best] <= b[k]   // ◀ R1
  {
    best := hi - 1;
    var j := hi - 1;
    while j > 0
      invariant 0 <= j <= best < hi
      invariant forall k :: j <= k < hi ==> b[best] <= b[k]
    {
      j := j - 1;
      if b[j] < b[best] { best := j; }
    }
  }

  // ==== Part R ===============================================================================

  // R1 · a call `m := MinBefore(b, hi);` changes the CONTEXT: MinBefore's `ensures` at (b, hi)
  // become known, and nothing from its body. MinBefore has no `modifies`, so the call cannot
  // change b: every fact about b's elements survives it (inside a loop: every invariant about b).
  // The step is a line of MinBefore's contract, so the errors appear in its callers.
  method R1_call(b: array<int>, hi: int) returns (low: int)
    requires 0 < hi <= b.Length
    ensures forall k :: 0 <= k < hi ==> low <= b[k]
  {
    var m := MinBefore(b, hi);
    // ? assert 0 <= m < hi;
    // ? assert m == hi - 1;
    // ? assert b[..] == old(b[..]);
    low := b[m];
  }

  // R2 · the CROSS fact "everything before i is >= everything from i on",
  // `forall p, q :: 0 <= p < i <= q < |s| ==> s[p] >= s[q]`, changes the CONTEXT: it makes the
  // ordered part s[i..] final. To grow that part by one (to s[i - 1..]), element i - 1 must fit
  // before every later element; the part's own order says nothing about s[i - 1], the cross fact
  // (at p = i - 1) does.
  lemma R2_grow(s: seq<int>, i: nat)
    requires 0 < i <= |s|
    requires Desc(s[i..])
    requires forall p, q :: 0 <= p < i <= q < |s| ==> s[p] >= s[q]   // ◀ R2
    ensures Desc(s[i - 1..])
  {
    // ? assert forall q :: i <= q < |s| ==> s[i - 1] >= s[q];
    // ? assert forall p :: 0 <= p < i - 1 ==> s[p] >= s[i - 1];
  }

  // R3 · "b[m] is the extreme of the rest", `forall k :: 0 <= k < i ==> b[m] <= b[k]`, changes
  // the CONTEXT: with it, the swap `b[i - 1], b[m] := b[m], b[i - 1]` moves the cross fact one
  // place on, from i to i - 1. The swap (m < i) only trades places inside the rest b[..i], so the
  // old cross rows (q >= i) survive by themselves; the new column q = i - 1, "everything before
  // the new b[i - 1] is >= it", is exactly the extreme fact. Before the swap b[i - 1] is just some
  // element of the rest.
  method R3_place(b: array<int>, i: int, m: int)
    requires 0 <= m < i <= b.Length
    requires forall p, q :: 0 <= p < i <= q < b.Length ==> b[p] >= b[q]
    requires forall k :: 0 <= k < i ==> b[m] <= b[k]   // ◀ R3
    modifies b
    ensures forall p, q :: 0 <= p < i - 1 <= q < b.Length ==> b[p] >= b[q]
  {
    // ? assert forall p :: 0 <= p < i ==> b[p] >= b[i - 1];
    b[i - 1], b[m] := b[m], b[i - 1];
    // ? assert forall p, q :: 0 <= p < i - 1 < q < b.Length ==> b[p] >= b[q];
    // ? assert forall p :: 0 <= p < i - 1 ==> b[p] >= b[i - 1];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the k smallest elements at the END of b, in descending order (a partial
  // selection sort that fills from the right). A `while` loop counts i down from b.Length; at each
  // step MinBefore finds a smallest element of the rest b[..i] (R1), one swap puts it at position
  // i - 1 (R3), and i moves down. Four invariants: i's range, the done part b[i..] is in order (R2
  // makes it grow), the cross fact (R3 keeps it), and the permutation (M029).
  method W1_bottom_k(b: array<int>, k: int)
    requires 0 <= k <= b.Length
    modifies b
    ensures Desc(b[b.Length - k..])
    ensures forall p, q :: 0 <= p < b.Length - k <= q < b.Length ==> b[p] >= b[q]
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    var i := b.Length;
    while i > b.Length - k
      invariant b.Length - k <= i <= b.Length  // a `while` needs i's range (a `for` gives it)
      invariant Desc(b[i..])                                                  // ◀ W1
      invariant forall p, q :: 0 <= p < i <= q < b.Length ==> b[p] >= b[q]   // ◀ W1
      invariant multiset(b[..]) == multiset(old(b[..]))                      // ◀ W1
    {
      var m := MinBefore(b, i);
      // ? assert Desc(b[i..]);
      b[i - 1], b[m] := b[m], b[i - 1];
      // ? assert Desc(b[i - 1..]);
      i := i - 1;
    }
  }
}
