/* Guide for H039 (Maximum subarray).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/06_graphs_and_dynamic_programming/H039_max_subarray/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H039` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no subarrays).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for`/`while` loops with invariants, arrays,
sequences, recursive functions).
*/
module H039Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Cnt(t, lo, hi) = how many elements of t[lo..hi) are positive. Like the exercise's function, it
  // works on a range [lo, hi) of one fixed sequence and peels off the LAST element of the range.
  function Cnt(t: seq<int>, lo: int, hi: int): nat
    requires 0 <= lo <= hi <= |t|
    decreases hi - lo
  {
    if lo == hi then 0 else Cnt(t, lo, hi - 1) + (if t[hi - 1] > 0 then 1 else 0)
  }

  // AllPos(t, lo, hi) = every element of t[lo..hi) is positive (true for the empty range).
  predicate AllPos(t: seq<int>, lo: int, hi: int)
    requires 0 <= lo <= hi <= |t|
    decreases hi - lo
  {
    lo == hi || (AllPos(t, lo, hi - 1) && t[hi - 1] > 0)
  }

  // ==== Part R ===============================================================================

  // R1 · an optimality invariant `forall k :: 0 <= k < i ==> f(k) <= m` changes the GOAL LIST: the
  // loop must keep "m bounds everything seen so far". At i = 0 it is vacuous; one pass adds the
  // single new element k = i. After the loop, at i = n, it is the "nothing is larger" postcondition.
  method R1_bound(a: array<int>) returns (m: int)
    requires a.Length > 0
    ensures forall k :: 0 <= k < a.Length ==> a[k] <= m
  {
    m := a[0];
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] <= m   // ◀ R1
    {
      if a[i] > m { m := a[i]; }
      // ? assert forall k :: 0 <= k < i + 1 ==> a[k] <= m;
    }
  }

  // R2 · a witness invariant `0 <= w < n && m == f(w)` changes the GOAL LIST: the loop must keep
  // "the value m is attained at a valid index w". A bound alone (R1) is satisfied by a huge m; the
  // witness pins m down. Every time m changes, w must change with it.
  method R2_witness(a: array<int>) returns (m: int, w: int)
    requires a.Length > 0
    ensures 0 <= w < a.Length && m == a[w]
  {
    m, w := a[0], 0;
    for i := 0 to a.Length
      invariant 0 <= w < a.Length && m == a[w]   // ◀ R2
    {
      if a[i] > m { m, w := a[i], i; }
      // ? assert w <= i;
    }
  }

  // R3 · a multiple assignment `x, y := e1, e2;` changes the CONTEXT: all right-hand sides are
  // evaluated first, with the OLD values, then assigned together. Handy to update a value and its
  // witness indices in one line. Two single assignments in a row are not the same thing.
  method R3_swap(x0: int, y0: int) returns (x: int, y: int)
    ensures x == y0 && y == x0
  {
    x, y := x0, y0;
    x, y := y, x;   // ◀ R3
    // ? x := y; y := x;
  }

  // R4 · "every range ENDING at i": `invariant forall p :: 0 <= p <= i ==> F(s, p, i) <= c`
  // changes the GOAL LIST. To keep it, the verifier needs F(s, p, i + 1) for every start p <= i + 1.
  // For a function that peels off the last element of the range it unfolds F(s, p, i + 1) to
  // F(s, p, i) and s[i] by itself, for all p at once, and F(s, i + 1, i + 1) (the empty range) to
  // its base case. No lemma call is needed. Facts the invariant does not state are forgotten.
  method R4_ending(s: seq<int>) returns (c: int)
    ensures forall p :: 0 <= p <= |s| ==> Cnt(s, p, |s|) <= c
  {
    c := 0;
    for i := 0 to |s|
      invariant forall p :: 0 <= p <= i ==> Cnt(s, p, i) <= c   // ◀ R4
    {
      // ? assert forall p :: 0 <= p <= i ==> Cnt(s, p, i + 1) == Cnt(s, p, i) + (if s[i] > 0 then 1 else 0);
      // ? assert Cnt(s, i + 1, i + 1) == 0;
      // ? assert c == Cnt(s, 0, i);
      if s[i] > 0 { c := c + 1; }
    }
  }

  // R5 · an invariant over PAIRS `forall p, q :: 0 <= p <= q < i ==> G(p, q)` changes the GOAL LIST.
  // One pass adds the pairs whose second index is the new one (q = i); the old pairs stay covered by
  // the invariant. So the body must establish G(p, i) for every p <= i, usually from an old pair
  // plus the fact the body just checked.
  method R5_pairs(a: array<int>) returns (ok: bool)
    ensures ok ==> forall p, q :: 0 <= p <= q < a.Length ==> a[p] <= a[q]
  {
    ok := true;
    for i := 0 to a.Length
      invariant ok ==> forall p, q :: 0 <= p <= q < i ==> a[p] <= a[q]   // ◀ R5
    {
      if i > 0 && a[i - 1] > a[i] { ok := false; }
      // ? assert ok ==> forall p :: 0 <= p <= i ==> a[p] <= a[i];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: the longest run of positives ENDING at the current index, by its start st.
  //   witness: st is a valid start and s[st..i) is all positive (R2);
  //   bound: every all-positive range ending at i starts at st or later (R4);
  //   in the body: a non-positive s[i] ends every run, so the run restarts empty at i + 1.
  method W1_run(s: seq<int>) returns (st: int)
    ensures 0 <= st <= |s| && AllPos(s, st, |s|)
    ensures forall p :: 0 <= p <= |s| && AllPos(s, p, |s|) ==> st <= p
  {
    st := 0;
    for i := 0 to |s|
      invariant 0 <= st <= i && AllPos(s, st, i)
      invariant forall p :: 0 <= p <= i && AllPos(s, p, i) ==> st <= p    // ◀ W1
    {
      if s[i] <= 0 {
        st := i + 1;                                                      // ◀ W1
      }
    }
  }

  // W2 · R1 + R2 + R5 + R3: the best profit a[q] - a[p] over pairs p <= q (buy, then sell), in one
  // pass, with two layers:
  //   layer 1, the best buy for a sale at the current index: a[mi] is the lowest price so far
  //     (witness mi, R2; bound over every p < i, R1);
  //   layer 2, the best pair so far: witness (bp, bq) (R2) and a bound over every pair (R5);
  //   in the body: update layer 1 first, then compare the new pair (mi, i) with the best, and copy
  //   the value and both witness indices in one multiple assignment (R3).
  method W2_profit(a: array<int>) returns (best: int, bp: int, bq: int)
    requires a.Length > 0
    ensures 0 <= bp <= bq < a.Length && best == a[bq] - a[bp]
    ensures forall p, q :: 0 <= p <= q < a.Length ==> a[q] - a[p] <= best
  {
    best, bp, bq := 0, 0, 0;
    var mi := 0;
    for i := 0 to a.Length
      invariant 0 <= mi <= i && mi < a.Length
      invariant forall p :: 0 <= p < i ==> a[mi] <= a[p]                       // ◀ W2
      invariant 0 <= bp <= bq < a.Length && bq <= i && best == a[bq] - a[bp]
      invariant forall p, q :: 0 <= p <= q < i ==> a[q] - a[p] <= best         // ◀ W2
    {
      if a[i] < a[mi] { mi := i; }
      if a[i] - a[mi] > best {
        best, bp, bq := a[i] - a[mi], mi, i;                                   // ◀ W2
      }
    }
  }
}
