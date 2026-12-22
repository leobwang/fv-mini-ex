/* Guide for H142 (Chase-Lev work-stealing deque under SC).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is the step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file dafny/hard/20_processes_and_scheduling/H142_chase_lev_work_stealing_deque/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H142` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a library shelf and its loans,
not a deque and its threads).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
maps and map update `m[k := v]`, sequences and slices, multisets, `forall` statements, `while`
loops with invariants, a protocol as ghost predicates with an inductive invariant).
*/
module H142Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A library shelf: slot i holds the book numbered m[i]. An empty slot reads 0 (books are
  // numbered from 1).
  function BookAt(m: map<int, int>, j: int): int
  {
    if j in m then m[j] else 0
  }

  // Books(m, lo, hi): the books on slots lo .. hi - 1, as a multiset. Like the exercise's
  // Window, it peels the LAST slot: Books(m, lo, hi) is Books(m, lo, hi - 1) plus slot hi - 1.
  ghost function Books(m: map<int, int>, lo: int, hi: int): multiset<int>
    decreases hi - lo
  {
    if lo >= hi then multiset{} else Books(m, lo, hi - 1) + multiset{BookAt(m, hi - 1)}
  }

  // Bought(n): the books bought so far, numbered 1 .. n, as a multiset.
  ghost function Bought(n: int): multiset<int>
    decreases n
  {
    if n <= 0 then multiset{} else Bought(n - 1) + multiset{n}
  }

  // A library: the shelf m with books on slots lo .. hi - 1, n books bought, and lent, the
  // books lent out, in lending order.
  datatype Lib = Lib(m: map<int, int>, lo: int, hi: int, n: nat, lent: seq<int>)

  // every bought book is on the shelf or lent, exactly once
  ghost predicate Counted(l: Lib)
  {
    l.lo <= l.hi && multiset(l.lent) + Books(l.m, l.lo, l.hi) == Bought(l.n)
  }

  // Buy: book n + 1 goes on the right end of the shelf.
  ghost predicate Buy(l: Lib, l': Lib)
  {
    l' == l.(m := l.m[l.hi := l.n + 1], hi := l.hi + 1, n := l.n + 1)
  }

  // Lend: the leftmost book leaves the shelf.
  ghost predicate Lend(l: Lib, l': Lib)
  {
    l.lo < l.hi && l' == l.(lo := l.lo + 1, lent := l.lent + [BookAt(l.m, l.lo)])
  }

  // a day at the library: it opens empty, and every day is a Buy or a Lend
  ghost predicate Days(d: seq<Lib>)
  {
    0 < |d| && d[0] == Lib(map[], 0, 0, 0, []) && forall k :: 0 <= k < |d| - 1 ==> Buy(d[k], d[k + 1]) || Lend(d[k], d[k + 1])
  }

  // no book lent twice
  ghost predicate Once(ys: seq<int>)
  {
    forall p, q :: 0 <= p < q < |ys| ==> ys[p] != ys[q]
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive function over an index range changes the CONTEXT at the end it peels:
  // Books(m, lo, hi) unfolds to Books(m, lo, hi - 1) and slot hi - 1 by itself, and a one-slot
  // range unfolds twice, to its one book. The OTHER end (slot lo) is not known: that needs a
  // lemma (R2).
  lemma R1_ends(m: map<int, int>, lo: int, hi: int)
    requires lo < hi
  {
    // ? assert Books(m, lo, hi) == Books(m, lo, hi - 1) + multiset{BookAt(m, hi - 1)};
    // ? assert Books(m, lo, lo + 1) == multiset{BookAt(m, lo)};
    // ? assert Books(m, lo, hi) == multiset{BookAt(m, lo)} + Books(m, lo + 1, hi);
  }

  // R2 · a recursive lemma call on a smaller range changes the CONTEXT: the lemma's ensures at
  // (lo, hi - 1) becomes known (the induction hypothesis). Peeling the high end on both sides
  // then leaves the same multiset. `decreases hi - lo` says what gets smaller.
  lemma R2_front(m: map<int, int>, lo: int, hi: int)
    requires lo < hi
    ensures Books(m, lo, hi) == multiset{BookAt(m, lo)} + Books(m, lo + 1, hi)
    decreases hi - lo
  {
    if lo + 1 < hi {
      R2_front(m, lo, hi - 1);              // ◀ R2
    }
  }

  // R3 · a frame lemma changes the CONTEXT where you call it. R3_frame says Books does not see
  // slots outside lo .. hi - 1. Dafny proves it by its own induction (the empty body), but it
  // never applies it by itself: after a write at slot hi, the old and the new Books are
  // different terms to it until the call.
  lemma R3_frame(m: map<int, int>, m': map<int, int>, lo: int, hi: int)
    requires forall i :: lo <= i < hi ==> BookAt(m', i) == BookAt(m, i)
    ensures Books(m', lo, hi) == Books(m, lo, hi)
    decreases hi - lo
  {
  }

  lemma R3_write(m: map<int, int>, lo: int, hi: int, v: int)
    requires lo <= hi
    ensures Books(m[hi := v], lo, hi + 1) == Books(m, lo, hi) + multiset{v}
  {
    // ? assert Books(m[hi := v], lo, hi) == Books(m, lo, hi);
    R3_frame(m, m[hi := v], lo, hi);        // ◀ R3
  }

  // R4 · `multiset(xs + [x])` changes the CONTEXT with no step: it is multiset(xs) plus x, so
  // appending a lent book adds exactly one to its count.
  lemma R4_append(xs: seq<int>, x: int)
  {
    // ? assert multiset(xs + [x]) == multiset(xs) + multiset{x};
    // ? assert multiset(xs + [x])[x] == multiset(xs)[x] + 1;
  }

  // R5 · `assert xs == xs[..j] + xs[j..];` changes the CONTEXT: multiset(xs) splits into the two
  // parts. With xs[i] in the first part (i < j) and xs[j] first in the second, a value at both
  // counts at least twice.
  lemma R5_twice(xs: seq<int>, i: int, j: int)
    requires 0 <= i < j < |xs| && xs[i] == xs[j]
    ensures multiset(xs)[xs[i]] >= 2
  {
    assert xs == xs[..j] + xs[j..];         // ◀ R5
  }

  // R6 · a lemma about ONE value, called at the value you need, changes the CONTEXT there.
  // R6_count is proved by Dafny's own induction (empty body). Its ensures mentions
  // Bought(n)[x]; a goal about xs[i] never mentions that term, so the call names it.
  lemma R6_count(n: int, x: int)
    ensures Bought(n)[x] == if 1 <= x <= n then 1 else 0
    decreases n
  {
  }

  lemma R6_range(xs: seq<int>, n: int, i: int)
    requires multiset(xs) <= Bought(n) && 0 <= i < |xs|
    ensures 1 <= xs[i] <= n
  {
    R6_count(n, xs[i]);                     // ◀ R6
  }

  // R7 · a `while` loop inside a lemma changes the GOAL LIST exactly as in a method: the
  // invariant must hold on entry and be kept by one pass, and after the loop the invariant and
  // the negated guard are all that is known. The loop is ghost: it only builds a proof. Here the
  // invariant carries "every element so far is nonnegative" along the sequence, and the body
  // links element k to element k - 1 (in the exercise, a step lemma on the pair does that).
  lemma R7_loop(t: seq<int>)
    requires |t| > 0 && t[0] >= 0 && forall i :: 0 < i < |t| ==> t[i] >= t[i - 1]
    ensures forall i :: 0 <= i < |t| ==> t[i] >= 0
  {
    var k := 0;
    while k < |t|
      invariant k <= |t|
      invariant forall i :: 0 <= i < k ==> t[i] >= 0          // ◀ R7
    {
      // ? assert k > 0 ==> t[k - 1] >= 0;
      if k > 0 {
        assert t[k] >= t[k - 1];                              // ◀ R7
      }
      k := k + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2: each kind of day keeps Counted. Buy writes slot hi, outside the shelf: the
  // frame lemma (R3), then the new book joins at the high end by unfolding (R1). Lend takes the
  // LOW end: the front lemma (R2). The lent list grows by one (R4, no step).
  lemma W1_buy(l: Lib, l': Lib)
    requires Counted(l) && Buy(l, l')
    ensures Counted(l')
  {
    R3_frame(l.m, l'.m, l.lo, l.hi);        // ◀ W1
  }

  lemma W1_lend(l: Lib, l': Lib)
    requires Counted(l) && Lend(l, l')
    ensures Counted(l')
  {
    R2_front(l.m, l.lo, l.hi);              // ◀ W1
  }

  // W2 · R6 + R5: Counted gives "no book lent twice" and "only bought books lent". From Counted,
  // multiset(lent)[x] <= Bought(n)[x] <= 1. Each forall statement names the count at the value
  // (R6); the second also splits lent at q (R5).
  lemma W2_once(l: Lib)
    requires Counted(l)
    ensures Once(l.lent)
    ensures forall i :: 0 <= i < |l.lent| ==> 1 <= l.lent[i] <= l.n
  {
    forall i | 0 <= i < |l.lent|
      ensures 1 <= l.lent[i] <= l.n
    {
      R6_count(l.n, l.lent[i]);             // ◀ W2
    }
    forall p, q | 0 <= p < q < |l.lent|
      ensures l.lent[p] != l.lent[q]
    {
      R6_count(l.n, l.lent[p]);             // ◀ W2
      assert l.lent == l.lent[..q] + l.lent[q..];   // ◀ W2
    }
  }

  // W3 · R7 + W1 + W2: no book is ever lent twice, on any run of days. A ghost loop carries
  // Counted along the run (index 0 by itself, index k from index k - 1 by the day's lemma);
  // then a forall statement turns Counted into Once at every index.
  lemma W3_days(d: seq<Lib>)
    requires Days(d)
    ensures forall k :: 0 <= k < |d| ==> Once(d[k].lent)
  {
    var j := 0;
    while j < |d|
      invariant j <= |d|
      invariant forall k :: 0 <= k < j ==> Counted(d[k])      // ◀ W3
    {
      if j > 0 {
        if Buy(d[j - 1], d[j]) {
          W1_buy(d[j - 1], d[j]);           // ◀ W3
        } else {
          W1_lend(d[j - 1], d[j]);          // ◀ W3
        }
      }
      j := j + 1;
    }
    forall k | 0 <= k < |d| {
      W2_once(d[k]);                        // ◀ W3
    }
  }
}
