/* Guide for H067 (Parallel-prefix (Sklansky) adder).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` (or `// ◀ Wk`) is a step that entry teaches. Comment it out
    (Cmd+/): the error that the step fixes appears. Uncomment it: the error goes away.
    cheatsheet.md lists, for every step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H067_sklansky_prefix_adder/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H067` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a running maximum and a count
by halves; no adders, no (g, p) pairs).
Assumed: M118 (induction by a recursive call under {:induction false}, appends, Val and ValSnoc).
*/
module H067Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  function Max(x: int, y: int): int { if x >= y then x else y }

  // RMax(xs)[k] is the largest of xs[0..k]: a running maximum. Like the exercise's Scan it is a
  // prefix computation built from the END: RMax(xs) is RMax of xs without its last element, plus
  // one more entry.
  function RMax(xs: seq<int>): seq<int>
    ensures |RMax(xs)| == |xs|
  {
    if |xs| == 0 then []
    else
      var r := RMax(xs[..|xs| - 1]);
      r + [if |r| == 0 then xs[|xs| - 1] else Max(xs[|xs| - 1], r[|r| - 1])]
  }

  // Cnt(xs) counts the positive elements, peeling off the FIRST element (like Val).
  function Cnt(xs: seq<int>): nat {
    if |xs| == 0 then 0 else (if xs[0] > 0 then 1 else 0) + Cnt(xs[1..])
  }

  // HCnt counts the same thing by halves, and AllPos checks "all positive" by halves: two
  // divide-and-conquer definitions, split at |xs| / 2 like the exercise's Sk.
  function HCnt(xs: seq<int>): nat {
    if |xs| == 0 then 0
    else if |xs| == 1 then (if xs[0] > 0 then 1 else 0)
    else HCnt(xs[..|xs| / 2]) + HCnt(xs[|xs| / 2..])
  }

  predicate AllPos(xs: seq<int>) {
    if |xs| == 0 then true
    else if |xs| == 1 then xs[0] > 0
    else AllPos(xs[..|xs| / 2]) && AllPos(xs[|xs| / 2..])
  }

  // Dbl(a) doubles every element: a sequence built by a comprehension, like the exercise's Gp.
  function Dbl(a: seq<int>): seq<int>
    ensures |Dbl(a)| == |a|
  {
    seq(|a|, k requires 0 <= k < |a| => 2 * a[k])
  }

  // A function from bool to bool, stored as its table: f0 is its value at false, f1 at true.
  // Comp(f, g) is "f after g".
  datatype Fn = Fn(f0: bool, f1: bool)
  function App(f: Fn, x: bool): bool { if x then f.f1 else f.f0 }
  function Comp(f: Fn, g: Fn): Fn { Fn(App(f, g.f0), App(f, g.f1)) }

  // ==== Part R ===============================================================================

  // R1 · a recursive call on the prefix xs[..n] (n == |xs| - 1), in a {:induction false} lemma,
  // changes the CONTEXT: the lemma's ensures at xs[..n] becomes known. That is the induction
  // hypothesis for a function built from the end, such as RMax: RMax(xs) unfolds to RMax(xs[..n])
  // plus one entry, and the call says something about RMax(xs[..n]). A slice of xs counts as
  // smaller, so no `decreases` is needed.
  lemma {:induction false} R1_top(xs: seq<int>, k: nat)
    requires k < |xs|
    ensures xs[k] <= RMax(xs)[|xs| - 1]
  {
    var n := |xs| - 1;
    if k < n {
      // ? assert xs[..n][k] == xs[k];
      R1_top(xs[..n], k);   // ◀ R1
    }
  }

  // R2 · `assert (xs + ys)[..|xs + ys| - 1] == xs + ys[..|ys| - 1];` changes the CONTEXT. To
  // unfold a function built from the end (RMax) on an append xs + ys, the verifier needs "xs + ys
  // without its last element is xs + (ys without its last element)". It does not see that by
  // itself; the assert compares the two element by element, and afterwards RMax(xs + ys) unfolds
  // to RMax(xs + ys[..|ys| - 1]) plus one entry.
  lemma R2_unfold(xs: seq<int>, ys: seq<int>)
    requires |xs| > 0 && |ys| > 0
    ensures RMax(xs + ys)
      == RMax(xs + ys[..|ys| - 1]) + [Max(ys[|ys| - 1], RMax(xs + ys[..|ys| - 1])[|xs| + |ys| - 2])]
  {
    // ? assert (xs + ys)[|xs + ys| - 1] == ys[|ys| - 1];
    assert (xs + ys)[..|xs + ys| - 1] == xs + ys[..|ys| - 1];   // ◀ R2
  }

  // R3 · `assert (xs + ys)[1..] == xs[1..] + ys;` changes the CONTEXT: the mirror image of R2, for
  // a function that peels off the FIRST element (Cnt here, Val in the exercise). Afterwards
  // Cnt(xs + ys) unfolds to xs[0]'s contribution plus Cnt(xs[1..] + ys), which the recursive call
  // knows about.
  lemma {:induction false} R3_cnt_app(xs: seq<int>, ys: seq<int>)
    ensures Cnt(xs + ys) == Cnt(xs) + Cnt(ys)
  {
    if |xs| == 0 {
      assert xs + ys == ys;
    } else {
      assert (xs + ys)[1..] == xs[1..] + ys;   // ◀ R3
      R3_cnt_app(xs[1..], ys);
    }
  }

  // R4 · `assert xs == xs[..m] + xs[m..];` changes the CONTEXT. A lemma about appends
  // (R3_cnt_app) speaks of Cnt(xs[..m] + xs[m..]); the goal speaks of Cnt(xs). The verifier
  // treats the two as different terms until the assert makes it compare the sequences. The same
  // move writes a sequence as its prefix plus its last elements: `assert s == s[..n] + [s[n]];`.
  lemma R4_split(xs: seq<int>, m: nat)
    requires m <= |xs|
    ensures Cnt(xs) == Cnt(xs[..m]) + Cnt(xs[m..])
  {
    R3_cnt_app(xs[..m], xs[m..]);
    // ? assert Cnt(xs[..m] + xs[m..]) == Cnt(xs);
    assert xs == xs[..m] + xs[m..];   // ◀ R4
  }

  // R5 · two recursive calls, on xs[..m] and on xs[m..], change the CONTEXT: one induction
  // hypothesis per half. A function defined by halves (AllPos) unfolds to its two halves, and
  // each half needs its own hypothesis. Both halves are slices of xs, so both calls count as
  // smaller (for |xs| > 1 neither half is all of xs).
  lemma {:induction false} R5_halves(xs: seq<int>)
    ensures AllPos(xs) <==> forall k :: 0 <= k < |xs| ==> xs[k] > 0
  {
    if |xs| > 1 {
      var m := |xs| / 2;
      R5_halves(xs[..m]);   // ◀ R5
      R5_halves(xs[m..]);   // ◀ R5
    }
  }

  // R6 · `assert Dbl(a[..n]) == Dbl(a)[..n];` changes the CONTEXT. The induction hypothesis
  // speaks of the comprehension built on the prefix, Dbl(a[..n]); unfolding RMax(Dbl(a)) gives the
  // prefix of the comprehension, Dbl(a)[..n]. Element by element they agree (the probe), but the
  // verifier does not compare the two sequences until the assert asks it to.
  lemma {:induction false} R6_prefix(a: seq<int>)
    requires |a| > 0
    ensures RMax(Dbl(a))[|a| - 1] == 2 * RMax(a)[|a| - 1]
  {
    var n := |a| - 1;
    if n > 0 {
      R6_prefix(a[..n]);
      // ? assert Dbl(a[..n])[n - 1] == Dbl(a)[n - 1];
      assert Dbl(a[..n]) == Dbl(a)[..n];   // ◀ R6
    }
  }

  // R7 · an equation between two datatype values with bool fields changes nothing: the verifier
  // decides it by itself, splitting on the booleans and comparing field by field. So
  // associativity of Comp needs no lemma (first probe). Order still matters: Comp is not
  // commutative, and the verifier finds that out too (second probe).
  lemma R7_assoc(f: Fn, g: Fn, h: Fn)
  {
    // ? assert Comp(f, Comp(g, h)) == Comp(Comp(f, g), h);
    // ? assert Comp(f, g) == Comp(g, f);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the running maximum of xs + ys starts with the running maximum of xs. An
  // induction on ys from the end: the empty ys (xs + ys is xs, said with an assert), then the
  // hypothesis on ys[..n] (R1) and the unfolding step (R2).
  lemma {:induction false} W1_stable(xs: seq<int>, ys: seq<int>)
    ensures RMax(xs + ys)[..|xs|] == RMax(xs)
  {
    if |ys| == 0 {
      assert xs + ys == xs;   // ◀ W1
    } else {
      var n := |ys| - 1;
      W1_stable(xs, ys[..n]);   // ◀ W1
      assert (xs + ys)[..|xs + ys| - 1] == xs + ys[..n];   // ◀ W1
    }
  }

  // W2 · R3 + R4 + R5: counting by halves gives the count. One hypothesis per half (R5), then
  // R4_split, which is R3's append lemma with R4's split of xs already inside it, so that it
  // speaks of Cnt(xs) and not of Cnt(xs[..m] + xs[m..]).
  lemma {:induction false} W2_hcnt(xs: seq<int>)
    ensures HCnt(xs) == Cnt(xs)
  {
    if |xs| > 1 {
      var m := |xs| / 2;
      W2_hcnt(xs[..m]);   // ◀ W2
      W2_hcnt(xs[m..]);   // ◀ W2
      R4_split(xs, m);   // ◀ W2
    }
  }
}
