/* Guide for M184 (Price-time priority insert).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/16_trading_systems_and_ledgers/M184_price_time_priority_insert/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M184` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the ask side, a cancel).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, datatypes and
field access `o.px`, sequences and slices `s[..k]`).
*/
module M184Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The ASK (sell) side of a book, which is the mirror of the exercise's bid side. An Offer has a
  // price px in integer ticks and a timestamp ts. Better(a, b): a has priority over b on the ask
  // side, the LOWER price first, and at equal price the earlier ts first. AskSorted(s): every
  // entry of s is Better than every later one (the all-pairs form).
  datatype Offer = Offer(px: int, ts: nat)

  predicate Better(a: Offer, b: Offer) {
    a.px < b.px || (a.px == b.px && a.ts < b.ts)
  }

  predicate AskSorted(s: seq<Offer>) {
    forall i, j :: 0 <= i < j < |s| ==> Better(s[i], s[j])
  }

  // ==== Part R ===============================================================================

  // R1 · the second key of a two-key order changes the CONTEXT needed for a goal Better(a, b):
  // at equal price, only the timestamps can order a and b. A fact a.ts < b.ts (here a
  // `requires`; in a book, "the new order is newer than every resting one") is what makes
  // Better(a, b) provable. The order is strict: Better(b, a) is then false, and no offer is
  // Better than itself.
  lemma R1_tie(a: Offer, b: Offer)
    requires a.px == b.px
    requires a.ts < b.ts        // ◀ R1
    ensures Better(a, b)
  {
    // ? assert !Better(b, a);
  }

  // R2 · a pairwise (all-pairs) sortedness fact changes the CONTEXT: AskSorted(s) gives
  // Better(s[i], s[j]) for ANY i < j directly, once both terms s[i] and s[j] appear in the
  // proof (the forall's trigger is the pair {s[i], s[j]}). No chain of neighbours is needed.
  lemma R2_pair(s: seq<Offer>)
    requires AskSorted(s)       // ◀ R2
    requires |s| >= 3
    ensures s[0].px <= s[2].px
  {
    // ? assert Better(s[0], s[2]);
  }

  // R3 · a goal AskSorted(a + b) (sortedness of a concatenation) is a GOAL over every pair of
  // a + b. Pairs inside a come from AskSorted(a), pairs inside b from AskSorted(b), and the
  // pairs ACROSS the join need their own fact: every element of a is Better than every element
  // of b. With those three the verifier proves it with no step.
  lemma R3_concat(a: seq<Offer>, b: seq<Offer>)
    requires AskSorted(a) && AskSorted(b)
    requires forall i, j :: 0 <= i < |a| && 0 <= j < |b| ==> Better(a[i], b[j])   // ◀ R3
    ensures AskSorted(a + b)
  {
  }

  // R4 · a scan loop `while i < |s| && C(s[i])` with invariants changes the GOAL LIST. The guard
  // reads s[i] only when i < |s| (&& short-circuits), so the loop stops at the first element
  // that fails C, or at the end. Two invariants carry what the loop learned: the bound
  // i <= |s| (without it, s[k] for k < i is not known to be in range), and "every element passed
  // satisfies C". Write the bound first: each invariant is checked to be well formed using only
  // the invariants above it. After the loop the negated guard adds: i == |s|, or s[i] fails C.
  method R4_scan(s: seq<Offer>, lim: int) returns (i: nat)
    ensures i <= |s|
    ensures forall k :: 0 <= k < i ==> s[k].px <= lim
    ensures i == |s| || s[i].px > lim
  {
    i := 0;
    while i < |s| && s[i].px <= lim
      invariant i <= |s|                                  // ◀ R4
      invariant forall k :: 0 <= k < i ==> s[k].px <= lim // ◀ R4
    {
      i := i + 1;
    }
    // ? assert i == |s| || s[i].px > lim;
  }

  // R5 · `assert s == s[..i] + s[i..];` changes the CONTEXT. The verifier knows
  // multiset(u + v) == multiset(u) + multiset(v) only on a WRITTEN u + v. To relate multiset(s)
  // to its pieces, s itself must be known equal to the concatenation of its slices: the assert
  // compares the two sequences element by element (extensionality), and afterwards multiset(s)
  // splits.
  lemma R5_split(s: seq<int>, i: nat, x: int)
    requires i <= |s|
    ensures multiset(s[..i] + [x] + s[i..]) == multiset(s) + multiset{x}
  {
    // ? assert multiset(s) == multiset(s[..i]) + multiset(s[i..]);
    // ? assert multiset(s[..i] + s[i..]) == multiset(s[..i]) + multiset(s[i..]);
    assert s == s[..i] + s[i..];     // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: a buy limit order at price lim crosses the asks priced at or below lim. On a
  // sorted ask side those form a prefix s[..n]. The scan (R4) finds n; the negated guard says
  // only that s[n] is above lim, and AskSorted (R2) extends that to every later offer.
  method W1_crossed(s: seq<Offer>, lim: int) returns (n: nat)
    requires AskSorted(s)          // ◀ W1
    ensures n <= |s|
    ensures forall k :: 0 <= k < n ==> s[k].px <= lim
    ensures forall k :: n <= k < |s| ==> s[k].px > lim
  {
    n := 0;
    while n < |s| && s[n].px <= lim
      invariant n <= |s|
      invariant forall k :: 0 <= k < n ==> s[k].px <= lim   // ◀ W1
    {
      n := n + 1;
    }
    // ? assert n < |s| ==> s[n].px > lim;
  }

  // W2 · R3 + R5: cancel the offer at index i. The rest stays sorted with no step (every pair of
  // the result is a pair of s, R3's three groups). The multiset loses exactly s[i], once s is
  // written as the three pieces around i (R5).
  method W2_cancel(s: seq<Offer>, i: nat) returns (r: seq<Offer>)
    requires AskSorted(s)
    requires i < |s|
    ensures AskSorted(r)
    ensures multiset(r) == multiset(s) - multiset{s[i]}
  {
    r := s[..i] + s[i + 1..];
    assert s == s[..i] + [s[i]] + s[i + 1..];   // ◀ W2
  }
}
