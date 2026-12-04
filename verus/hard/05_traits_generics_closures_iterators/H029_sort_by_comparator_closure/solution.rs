// H029 | Sort price levels with a comparator closure | 45-90 min | comparator closure with a relational contract, laws as quantified requires on a Ghost spec_fn, multi-trigger, in-place swap with Vec::set, to_multiset permutation, multiset to membership, selection sort, milestones
// GOAL
//   sort_by(v, le, sle) sorts v in place with a comparator closure, as std's sort_by does. le is
//   the closure: le(a, b) answers "may a come before b?". The spec mentions le only through
//   le.requires((a, b)), "le may be called on a, b", and le.ensures((a, b), r), "r is an answer
//   le may give on a, b". sle is a spec relation passed as Ghost, and the tie (third requires)
//   says every answer is r == sle(a, b). sle's laws are a requires that the caller proves:
//   total_preorder(sle) means total (sle(a, b) || sle(b, a)) and transitive. On return v is
//   sorted_by sle (sle holds for every pair i < j) and is a permutation of the old v: the same
//   multiset (to_multiset counts how often each value occurs). Stability is not required. Any
//   correct sort passes; the SKELETON follows selection sort.
//   Then write best_bid_first. A Level is one price level of an order book: price_ticks is the
//   price in integer ticks, lots the quantity. Sort the book best bid first, that is by
//   descending price, with one call of sort_by (a sort written in the client also verifies, and
//   teaches nothing). Its last ensures says the first level's price is at least every price of
//   the old book.
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sort_by
  The body is generic: it never sees sle. It learns about sle only by calling le, through the tie,
  and it knows sle's laws only through total_preorder(sle).
  1. Selection sort: n = v.len() and one loop `for i in 0..n`. Each pass finds the position m of
     a least element of v[i..n) (the milestone min_index, step 2), then swaps v[i] and v[m] with
     two temporaries and two v.set calls (v.swap is not supported).                          R6
  2. min_index (MILESTONE) scans k with `for k in lo + 1..v.len()` and keeps the index m of the
     least element seen (a `while` loop also verifies, with `decreases v.len() - k`; without
     it: "loop must have a decreases clause"). Ask le(v[m], v[k]) (R1): le is a `&F`, and is
     called directly like that. The tie turns the answer into sle(v[m], v[k]) or its negation (R2).
     When the answer is false, totality gives sle(v[k], v[m]) (R3), and transitivity carries that
     to every element scanned so far (R4). Its invariants: lo <= m < k <= v.len(); the closure
     facts and total_preorder(sle), restated (R5); and the scanned region, which you write: what
     m is, relative to every j in [lo, k).                                                 R5, W1
  3. Invariants of the outer loop. Inside it the requires are not known, so restate:
       v.len() == n                                   the two sets keep the length          W2
       total_preorder(sle), le.requires on every pair, and the tie
                                                      min_index needs all three             R5
       v@.to_multiset() == old(v)@.to_multiset()      the permutation so far                W2
       the prefix v[0..i) is sorted by sle            sorted_by's formula, with bound i     W1
       the prefix is below the rest: write this one yourself. It is what lets the least
       element of the rest, placed at i, extend the sorted prefix.
  4. Call min_index(v, &le, Ghost(sle), i): v, a `&mut Vec<T>`, is accepted where `&Vec<T>` is
     expected, with no reborrow. Before the two sets, in a proof block, call the milestone
     lemma_swap_multiset(v@, i as int, m as int) (its body is one broadcast use, R6; that
     broadcast use written in the loop body also verifies, so the milestone is a convenience).
     The step "the prefix of length i + 1 is sorted and below the rest" needs no lemma: the
     verifier finds it by itself from the invariants and min_index's ensures. After the loop,
     i == n: the invariants are the ensures.
  Checkpoints. Without the lemma_swap_multiset call: "invariant not satisfied at end of loop
  body" on the multiset invariant. Without the restated le.requires, the tie or
  total_preorder(sle) in the outer loop: "precondition not satisfied" at the call of min_index.
  Without the prefix-below-the-rest invariant: "invariant not satisfied at end of loop body" on
  the sorted-prefix invariant. In min_index, without the restated le.requires: "Call to
  non-static function fails to satisfy `callee.requires(args)`" at le(v[m], v[k]); without the
  restated tie or total_preorder(sle): "invariant not satisfied at end of loop body" on the
  scanned region.
*/
// BEGIN SPEC
spec fn total_preorder<T>(sle: spec_fn(T, T) -> bool) -> bool {
    &&& forall|a: T, b: T| #[trigger] sle(a, b) || sle(b, a)
    &&& forall|a: T, b: T, c: T| #[trigger] sle(a, b) && #[trigger] sle(b, c) ==> sle(a, c)
}

spec fn sorted_by<T>(s: Seq<T>, sle: spec_fn(T, T) -> bool) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> sle(s[i], s[j])
}

fn sort_by<T: Copy, F: Fn(T, T) -> bool>(v: &mut Vec<T>, le: F, Ghost(sle): Ghost<spec_fn(T, T) -> bool>)
    requires
        total_preorder(sle),
        forall|a: T, b: T| #[trigger] le.requires((a, b)),
        forall|a: T, b: T, r: bool| #[trigger] le.ensures((a, b), r) ==> r == sle(a, b),
    ensures
        sorted_by(final(v)@, sle),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
// END SPEC
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            total_preorder(sle),
            forall|a: T, b: T| #[trigger] le.requires((a, b)),  // WHY: loops don't see the requires
            forall|a: T, b: T, r: bool| #[trigger] le.ensures((a, b), r) ==> r == sle(a, b),
            v@.to_multiset() == old(v)@.to_multiset(),
            forall|a: int, b: int| 0 <= a < b < i ==> sle(v[a], v[b]),
            forall|a: int, b: int| 0 <= a < i <= b < n ==> sle(v[a], v[b]),  // WHY: the next least element extends the prefix
    {
        let m = min_index(v, &le, Ghost(sle), i);
        proof {
            lemma_swap_multiset(v@, i as int, m as int);
        }
        let a = v[i];
        let b = v[m];
        v.set(i, b);
        v.set(m, a);
    }
}

// MILESTONE (optional: change or delete)
// The position of a least element of v[lo..): the inner loop of selection sort.
fn min_index<T: Copy, F: Fn(T, T) -> bool>(
    v: &Vec<T>,
    le: &F,
    Ghost(sle): Ghost<spec_fn(T, T) -> bool>,
    lo: usize,
) -> (m: usize)
    requires
        lo < v.len(),
        total_preorder(sle),
        forall|a: T, b: T| #[trigger] le.requires((a, b)),
        forall|a: T, b: T, r: bool| #[trigger] le.ensures((a, b), r) ==> r == sle(a, b),
    ensures
        lo <= m < v.len(),
        forall|k: int| lo <= k < v.len() ==> sle(v[m as int], v[k]),
{
    let mut m = lo;
    for k in lo + 1..v.len()
        invariant
            lo <= m < k <= v.len(),
            total_preorder(sle),  // WHY: a false answer means sle(v[k], v[m]) only by totality
            forall|a: T, b: T| #[trigger] le.requires((a, b)),
            forall|a: T, b: T, r: bool| #[trigger] le.ensures((a, b), r) ==> r == sle(a, b),
            forall|j: int| lo <= j < k ==> sle(v[m as int], v[j]),
    {
        if !le(v[m], v[k]) {
            m = k;
        }
    }
    m
}

// MILESTONE (optional: change or delete)
proof fn lemma_swap_multiset<T>(s: Seq<T>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures
        s.update(i, s[j]).update(j, s[i]).to_multiset() == s.to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

// MILESTONE (optional: change or delete)
// The head of a sorted permutation of t is sle-before every element of t.
proof fn lemma_head_is_first<T>(s: Seq<T>, t: Seq<T>, sle: spec_fn(T, T) -> bool)
    requires
        total_preorder(sle),
        sorted_by(s, sle),
        s.to_multiset() == t.to_multiset(),
    ensures
        forall|k: int| 0 <= k < t.len() ==> sle(s[0], #[trigger] t[k]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    assert forall|k: int| 0 <= k < t.len() implies sle(s[0], #[trigger] t[k]) by {
        assert(t.to_multiset().count(t[k]) > 0);  // WHY: fires the contains <==> count > 0 lemma
    }
}

/* SKELETON · best_bid_first
  1. Take a ghost snapshot of the book for the last ensures: let ghost before = book@;
  2. A closure literal |a: Level, b: Level| -> (r: bool) with no requires (two u32 compare
     without overflow). Its ensures: r is whether a's price is at least b's.                  R8
  3. A ghost spec closure for the same relation (let ghost best = |a: Level, b: Level| …;), then
     sort_by(book, the closure, Ghost(best)). sort_by's requires come by themselves: the tie
     from the closure's ensures, and total_preorder(best) from linear arithmetic, since the
     verifier applies a spec closure by itself. sort_by's ensures, with best applied, are the
     first two ensures.                                                                       R8
  4. The last ensures: book[0] is best-before every level of before. That is the milestone
     lemma_head_is_first(book@, before, best), called in a proof block. Its proof is one
     `assert forall … implies … by { … }` over k: the element t[k] of the old book has count > 0
     in the multiset, so the sorted s contains it (R7). The rest comes by itself: at index 0 by
     totality at (s[0], s[0]), elsewhere by sorted_by. An empty book needs no special case: call
     the lemma anyway (with no k, its ensures holds trivially).                               R7
  Checkpoints. A closure without its ensures: "precondition not satisfied" at the call of
  sort_by, pointing at the tie `forall|a: T, b: T, r: bool| …` (✘ `r == tmp%(a, b)`). The
  closure and the spec closure both with `>` for `>=` (the tie holds; `>` is not total):
  "precondition not satisfied" at the call of sort_by, pointing at total_preorder(sle), and at
  the call of lemma_head_is_first. The tree, for the lemma call, uses the bound name, not tmp%:
  `total_preorder(best) ✘` and, on the totality half, `best(b, a) ✘`. Changing only the spec
  closure to `>` gives the same report: the tie fails too (at equal prices ge answers true), but
  Verus reports one failed requires per call; the fix is a spec closure that is the closure's
  ensures. Without the lemma call: "postcondition not satisfied" on the last ensures. In
  lemma_head_is_first, without the count assert: "assertion failed" on the `implies` clause of
  the assert forall.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct Level {
    price_ticks: u32,
    lots: u32,
}

fn best_bid_first(book: &mut Vec<Level>)
    ensures
        final(book)@.to_multiset() == old(book)@.to_multiset(),
        forall|i: int, j: int| 0 <= i < j < final(book).len()
            ==> #[trigger] final(book)[i].price_ticks >= #[trigger] final(book)[j].price_ticks,
        forall|k: int| 0 <= k < old(book).len()
            ==> final(book)[0].price_ticks >= #[trigger] old(book)[k].price_ticks,
// END SPEC
{
    let ghost before = book@;
    let ge = |a: Level, b: Level| -> (r: bool)
        ensures
            r == (a.price_ticks >= b.price_ticks),
        {
            a.price_ticks >= b.price_ticks
        };
    let ghost best = |a: Level, b: Level| a.price_ticks >= b.price_ticks;
    sort_by(book, ge, Ghost(best));
    proof {
        lemma_head_is_first(book@, before, best);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Selection sort: for each i, find a least element of v[i..) with le (min_index) and swap it
    to i (R6). The verifier knows sle only through le's answers (R1, R2) and the two laws (R3,
    R4); every loop must restate them (R5). best_bid_first is one call of sort_by with a closure
    literal and a matching ghost spec closure (R8), then lemma_head_is_first (R7).
H2. min_index keeps "v[m] is sle-before every scanned element". A false answer from le(v[m],
    v[k]) gives sle(v[k], v[m]) by totality, then sle(v[k], v[j]) by transitivity (W1's chain).
    The outer loop keeps the multiset (W2), the sorted prefix, and "every prefix element is
    sle-before every element of the rest". lemma_head_is_first: every t[k] occurs in s (R7), and
    s[0] is sle-before every s[j] (sorted_by, and totality for j == 0).
H3. min_index: invariant lo <= m < k <= v.len(), the three restated requires,
        forall|j: int| lo <= j < k ==> sle(v[m as int], v[j]),
      body: if !le(v[m], v[k]) { m = k; }
    sort_by: invariant v.len() == n, the three restated requires,
        v@.to_multiset() == old(v)@.to_multiset(),
        forall|a: int, b: int| 0 <= a < b < i ==> sle(v[a], v[b]),
        forall|a: int, b: int| 0 <= a < i <= b < n ==> sle(v[a], v[b]),
      body: let m = min_index(v, &le, Ghost(sle), i);
        proof { lemma_swap_multiset(v@, i as int, m as int); } then swap with two v.set.
    lemma_head_is_first: assert forall|k: int| 0 <= k < t.len() implies sle(s[0], #[trigger] t[k])
      by { assert(t.to_multiset().count(t[k]) > 0); }
      (with broadcast use vstd::seq_lib::group_to_multiset_ensures; above it)
*/
