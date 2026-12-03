// M039 | Segment tree: range-sum query | 15-20 min | cached aggregate invariant, range decomposition, proof about a given recursive function, automatic induction, slices of a concatenation
// GOAL
//   A segment tree stores a sequence of ints in its leaves. Leaf(v) holds one value. Node(l, r,
//   size, sum) holds two subtrees and CACHES two numbers about them. Size(t) and Total(t) read
//   the cache (1 and v for a leaf) without looking inside. ToSeq(t) is the sequence the tree
//   stands for, its leaves read left to right, and Sum(s) adds up a sequence s. Valid(t) says the
//   cache is right at every node: size == Size(l) + Size(r) and sum == Total(l) + Total(r).
//   Query(t, lo, hi) is the textbook range-sum query, GIVEN and frozen: with m = Size(l), a range
//   that covers the whole node is answered with the cached Total(t); a range inside l or inside r
//   goes down into that child (shifted by m for r); a range across m is split into two calls.
//   Prove QueryOk: on a valid tree, for lo <= hi <= |ToSeq(t)|, Query(t, lo, hi) equals
//   Sum(ToSeq(t)[lo..hi]), the sum of the leaves at positions lo, lo + 1, ..., hi - 1.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · QueryOk
  Every helper goes outside the spec region, after QueryOk's body.
  1. A helper about sequences, with {:induction false}: the sum of a concatenation is the sum of
     the parts, Sum(a + b) == Sum(a) + Sum(b). Induction on a, the sequence Sum peels (W1):  R1, W1
       a empty:     the R1 step for a + b == b;                                              R1
       a nonempty:  the R1 step for the tail (a + b)[1..], then the helper on a[1..].        R1
  2. The cache lemma, with {:induction false}: Valid(t) gives Size(t) == |ToSeq(t)| and
     Total(t) == Sum(ToSeq(t)). Match on t. A Leaf needs nothing. A Node(l, r, _, _): the
     cache lemma on l and on r, then the step-1 helper at ToSeq(l) and ToSeq(r), the two
     sequences that ToSeq(t) unfolds to by itself (W2's shape).                              R2, W2
  3. A slicing lemma about two plain sequences a and b (not trees), with
     requires lo <= hi <= |a| + |b|, and three bare equations about (a + b)[lo..hi], each
     behind its case's condition (==>): a range inside a; a range inside b (both bounds
     shifted by |a|); a range across the boundary, which is a[lo..|a|] + b[0..hi - |a|].
     In the body, assert each equation under its condition, `if <condition> { assert …; }`:
     each is proved element by element (R3's first probe).                                    R3
  4. QueryOk. Match on t. A Leaf needs nothing: Query and ToSeq unfold by themselves. A
     Node(l, r, _, _): the cache lemma on l (so m = Size(l) is |ToSeq(l)|), and the slicing
     lemma at ToSeq(l), ToSeq(r), lo, hi. Then, only when lo < m < hi, the step-1 helper at
     ToSeq(l)[lo..m] and ToSeq(r)[0..hi - m], the two slices that Query(l, lo, m) and
     Query(r, 0, hi - m) are about (W3's shape: the helper at the terms the calls
     produce).                                                                                R4, W3
     That is all: Query unfolds into its four cases by itself; QueryOk on the children, at
     each of Query's recursive calls, comes from automatic induction (R4's probe); and the
     whole node also has lo < m < hi (each child holds a leaf), so Total(t) is reached
     through Valid's sum == Total(l) + Total(r). Writing Query's four cases instead, with the
     calls QueryOk(l, lo, hi) and so on, also verifies once the whole-node case adds the
     cache lemma on t and assert ToSeq(t)[lo..hi] == ToSeq(t);.
  Checkpoints. In QueryOk, without the cache lemma on l: "a postcondition could not be proved
  on this return path" on QueryOk's ensures, pointing inside the if, plus "lower bound out of
  range" and twice "upper bound below lower bound or above length of sequence" at the slices
  of the step-1 call. Without the slicing lemma call, or without the step-1 call: the
  postcondition error, inside the if. The step-1 call without its if: "lower bound out of
  range" and "upper bound below lower bound or above length of sequence" at its two slices.
  Query's four cases with the calls on the children, without the assert (with or without the
  cache lemma on t): the postcondition error at the whole-node case. In the slicing lemma,
  without the inside-a or the inside-b equation: QueryOk's postcondition error, pointing at
  the if keyword (the path that skips the if); without the across equation: inside the if.
  The across equation written a[lo..] + b[..hi - |a|]: the slicing lemma verifies, but
  QueryOk gets the postcondition error inside the if (Query(l, lo, m) is about
  ToSeq(l)[lo..m], a different term). In the cache lemma, without either call on a child:
  the postcondition error at the Node case, on both conjuncts of its ensures; without the
  step-1 call: the same, on Total(t) == Sum(ToSeq(t)) only; with an empty body: both, at the
  body's opening brace. Without {:induction false} it verifies without the two calls on the
  children (automatic induction makes them), but never without the step-1 call. In the
  step-1 helper, without the step for a + b == b: the postcondition error at the empty
  branch; without the tail step or the call on a[1..]: at the nonempty branch (without
  {:induction false} it verifies without the call on a[1..]).
*/

// BEGIN SPEC
datatype Seg = Leaf(v: int) | Node(l: Seg, r: Seg, size: nat, sum: int)

function Size(t: Seg): nat
{
  match t
  case Leaf(_) => 1
  case Node(_, _, n, _) => n
}

function Total(t: Seg): int
{
  match t
  case Leaf(x) => x
  case Node(_, _, _, s) => s
}

ghost function ToSeq(t: Seg): seq<int>
{
  match t
  case Leaf(x) => [x]
  case Node(l, r, _, _) => ToSeq(l) + ToSeq(r)
}

ghost function Sum(s: seq<int>): int
{
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

ghost predicate Valid(t: Seg)
{
  match t
  case Leaf(_) => true
  case Node(l, r, n, s) => Valid(l) && Valid(r) && n == Size(l) + Size(r) && s == Total(l) + Total(r)
}

function Query(t: Seg, lo: nat, hi: nat): int
  requires lo <= hi
{
  match t
  case Leaf(x) => if lo == hi then 0 else x
  case Node(l, r, _, _) =>
    var m := Size(l);
    if lo == 0 && hi == Size(t) then Total(t)
    else if hi <= m then Query(l, lo, hi)
    else if m <= lo then Query(r, lo - m, hi - m)
    else Query(l, lo, m) + Query(r, 0, hi - m)
}

lemma QueryOk(t: Seg, lo: nat, hi: nat)
  requires Valid(t) && lo <= hi <= |ToSeq(t)|
  ensures Query(t, lo, hi) == Sum(ToSeq(t)[lo..hi])
// END SPEC
{
  match t
  case Leaf(_) =>
  case Node(l, r, _, _) =>
    ValidOk(l);
    SliceConcat(ToSeq(l), ToSeq(r), lo, hi);
    var m := Size(l);
    // WHY: at exactly the slices Query(l, lo, m) and Query(r, 0, hi - m) are about. QueryOk on
    // the children comes from automatic induction; lo < m < hi also holds for the whole node.
    if lo < m < hi {
      SumConcat(ToSeq(l)[lo..m], ToSeq(r)[0..hi - m]);
    }
}

lemma {:induction false} SumConcat(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    SumConcat(a[1..], b);
  }
}

lemma {:induction false} ValidOk(t: Seg)
  requires Valid(t)
  ensures Size(t) == |ToSeq(t)| && Total(t) == Sum(ToSeq(t))
{
  match t
  case Leaf(_) =>
  case Node(l, r, _, _) =>
    ValidOk(l);
    ValidOk(r);
    SumConcat(ToSeq(l), ToSeq(r));
}

// WHY: with an empty body the three equations fail under one solver seed in 32 (measured). One
// assert per equation, under its case condition, makes each a small proof of its own.
lemma SliceConcat(a: seq<int>, b: seq<int>, lo: nat, hi: nat)
  requires lo <= hi <= |a| + |b|
  ensures hi <= |a| ==> (a + b)[lo..hi] == a[lo..hi]
  ensures |a| <= lo ==> (a + b)[lo..hi] == b[lo - |a|..hi - |a|]
  ensures lo <= |a| <= hi ==> (a + b)[lo..hi] == a[lo..|a|] + b[0..hi - |a|]
{
  if hi <= |a| { assert (a + b)[lo..hi] == a[lo..hi]; }
  if |a| <= lo { assert (a + b)[lo..hi] == b[lo - |a|..hi - |a|]; }
  if lo <= |a| <= hi { assert (a + b)[lo..hi] == a[lo..|a|] + b[0..hi - |a|]; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Query is frozen; the proof is about its cases. Before QueryOk, write three helpers: Sum of a
    concatenation (W1), the cache lemma (R2's induction, W2's shape on a tree), and a lemma of
    slice equations about plain sequences (R3). QueryOk calls them; Dafny's automatic induction
    supplies QueryOk on the children (R4, W3).
H2. The cache lemma calls itself on l and r, then the Sum helper at ToSeq(l), ToSeq(r). The
    slicing lemma asserts each equation, under its case condition. In QueryOk's Node case: the
    cache lemma on t and l, the slicing lemma at ToSeq(l), ToSeq(r), lo, hi; in the across case
    also the Sum helper at ToSeq(l)[lo..m] and ToSeq(r)[0..hi - m] (W3).
H3. lemma {:induction false} SumConcat(a: seq<int>, b: seq<int>)
      ensures Sum(a + b) == Sum(a) + Sum(b)
    lemma {:induction false} ValidOk(t: Seg)
      requires Valid(t)
      ensures Size(t) == |ToSeq(t)| && Total(t) == Sum(ToSeq(t))
    lemma SliceConcat(a: seq<int>, b: seq<int>, lo: nat, hi: nat)
      requires lo <= hi <= |a| + |b|
      ensures hi <= |a| ==> (a + b)[lo..hi] == a[lo..hi]
      ensures |a| <= lo ==> (a + b)[lo..hi] == b[lo - |a|..hi - |a|]
      ensures lo <= |a| <= hi ==> (a + b)[lo..hi] == a[lo..|a|] + b[0..hi - |a|]
    across case: if lo < m < hi { SumConcat(ToSeq(l)[lo..m], ToSeq(r)[0..hi - m]); }
*/
