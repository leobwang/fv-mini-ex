// M161 | Search a two-level B+-tree of fan-out 3 | 15-20 min | B+-tree routing, while loop over separators, tuple result, nested Vec views, search-loop invariant, assert forall on a trigger term
// GOAL
//   A B+-tree keeps its (key, value) pairs only in its leaves; an internal node holds separator
//   keys that route a search to one child. Tree2 is a root over 1 to 3 leaves (fan-out 3):
//   seps are the separators (u64) and leaves[i] is leaf i, a Vec of (key, value) pairs
//   (u64, u64), at most 3 per leaf. Leaf i covers the keys k with seps[i - 1] <= k < seps[i]
//   (in_child(seps, i, k)), with no bound past either end, so a key equal to a separator
//   belongs to the leaf on its right (E117's convention). wf(t): seps.len() == leaves.len() - 1,
//   the separators strictly increase, each leaf's keys strictly increase, and every key of leaf
//   i is covered by leaf i. in_tree(t, k, v): some leaf holds the pair (k, v).
//   Return (c, r): c is the leaf the search descends to, the one that covers k
//   (in_child(seps, c, k)), and r is Some(v) with (k, v) in the tree, or None when no leaf
//   holds the key k. Read only leaf c, as a real B+-tree does (one leaf page per lookup): wf
//   already says that no other leaf can hold k.
//
// GUIDE
//   Entries R1–R5 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Tree2 {
    seps: Vec<u64>,
    leaves: Vec<Vec<(u64, u64)>>,
}

spec fn in_child(seps: Seq<u64>, i: int, k: u64) -> bool {
    &&& (i == 0 || seps[i - 1] <= k)
    &&& (i == seps.len() || k < seps[i])
}

spec fn wf(t: &Tree2) -> bool {
    &&& 1 <= t.leaves.len() <= 3
    &&& t.seps.len() + 1 == t.leaves.len()
    &&& forall|a: int, b: int| 0 <= a < b < t.seps.len() ==> #[trigger] t.seps[a] < #[trigger] t.seps[b]
    &&& forall|i: int| 0 <= i < t.leaves.len() ==> (#[trigger] t.leaves[i]).len() <= 3
    &&& forall|i: int, a: int, b: int|
            0 <= i < t.leaves.len() && 0 <= a < b < t.leaves[i].len() ==>
            #[trigger] t.leaves[i][a].0 < #[trigger] t.leaves[i][b].0
    &&& forall|i: int, j: int|
            0 <= i < t.leaves.len() && 0 <= j < t.leaves[i].len() ==>
            in_child(t.seps@, i, #[trigger] t.leaves[i][j].0)
}

spec fn in_tree(t: &Tree2, k: u64, v: u64) -> bool {
    exists|i: int, j: int|
        0 <= i < t.leaves.len() && 0 <= j < t.leaves[i].len() && #[trigger] t.leaves[i][j] == (k, v)
}
// END SPEC

/* SKELETON · search
  1. Route: count the separators at or below k with one loop,
     `while c < t.seps.len() && t.seps[c] <= k` (start c = 0, `decreases t.seps.len() - c`).
     The test is `<=`, so a key equal to a separator goes right. Invariants:
       c <= t.seps.len()                    bound; after the loop c == seps.len() || k < seps[c]   R1
       forall|a: int| 0 <= a < c ==> …      every separator passed is at or below k                R2
     After the loop, in_child(t.seps@, c as int, k) holds with no step (W1).
  2. Scan leaf c: `let leaf = &t.leaves[c];` and `for j in 0..leaf.len()`. Invariants:
       c < t.leaves.len()                   restated: the body forgets the routing facts           R3
       in_child(t.seps@, c as int, k)       restated, for the same reason                          R3
       leaf == t.leaves[c as int]           restated: the body forgets what `leaf` is              R3
       forall|jj: int| 0 <= jj < j ==> …    no key scanned so far is k                             R4
     In the body, when leaf[j].0 == k, return (c, Some(leaf[j].1)). The read leaf[j] is the
     term in_tree's `exists` is triggered on, so the witness needs no step (as in W2).
  3. After the scan loop, k is in no leaf: leaf c by the R4 invariant, the others by wf's ranges
     and step 1's facts (both still known after the loops). wf's forall fires only on a key
     t.leaves[i][j].0, while the `None` postcondition mentions only whole pairs: state it once on
     keys, `assert forall|i: int, j: int| … implies t.leaves[i][j].0 != k by { }` (empty body).
     Then return (c, None).                                                                    R5
  Checkpoints. Without the R1 invariant: "precondition not satisfied" at `&t.leaves[c]` and
  "invariant not satisfied before loop" on `c < t.leaves.len()`. Without the R2 invariant, or
  with the loop test `t.seps[c] < k` (equal keys routed left): "invariant not satisfied before
  loop" on `in_child(t.seps@, c as int, k)`. Without `c < t.leaves.len()`: "postcondition not
  satisfied" on `r.0 < t.leaves.len()` and on `r.1 matches Some(v) ==> in_tree(t, k, v)`, both
  at the return in the loop, and "note: recommendation not met" at `t.leaves[c as int]` in a
  later invariant. Without the in_child invariant: "postcondition not satisfied" on
  `in_child(t.seps@, r.0 as int, k)` at that return. Without `leaf == t.leaves[c as int]`:
  "postcondition not satisfied" on `r.1 matches Some(v) ==> …` at that return. Without the R4
  invariant: "assertion failed" at the R5 assert forall. Without the R5 assert forall:
  "postcondition not satisfied" on `r.1 is None ==> …`, at `(c, None)`.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn search(t: &Tree2, k: u64) -> (r: (usize, Option<u64>))
    requires
        wf(t),
    ensures
        r.0 < t.leaves.len(),
        in_child(t.seps@, r.0 as int, k),
        r.1 matches Some(v) ==> in_tree(t, k, v),
        r.1 is None ==> forall|v: u64| !in_tree(t, k, v),
// END SPEC
{
    let mut c: usize = 0;
    // WHY: `<=`, not `<`: a key equal to a separator belongs to the leaf on its right.
    while c < t.seps.len() && t.seps[c] <= k
        invariant
            c <= t.seps.len(),
            forall|a: int| 0 <= a < c ==> t.seps[a] <= k,
        decreases t.seps.len() - c,
    {
        c = c + 1;
    }
    let leaf = &t.leaves[c];
    for j in 0..leaf.len()
        invariant
            // WHY: the loop body sees only its invariants, so the routing facts are restated.
            c < t.leaves.len(),
            in_child(t.seps@, c as int, k),
            leaf == t.leaves[c as int],
            forall|jj: int| 0 <= jj < j ==> leaf[jj].0 != k,
    {
        if leaf[j].0 == k {
            return (c, Some(leaf[j].1));
        }
    }
    // WHY: wf's range forall fires only on a key t.leaves[i][j].0; the postcondition mentions
    // whole pairs, so state the fact on keys once.
    assert forall|i: int, j: int| 0 <= i < t.leaves.len() && 0 <= j < t.leaves[i].len() implies
        t.leaves[i][j].0 != k by {
    }
    (c, None)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Route first, as W1 does: count the separators at or below k (R1, R2). Leaf c is then the leaf
    that covers k, and the only one that can hold it. Scan it (R3, R4) and return (c, the value)
    when the key matches.
H2. Route loop invariants: c is at most seps.len() (R1), and every separator passed is <= k (R2).
    Scan loop invariants: c < leaves.len(), in_child(t.seps@, c as int, k) and
    leaf == t.leaves[c as int] (R3), and no key so far is k (R4). For `None`, wf's range forall
    must fire on keys: one assert forall that mentions t.leaves[i][j].0 for an arbitrary leaf i
    and entry j, as in W2 (R5).
H3. while c < t.seps.len() && t.seps[c] <= k
        invariant c <= t.seps.len(), forall|a: int| 0 <= a < c ==> t.seps[a] <= k,
    for j in 0..leaf.len()
        invariant c < t.leaves.len(), in_child(t.seps@, c as int, k), leaf == t.leaves[c as int],
            forall|jj: int| 0 <= jj < j ==> leaf[jj].0 != k,
    in it: if leaf[j].0 == k { return (c, Some(leaf[j].1)); }
    after it: assert forall|i: int, j: int| 0 <= i < t.leaves.len() && 0 <= j < t.leaves[i].len()
        implies t.leaves[i][j].0 != k by { }
    then (c, None)
*/
