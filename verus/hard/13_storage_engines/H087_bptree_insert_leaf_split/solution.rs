// H087 | B+-tree insert with leaf split (height 2, fan-out 3) | 1-2 h | B+-tree insert, leaf split, Map view by recursion, induction lemmas on drop_last, Seq and Map extensionality, nested Vec set/insert/split_off, ghost snapshot, Ghost parameter, separator bounds, milestones
// GOAL
//   A B+-tree keeps its (key, value) pairs only in its leaves; the root holds separator keys
//   that route a key to one leaf. Tree2 is M161's root over 1 to 3 leaves (fan-out 3): seps are
//   the separators (u64) and leaves[i] is leaf i, a Vec of (key, value) pairs (u64, u64), at most
//   3 per leaf. Leaf i covers the keys k with seps[i - 1] <= k < seps[i] (in_child(seps, i, k)),
//   with no bound past either end, so a key equal to a separator belongs to the leaf on its
//   right (E117's convention). wf(t): seps.len() == leaves.len() - 1, the separators strictly
//   increase, each leaf's keys strictly increase, and every key of leaf i is covered by leaf i.
//   The tree's content is a vstd Map<u64, u64>, a finite map: m.contains_key(k) says k is a key,
//   m.insert(k, v) is m with k mapped to v (added or overwritten), and m1.union_prefer_right(m2)
//   has the keys of both, with m2's value where both have one. leaf_map(l) inserts a leaf's pairs
//   in order; tree_map(ls) is the union of the leaf maps from left to right; view(t) is
//   tree_map(t.leaves@).
//   Write insert(t, k, v): put k -> v into the leaf that covers k (overwrite k's value if k is
//   there). When that leaf would get a 4th entry it SPLITS into two leaves side by side, and the
//   right one's first key becomes a separator between them. The usual split is 2+2 (the leaf
//   keeps its first two entries, a new leaf with the last two goes right after it) and the
//   SKELETON uses it; the spec checks only wf and the view, so any well-formed split (3+1 too)
//   is accepted. wf sets no minimum fill, so a leaf may even be empty (a real B+-tree keeps each
//   leaf at least half full). With 3 leaves already there is no room for a 4th leaf (the root
//   itself would have to split, which this problem leaves out): insert returns false and
//   changes nothing.
//   ok ==> wf afterwards and view(final) == view(old).insert(k, v). !ok ==> nothing changed, k is
//   not in the old view, there are 3 leaves, and the leaf covering k holds 3 entries.
//   old(t) and final(t) are *t on entry and on return. A ghost value (`let ghost x = …;`, or a
//   `Ghost(x): Ghost<T>` parameter) exists only for the proof: the compiled code never has it.
//   Given and already proved, outside the spec: route and find (M161's separator loop and leaf
//   scan as helper fns) and lemma_wf_update (wf after one leaf is replaced). Five milestones
//   split the rest: one leaf lemma, two tree-view lemmas, a separator/wf lemma, and the split.
//
// GUIDE
//   Entries R1–R7 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used, milestones
//   included.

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

spec fn leaf_map(l: Seq<(u64, u64)>) -> Map<u64, u64>
    decreases l.len(),
{
    if l.len() == 0 {
        Map::empty()
    } else {
        leaf_map(l.drop_last()).insert(l.last().0, l.last().1)
    }
}

spec fn tree_map(ls: Seq<Vec<(u64, u64)>>) -> Map<u64, u64>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Map::empty()
    } else {
        tree_map(ls.drop_last()).union_prefer_right(leaf_map(ls.last()@))
    }
}

spec fn view(t: &Tree2) -> Map<u64, u64> {
    tree_map(t.leaves@)
}
// END SPEC

/* SKELETON · insert
  Given (frozen, nothing to write): Tree2, in_child, wf (M161's), leaf_map, tree_map and view.
  Given outside the spec (already proved; change them if you like): sorted(l), a leaf's keys
  strictly increase; upsert(l, p, k, v), the leaf after writing (k, v) at position p;
  lemma_wf_update, wf after leaf c is replaced by a sorted leaf of at most 3 entries that leaf c
  covers; route(t, k), the covering leaf c, whose ensures also say that no other leaf has key k;
  find(l, k), the first p whose key is not below k (keys before p are below k, keys from p on
  are >= k, keys after p are > k).
  Work bottom-up: lemmas first, insert last. Every view lemma is an induction on a
  drop_last-recursive spec fn: `if` on the base case, otherwise one recursive call on the
  shorter sequence (R1), after an `=~=` that writes the changed sequence's drop_last in the
  form the call needs (R2). Outside the milestones you write these helpers yourself:
       lemma_leaf_absent   no pair of l has key x ==> !leaf_map(l).contains_key(x)             R1
       lemma_tree_absent   no leaf has key x ==> !tree_map(ls).contains_key(x)
                           (the recursive call, plus lemma_leaf_absent on ls.last()@)            R1
       lemma_leaf_set      sorted(l), l[p].0 == k ==> leaf_map(l.update(p, (k, v))) ==
                           leaf_map(l).insert(k, v); base case p == l.len() - 1                 R1, R2
       lemma_leaf_insert   no key of l is k ==> leaf_map(l.insert(p, (k, v))) ==
                           leaf_map(l).insert(k, v); base case p == l.len()                     R1, R2
       lemma_leaf_concat   leaf_map(a + b) == leaf_map(a).union_prefer_right(leaf_map(b)),
                           induction on b                                                       R1, R2
  1. lemma_leaf_upsert (milestone): sortedness and coverage of the new leaf come by themselves.
     The map: lemma_leaf_set when l[p].0 == k, else lemma_leaf_insert.
  2. lemma_tree_update (milestone): W1's induction on ls, base case c == ls.len() - 1. In the
     step the last leaf lands on a map that already sends k to v; the two orders agree only if
     that leaf has no key k: lemma_leaf_absent on ls.last()@ (R3).                       R1, R2, R3, W1
  3. lemma_tree_split (milestone): W1's induction again. Base case c == ls.len() - 1: the new
     sequence minus its last TWO leaves is ls.drop_last() (one =~=); tree_map of the new
     sequence minus one leaf unfolds only when a line mentions it (assert its value); then
     lemma_leaf_concat on a@ and b@.                                                        R2, W1
  4. lemma_wf_split (milestone): one step. The new separator nl[2].0 must exceed seps[c - 1];
     the bound seps[c - 1] <= nl[0].0 is there, but nothing mentions nl[0].0 and nl[2].0
     together, so sorted(nl) never fires on that pair: assert it.                                R7
  5. split_leaf (milestone; the tree o before the upsert comes in as a Ghost parameter): as W2.
     A ghost snapshot of *t, split leaf c in place with split_off(2), read the separator from
     the right half, assert the snapshot's leaf =~= left half + right half, then Vec::insert
     the right half at c + 1 into leaves and the separator at c into seps. Call
     lemma_tree_split on the snapshot's leaves, assert t.leaves@ =~= o.leaves@.update(c,
     left).insert(c + 1, right), and call lemma_wf_split.                           R4, R5, R6, W2
  6. insert: c = route(t, k), p = find(&t.leaves[c], k), found = p < len && leaf[p].0 == k.
     a. Refuse when !found, leaf c has 3 entries and there are 3 leaves: call
        lemma_tree_absent on t.leaves@ and return false.
     b. Snapshot ot = *t (R6). Call lemma_leaf_upsert on leaf c BEFORE writing it. Then write in
        place (R4): t.leaves[c].set(p, (k, v)) when found, else t.leaves[c].insert(p, (k, v)).
     c. Call lemma_tree_update(ot.leaves@, c as int, t.leaves[c as int], k, v).
     d. If leaf c now has 4 entries, split_leaf(t, c, Ghost(ot)); otherwise call
        lemma_wf_update(ot, c as int, t.leaves[c as int], *t). The !ok clauses other than the
        view's need no step.
  Checkpoints (tools/check-file settings). insert without the lemma_tree_absent call:
  "postcondition not satisfied" on `!ok ==> !view(old(t)).contains_key(k)`. Without the
  lemma_leaf_upsert call: "precondition not satisfied" at the lemma_tree_update call, ✘ on
  `leaf_map(…) == leaf_map(….index(c).view()).insert(k, v)`, plus "Resource limit (rlimit)
  exceeded" on insert. Without the lemma_tree_update call: "postcondition not satisfied" on
  `ok ==> view(final(t)) == view(old(t)).insert(k, v)`. Without the split_leaf call:
  "postcondition not satisfied" on `ok ==> wf(final(t))`, ✘ on a leaf length `<= 3`. Without
  the lemma_wf_update call the reference insert still verifies, but it needs several times the
  solver resources, and after an unrelated change (split_leaf rewritten as a correct 3+1 split)
  the same insert usually fails with "Resource limit (rlimit) exceeded".
  split_leaf without the =~= on the halves: "precondition not satisfied" at the
  lemma_tree_split call (✘ on `….index(c).view() == ….view().add(right.view())`). Without the
  lemma_tree_split call: "postcondition not satisfied" on `view(final(t)) == view(old(t))`.
  Without the =~= on t.leaves@, or without `t.seps.insert(c, sep)`: "precondition not
  satisfied" at the lemma_wf_split call, on the leaves clause or the seps clause. Without the
  lemma_wf_split call: "postcondition not satisfied" on `wf(final(t))`, ✘ on the separators.
  lemma_wf_split without its assert: "postcondition not satisfied" on `wf(&t)`. In
  lemma_tree_update, without lemma_leaf_absent, either =~=, or the recursive call:
  "postcondition not satisfied" on its ensures. In lemma_tree_split, without the two-leaf
  =~=: "assertion failed" at the tree_map assert; without that assert, lemma_leaf_concat, the
  step's =~= or the recursive call: "postcondition not satisfied" on its ensures.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn insert(t: &mut Tree2, k: u64, v: u64) -> (ok: bool)
    requires
        wf(old(t)),
    ensures
        ok ==> wf(final(t)),
        ok ==> view(final(t)) == view(old(t)).insert(k, v),
        !ok ==> *final(t) == *old(t),
        !ok ==> !view(old(t)).contains_key(k),
        !ok ==> old(t).leaves.len() == 3,
        !ok ==> forall|i: int|
            0 <= i < old(t).leaves.len() && in_child(old(t).seps@, i, k) ==> old(t).leaves[i].len() == 3,
// END SPEC
{
    let c = route(t, k);
    let p = find(&t.leaves[c], k);
    let ghost ol = t.leaves[c as int]@;
    let found = p < t.leaves[c].len() && t.leaves[c][p].0 == k;
    if !found && t.leaves[c].len() == 3 && t.leaves.len() == 3 {
        proof {
            lemma_tree_absent(t.leaves@, k);
        }
        return false;
    }
    let ghost ot = *t;
    proof {
        lemma_leaf_upsert(ol, t.seps@, c as int, p as int, k, v);
    }
    if found {
        t.leaves[c].set(p, (k, v));
    } else {
        t.leaves[c].insert(p, (k, v));
    }
    proof {
        lemma_tree_update(ot.leaves@, c as int, t.leaves[c as int], k, v);
    }
    if t.leaves[c].len() == 4 {
        split_leaf(t, c, Ghost(ot));
    } else {
        proof {
            // WHY: wf of the changed tree holds without this call, but proving it inside insert
            // leaves the solver so much to search that insert can run out of resources.
            lemma_wf_update(ot, c as int, t.leaves[c as int], *t);
        }
    }
    true
}

// ---- Given (outside the spec: use them, change them, or ignore them) -------------------------

// sorted(l): the keys of l strictly increase.
spec fn sorted(l: Seq<(u64, u64)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < l.len() ==> l[a].0 < l[b].0
}

// upsert(l, p, k, v): l after writing (k, v) at p: overwrite when l[p] has key k, else insert.
spec fn upsert(l: Seq<(u64, u64)>, p: int, k: u64, v: u64) -> Seq<(u64, u64)> {
    if p < l.len() && l[p].0 == k {
        l.update(p, (k, v))
    } else {
        l.insert(p, (k, v))
    }
}

// lemma_wf_update: replacing leaf c of a well-formed tree by a sorted leaf of at most 3 entries,
// all covered by leaf c, keeps the tree well formed. The verifier proves it with no steps; call
// it rather than leave this fact to insert, whose proof then stays small.
proof fn lemma_wf_update(o: Tree2, c: int, nl: Vec<(u64, u64)>, t: Tree2)
    requires
        wf(&o),
        0 <= c < o.leaves.len(),
        nl.len() <= 3,
        sorted(nl@),
        forall|j: int| 0 <= j < nl.len() ==> in_child(o.seps@, c, #[trigger] nl[j].0),
        t.seps@ == o.seps@,
        t.leaves@ == o.leaves@.update(c, nl),
    ensures
        wf(&t),
{
}

// route(t, k): M161's separator loop. The leaf c that covers k; no other leaf holds key k.
fn route(t: &Tree2, k: u64) -> (c: usize)
    requires
        wf(t),
    ensures
        c < t.leaves.len(),
        in_child(t.seps@, c as int, k),
        forall|i: int, j: int|
            0 <= i < t.leaves.len() && i != c && 0 <= j < t.leaves[i].len() ==> t.leaves[i][j].0 != k,
{
    let mut c: usize = 0;
    while c < t.seps.len() && t.seps[c] <= k
        invariant
            c <= t.seps.len(),
            forall|a: int| 0 <= a < c ==> t.seps[a] <= k,
        decreases t.seps.len() - c,
    {
        c = c + 1;
    }
    c
}

// find(l, k): M161's leaf scan. The first position p whose key is not below k.
fn find(l: &Vec<(u64, u64)>, k: u64) -> (p: usize)
    requires
        sorted(l@),
    ensures
        p <= l.len(),
        forall|j: int| 0 <= j < p ==> l[j].0 < k,
        forall|j: int| p <= j < l.len() ==> k <= l[j].0,
        forall|j: int| p < j < l.len() ==> k < l[j].0,
{
    let mut p: usize = 0;
    while p < l.len() && l[p].0 < k
        invariant
            p <= l.len(),
            forall|j: int| 0 <= j < p ==> l[j].0 < k,
        decreases l.len() - p,
    {
        p = p + 1;
    }
    p
}

// MILESTONE (optional: change or delete)
// Leaf upsert: writing (k, v) at its place p keeps the leaf sorted and covered by leaf c, and
// its map becomes old.insert(k, v).
proof fn lemma_leaf_upsert(l: Seq<(u64, u64)>, s: Seq<u64>, c: int, p: int, k: u64, v: u64)
    requires
        sorted(l),
        0 <= p <= l.len(),
        forall|j: int| 0 <= j < p ==> l[j].0 < k,
        forall|j: int| p <= j < l.len() ==> k <= l[j].0,
        in_child(s, c, k),
        forall|j: int| 0 <= j < l.len() ==> in_child(s, c, #[trigger] l[j].0),
    ensures
        sorted(upsert(l, p, k, v)),
        forall|j: int|
            0 <= j < upsert(l, p, k, v).len() ==> in_child(s, c, #[trigger] upsert(l, p, k, v)[j].0),
        leaf_map(upsert(l, p, k, v)) == leaf_map(l).insert(k, v),
{
    if p < l.len() && l[p].0 == k {
        lemma_leaf_set(l, p, k, v);
    } else {
        lemma_leaf_insert(l, p, k, v);
    }
}

// MILESTONE (optional: change or delete)
// Tree view after replacing leaf c: if the new leaf's map is the old one's .insert(k, v), and
// no later leaf has key k, the tree's map becomes old.insert(k, v).
proof fn lemma_tree_update(ls: Seq<Vec<(u64, u64)>>, c: int, nl: Vec<(u64, u64)>, k: u64, v: u64)
    requires
        0 <= c < ls.len(),
        leaf_map(nl@) == leaf_map(ls[c]@).insert(k, v),
        forall|i: int, j: int| c < i < ls.len() && 0 <= j < ls[i].len() ==> ls[i][j].0 != k,
    ensures
        tree_map(ls.update(c, nl)) == tree_map(ls).insert(k, v),
    decreases ls.len(),
{
    let ls2 = ls.update(c, nl);
    if c == ls.len() - 1 {
        assert(ls2.drop_last() =~= ls.drop_last());
    } else {
        assert(ls2.drop_last() =~= ls.drop_last().update(c, nl));
        lemma_tree_update(ls.drop_last(), c, nl, k, v);
        // WHY: the last leaf goes on top of a map that already maps k to v; the two orders agree
        // only if the last leaf has no key k.
        lemma_leaf_absent(ls.last()@, k);
    }
}

// MILESTONE (optional: change or delete)
// Tree view after a split: replacing leaf c by a and inserting b right after it keeps the
// tree's map, when a followed by b is the old leaf.
proof fn lemma_tree_split(ls: Seq<Vec<(u64, u64)>>, c: int, a: Vec<(u64, u64)>, b: Vec<(u64, u64)>)
    requires
        0 <= c < ls.len(),
        ls[c]@ == a@ + b@,
    ensures
        tree_map(ls.update(c, a).insert(c + 1, b)) == tree_map(ls),
    decreases ls.len(),
{
    let ls2 = ls.update(c, a).insert(c + 1, b);
    if c == ls.len() - 1 {
        assert(ls2.drop_last().drop_last() =~= ls.drop_last());
        // WHY: tree_map(ls2) unfolds one level by itself; the level below unfolds only when a
        // line mentions it.
        assert(tree_map(ls2.drop_last()) == tree_map(ls.drop_last()).union_prefer_right(leaf_map(a@)));
        lemma_leaf_concat(a@, b@);
    } else {
        assert(ls2.drop_last() =~= ls.drop_last().update(c, a).insert(c + 1, b));
        lemma_tree_split(ls.drop_last(), c, a, b);
    }
}

// MILESTONE (optional: change or delete)
// Separator insertion: splitting the sorted, covered 4-entry leaf nl at c into a = nl[0..2) and
// b = nl[2..4), with nl[2].0 inserted into seps at c, gives a well-formed tree.
proof fn lemma_wf_split(o: Tree2, c: int, nl: Seq<(u64, u64)>, a: Vec<(u64, u64)>, b: Vec<(u64, u64)>, t: Tree2)
    requires
        wf(&o),
        o.leaves.len() <= 2,
        0 <= c < o.leaves.len(),
        nl.len() == 4,
        sorted(nl),
        forall|j: int| 0 <= j < 4 ==> in_child(o.seps@, c, #[trigger] nl[j].0),
        a@ == nl.subrange(0, 2),
        b@ == nl.subrange(2, 4),
        t.seps@ == o.seps@.insert(c, nl[2].0),
        t.leaves@ == o.leaves@.update(c, a).insert(c + 1, b),
    ensures
        wf(&t),
{
    // WHY: the new separator nl[2].0 is above seps[c - 1] because nl[0].0 is. sorted(nl) gives
    // nl[0].0 < nl[2].0 only when a line mentions both keys; the rest of wf follows by itself.
    assert(nl[0].0 < nl[2].0);
}

// MILESTONE (optional: change or delete)
// Split the 4-entry leaf c (o is the tree before the upsert that filled it).
fn split_leaf(t: &mut Tree2, c: usize, Ghost(o): Ghost<Tree2>)
    requires
        wf(&o),
        o.leaves.len() <= 2,
        c < o.leaves.len(),
        old(t).seps@ == o.seps@,
        old(t).leaves@ == o.leaves@.update(c as int, old(t).leaves[c as int]),
        old(t).leaves[c as int].len() == 4,
        sorted(old(t).leaves[c as int]@),
        forall|j: int| 0 <= j < 4 ==> in_child(o.seps@, c as int, #[trigger] old(t).leaves[c as int][j].0),
    ensures
        wf(final(t)),
        view(final(t)) == view(old(t)),
{
    let ghost mid = *t;
    let right = t.leaves[c].split_off(2);
    let sep = right[0].0;
    assert(mid.leaves[c as int]@ =~= t.leaves[c as int]@ + right@);
    t.leaves.insert(c + 1, right);
    t.seps.insert(c, sep);
    proof {
        lemma_tree_split(mid.leaves@, c as int, t.leaves[c as int], right);
        assert(t.leaves@ =~= o.leaves@.update(c as int, t.leaves[c as int]).insert(c + 1, right));
        lemma_wf_split(o, c as int, mid.leaves[c as int]@, t.leaves[c as int], right, *t);
    }
}

// ---- the solution's own helpers ---------------------------------------------------------------

proof fn lemma_leaf_absent(l: Seq<(u64, u64)>, x: u64)
    requires
        forall|j: int| 0 <= j < l.len() ==> l[j].0 != x,
    ensures
        !leaf_map(l).contains_key(x),
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_leaf_absent(l.drop_last(), x);
    }
}

proof fn lemma_tree_absent(ls: Seq<Vec<(u64, u64)>>, x: u64)
    requires
        forall|i: int, j: int| 0 <= i < ls.len() && 0 <= j < ls[i].len() ==> ls[i][j].0 != x,
    ensures
        !tree_map(ls).contains_key(x),
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_tree_absent(ls.drop_last(), x);
        lemma_leaf_absent(ls.last()@, x);
    }
}

proof fn lemma_leaf_set(l: Seq<(u64, u64)>, p: int, k: u64, v: u64)
    requires
        sorted(l),
        0 <= p < l.len(),
        l[p].0 == k,
    ensures
        leaf_map(l.update(p, (k, v))) == leaf_map(l).insert(k, v),
    decreases l.len(),
{
    let l2 = l.update(p, (k, v));
    if p == l.len() - 1 {
        assert(l2.drop_last() =~= l.drop_last());
    } else {
        assert(l2.drop_last() =~= l.drop_last().update(p, (k, v)));
        lemma_leaf_set(l.drop_last(), p, k, v);
    }
}

proof fn lemma_leaf_insert(l: Seq<(u64, u64)>, p: int, k: u64, v: u64)
    requires
        0 <= p <= l.len(),
        forall|j: int| 0 <= j < l.len() ==> l[j].0 != k,
    ensures
        leaf_map(l.insert(p, (k, v))) == leaf_map(l).insert(k, v),
    decreases l.len(),
{
    let l2 = l.insert(p, (k, v));
    if p == l.len() {
        assert(l2.drop_last() =~= l);
    } else {
        assert(l2.drop_last() =~= l.drop_last().insert(p, (k, v)));
        lemma_leaf_insert(l.drop_last(), p, k, v);
    }
}

proof fn lemma_leaf_concat(a: Seq<(u64, u64)>, b: Seq<(u64, u64)>)
    ensures
        leaf_map(a + b) == leaf_map(a).union_prefer_right(leaf_map(b)),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_leaf_concat(a, b.drop_last());
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. Each view lemma is one induction (R1) on the sequence its spec fn recurses on,
    with an `=~=` that lines up the changed sequence's drop_last with the recursive call (R2).
    insert is route, find, refuse-or-write, then split_leaf when the leaf reached 4 entries
    and lemma_wf_update when it did not.
H2. Leaf level: lemma_leaf_set and lemma_leaf_insert (base cases p == len - 1 and p == len),
    lemma_leaf_absent, lemma_leaf_concat (induction on b). Tree level (W1): lemma_tree_update
    needs lemma_leaf_absent on the last leaf in its step (R3); lemma_tree_split's base case
    drops two leaves and needs one tree_map value asserted, then lemma_leaf_concat.
    lemma_wf_split is one assert on two keys of nl (R7). split_leaf: ghost snapshot,
    split_off(2), two Vec::insert calls, then the two lemmas (R4–R6, W2).
H3. lemma_tree_update step:  assert(ls.update(c, nl).drop_last() =~= ls.drop_last().update(c, nl));
        lemma_tree_update(ls.drop_last(), c, nl, k, v); lemma_leaf_absent(ls.last()@, k);
    lemma_tree_split base:  let ls2 = ls.update(c, a).insert(c + 1, b);
        assert(ls2.drop_last().drop_last() =~= ls.drop_last());
        assert(tree_map(ls2.drop_last()) == tree_map(ls.drop_last()).union_prefer_right(leaf_map(a@)));
        lemma_leaf_concat(a@, b@);
    lemma_wf_split:  assert(nl[0].0 < nl[2].0);
    split_leaf:  let ghost mid = *t; let right = t.leaves[c].split_off(2); let sep = right[0].0;
        assert(mid.leaves[c as int]@ =~= t.leaves[c as int]@ + right@);
        t.leaves.insert(c + 1, right); t.seps.insert(c, sep);
        proof { lemma_tree_split(mid.leaves@, c as int, t.leaves[c as int], right);
            assert(t.leaves@ =~= o.leaves@.update(c as int, t.leaves[c as int]).insert(c + 1, right));
            lemma_wf_split(o, c as int, mid.leaves[c as int]@, t.leaves[c as int], right, *t); }
*/
