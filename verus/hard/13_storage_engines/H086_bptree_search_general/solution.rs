// H086 | B+-tree search at any height | 45-90 min | recursive enum over Vec<Box<..>>, exec recursion with decreases self, Ghost parameters, index and structural induction, choose, Seq concatenation membership, B+-tree routing, loop invariant against a recursive spec fn [R40]
// GOAL
//   A B+-tree keeps its (key, value) pairs only in its leaves; an internal node holds separator
//   keys that route a search to one child. Here a Node is a Leaf (keys[j] maps to vals[j], both
//   u64) or an Internal node (separators seps and children, each child a Box<Node>), of any
//   height and fan-out. flat(n) is the sequence of every (key, value) pair in n, leaf by leaf
//   from left to right: a leaf's pairs are leaf_pairs(keys, vals), and an internal node's are
//   flat_from(n, 0), where flat_from(n, i) is child i's pairs followed by flat_from(n, i + 1),
//   empty past the last child. nkids(n) is the number of children (0 for a leaf).
//   bounded(n, lo, hi), with lo and hi unbounded integers, is the B+-tree invariant: a leaf has
//   keys.len() == vals.len() and strictly increasing keys, all in [lo, hi); an internal node has
//   seps.len() + 1 children and strictly increasing seps, all strictly between lo and hi, and
//   child i is bounded by [child_lo(seps, lo, i), child_hi(seps, hi, i)): seps[i - 1] to
//   seps[i], with lo before the first separator and hi after the last. So a key equal to a
//   separator belongs to the child on its right (E116).
//   route_from(seps, k, c) starts at c and moves on past each separator at or below k:
//   route_from(seps, k, 0) is the child a search for k descends to. reached_leaf(n, k) is the
//   pairs of the leaf this descent reaches from n, one child per level.
//   s.contains(x): x occurs in the sequence s. Write search: return Some(v) with (k, v) in
//   reached_leaf(self, k) and in flat(self), or None when no pair of flat(self) has the key k.
//   The last ensures is the converse: whenever (k, v) is in flat(self), the result is Some(v). So
//   search returns Some(v) exactly when (k, v) is in flat(self).
//   Descend to one child per level, as a real B+-tree does: a search that tries every child
//   and returns the first Some fails the reached_leaf clause. lo and hi are Ghost
//   parameters: they exist only for the proof, a caller passes Ghost(e) for any spec value e
//   (Ghost(0) and Ghost(0x1_0000_0000_0000_0000) at a root), and exec code never reads them.
//   In the milestones, n is Internal tests the variant and n->children reads its field.
//
// GUIDE
//   Entries R1–R8 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used. It also plans
//   the four milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Node {
    Leaf { keys: Vec<u64>, vals: Vec<u64> },
    Internal { seps: Vec<u64>, children: Vec<Box<Node>> },
}

spec fn nkids(n: Node) -> int {
    match n {
        Node::Leaf { .. } => 0,
        Node::Internal { children, .. } => children.len() as int,
    }
}

spec fn leaf_pairs(keys: Seq<u64>, vals: Seq<u64>) -> Seq<(u64, u64)> {
    Seq::new(keys.len(), |j: int| (keys[j], vals[j]))
}

spec fn flat(n: Node) -> Seq<(u64, u64)>
    decreases n, 1int,
{
    match n {
        Node::Leaf { keys, vals } => leaf_pairs(keys@, vals@),
        Node::Internal { .. } => flat_from(n, 0),
    }
}

spec fn flat_from(n: Node, i: int) -> Seq<(u64, u64)>
    decreases n, 0int, nkids(n) - i,
{
    match n {
        Node::Leaf { .. } => Seq::empty(),
        Node::Internal { children, .. } =>
            if 0 <= i < children.len() { flat(*children[i]) + flat_from(n, i + 1) } else { Seq::empty() },
    }
}

spec fn child_lo(seps: Seq<u64>, lo: int, i: int) -> int {
    if i == 0 { lo } else { seps[i - 1] as int }
}

spec fn child_hi(seps: Seq<u64>, hi: int, i: int) -> int {
    if i == seps.len() { hi } else { seps[i] as int }
}

spec fn route_from(seps: Seq<u64>, k: u64, c: int) -> int
    decreases seps.len() - c,
{
    if 0 <= c < seps.len() && seps[c] <= k { route_from(seps, k, c + 1) } else { c }
}

spec fn reached_leaf(n: Node, k: u64) -> Seq<(u64, u64)>
    decreases n,
{
    match n {
        Node::Leaf { keys, vals } => leaf_pairs(keys@, vals@),
        Node::Internal { seps, children } => {
            let c = route_from(seps@, k, 0);
            if 0 <= c < children.len() { reached_leaf(*children[c], k) } else { Seq::empty() }
        },
    }
}

spec fn bounded(n: Node, lo: int, hi: int) -> bool
    decreases n,
{
    match n {
        Node::Leaf { keys, vals } => {
            &&& keys.len() == vals.len()
            &&& forall|j: int| 0 <= j < keys.len() ==> lo <= #[trigger] keys[j] < hi
            &&& forall|a: int, b: int| 0 <= a < b < keys.len() ==> #[trigger] keys[a] < #[trigger] keys[b]
        },
        Node::Internal { seps, children } => {
            &&& children.len() == seps.len() + 1
            &&& forall|j: int| 0 <= j < seps.len() ==> lo < #[trigger] seps[j] < hi
            &&& forall|a: int, b: int| 0 <= a < b < seps.len() ==> #[trigger] seps[a] < #[trigger] seps[b]
            &&& forall|i: int| 0 <= i < children.len() ==>
                    bounded(*#[trigger] children[i], child_lo(seps@, lo, i), child_hi(seps@, hi, i))
        },
    }
}
// END SPEC

impl Node {

/* SKELETON · search
  A. The four milestones at the end of the file first; search uses all of them.
     search_leaf: M161's leaf scan, `for j in 0..keys.len()`. Invariants:
       keys.len() == vals.len()               restated: the read vals[j] needs it
       forall|jj: int| 0 <= jj < j ==> …      no key scanned so far is k
     On a match, name the witness position before returning Some(vals[j]):
       assert(leaf_pairs(keys@, vals@)[j as int] == …);                                       R1
     After the loop, None needs no step.
     lemma_flat_from_contains (concatenation membership): after its ensures, write
       decreases nkids(n) - i,
       and if i < nkids(n): the call at i + 1 (R2), then the vstd concat lemma at
       flat(*n->children[i]), flat_from(n, i + 1) and p (R3).
     lemma_keys_in_bounds: decreases n, then match n. Leaf: nothing to write. Internal: the
       concatenation milestone at i = 0 says some child holds p; choose that j (R6) and call
       this lemma on *children[j] with child j's own bounds child_lo(…), child_hi(…) (R5).
     lemma_route_excludes: if child j held (k, v), lemma_keys_in_bounds would put k in child
       j's bounds; with j != c the routing facts rule that out. One `if … { call }`.
  B. search.
  1. After END SPEC, before `{`:  decreases self,                                            R7
  2. match self. A Leaf { keys, vals }: return search_leaf(keys, vals, k).
  3. An Internal { seps, children }: M161's routing loop counts the separators at or below k,
     `while c < seps.len() && seps[c] <= k` from c = 0. Invariants:
       c <= seps.len()                        bound; also makes children[c] a valid child
       forall|a: int| 0 <= a < c ==> …        every separator passed is at or below k
       route_from(seps@, k, c as int) == …    the loop takes route_from's steps               R8
     After the loop, c == route_from(seps@, k, 0): reached_leaf(*self, k) is child c's.
  4. Recurse on child c with child c's bounds as the Ghost arguments:
       let r = children[c].search(k, Ghost(child_lo(seps@, lo, c as int)), Ghost(…));         R7
  5. A proof block about r, then return r:                                                   W1
       match r, case Some(v): lemma_flat_from_contains(*self, 0, (k, v)) carries (k, v) up from
       child c into flat(*self); the reached_leaf clause needs no step after step 3.
       The converse, for both cases of r: one assert forall over v (R4), flat(*self) holds
       (k, v) implies r == Some(v). Its body calls lemma_flat_from_contains for that v, then
       chooses the child j holding (k, v) (R6): for j == c the recursive call's own converse
       gives r == Some(v), and j != c is ruled out by lemma_route_excludes. The None clause
       follows from it. In a Leaf the converse needs no step: strictly increasing keys (from
       bounded) hold k at most once.
  Checkpoints. Without the decreases line: "recursive function must have a decreases clause"
  (nothing is verified). Without `c <= seps.len()`: "precondition not satisfied" and "could not
  prove termination", both at the recursive call. Without the forall invariant:
  "precondition not satisfied" at the lemma_route_excludes call. Without the route_from
  invariant: "postcondition not satisfied" on
  `r matches Some(v) ==> reached_leaf(*self, k).contains((k, v))`. With the test `seps[c] < k`
  (an equal key routed left): both of the last two errors. Without the Some arm's call:
  "postcondition not satisfied" on `r matches Some(v) ==> flat(*self).contains((k, v))`.
  Without the assert forall: "postcondition not satisfied" twice, on the None clause and on
  the last clause. With an assert forall in the None case only
  (`!flat(*self).contains((k, v))`): "postcondition not satisfied" on the last clause.
  Without the lemma_route_excludes call: "assertion failed" at the assert forall. Without the
  lemma_flat_from_contains call in its body: that "assertion failed" too, plus "precondition
  not satisfied" at lemma_route_excludes and
  "note: recommendation not met: cannot prove that there exists values …" at the choose.
  Milestones. Without the R1 assert: "postcondition not satisfied" on
  `r matches Some(v) ==> leaf_pairs(keys@, vals@).contains((k, v))`. Without the invariant
  keys.len() == vals.len(): "precondition not satisfied" at `return Some(vals[j]);`, plus
  "note: recommendation not met" at `vals[j as int]` in the R1 assert. Without a lemma's
  decreases line: "recursive function must have a decreases clause". Without either call
  in lemma_flat_from_contains: "postcondition not satisfied" on its ensures. In
  lemma_keys_in_bounds without the concatenation call: "could not prove termination" and
  "precondition not satisfied" at the recursive call, and the same choose note.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
    fn search(&self, k: u64, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>) -> (r: Option<u64>)
        requires
            bounded(*self, lo, hi),
        ensures
            r matches Some(v) ==> reached_leaf(*self, k).contains((k, v)),
            r matches Some(v) ==> flat(*self).contains((k, v)),
            r is None ==> forall|v: u64| !flat(*self).contains((k, v)),
            forall|v: u64| #[trigger] flat(*self).contains((k, v)) ==> r == Some(v),
// END SPEC
        decreases self,
    {
        match self {
            Node::Leaf { keys, vals } => search_leaf(keys, vals, k),
            Node::Internal { seps, children } => {
                let mut c: usize = 0;
                while c < seps.len() && seps[c] <= k
                    invariant
                        c <= seps.len(),
                        forall|a: int| 0 <= a < c ==> seps[a] <= k,
                        route_from(seps@, k, c as int) == route_from(seps@, k, 0),
                    decreases seps.len() - c,
                {
                    c = c + 1;
                }
                let r = children[c].search(k, Ghost(child_lo(seps@, lo, c as int)), Ghost(child_hi(seps@, hi, c as int)));
                proof {
                    match r {
                        Some(v) => {
                            lemma_flat_from_contains(*self, 0, (k, v));
                        },
                        None => {},
                    }
                    assert forall|v: u64| #[trigger] flat(*self).contains((k, v)) implies r == Some(v) by {
                        lemma_flat_from_contains(*self, 0, (k, v));
                        let j = choose|j: int| 0 <= j < nkids(*self) && flat(*children[j]).contains((k, v));
                        // WHY: for j == c the recursive call gives r == Some(v); only the other children need the bounds.
                        if j != c {
                            lemma_route_excludes(*self, lo, hi, c as int, j, k, v);
                        }
                    }
                }
                r
            },
        }
    }

}

// MILESTONE (optional: change or delete)
// The leaf scan: Some(v) only for a pair of the leaf, None only when no key is k.
fn search_leaf(keys: &Vec<u64>, vals: &Vec<u64>, k: u64) -> (r: Option<u64>)
    requires
        keys.len() == vals.len(),
    ensures
        r matches Some(v) ==> leaf_pairs(keys@, vals@).contains((k, v)),
        r is None ==> forall|v: u64| !leaf_pairs(keys@, vals@).contains((k, v)),
{
    for j in 0..keys.len()
        invariant
            keys.len() == vals.len(),
            forall|jj: int| 0 <= jj < j ==> keys[jj] != k,
    {
        if keys[j] == k {
            // WHY: contains is an exists over positions; this names position j as the witness.
            assert(leaf_pairs(keys@, vals@)[j as int] == (k, vals[j as int]));
            return Some(vals[j]);
        }
    }
    None
}

// MILESTONE (optional: change or delete)
// Concatenation membership: p is in flat_from(n, i) exactly when some child j >= i holds it.
proof fn lemma_flat_from_contains(n: Node, i: int, p: (u64, u64))
    requires
        n is Internal,
        0 <= i,
    ensures
        flat_from(n, i).contains(p) <==> exists|j: int| i <= j < nkids(n) && flat(*n->children[j]).contains(p),
    decreases nkids(n) - i,
{
    if i < nkids(n) {
        lemma_flat_from_contains(n, i + 1, p);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(flat(*n->children[i]), flat_from(n, i + 1), p);
    }
}

// MILESTONE (optional: change or delete)
// The bounds lemma: every key in a bounded node lies in its bounds.
proof fn lemma_keys_in_bounds(n: Node, lo: int, hi: int, p: (u64, u64))
    requires
        bounded(n, lo, hi),
        flat(n).contains(p),
    ensures
        lo <= p.0 < hi,
    decreases n,
{
    match n {
        Node::Leaf { .. } => {},
        Node::Internal { seps, children } => {
            lemma_flat_from_contains(n, 0, p);
            let j = choose|j: int| 0 <= j < children.len() && flat(*children[j]).contains(p);
            lemma_keys_in_bounds(*children[j], child_lo(seps@, lo, j), child_hi(seps@, hi, j), p);
        },
    }
}

// MILESTONE (optional: change or delete)
// The routing lemma: when c counts the separators at or below k, no other child holds key k.
proof fn lemma_route_excludes(n: Node, lo: int, hi: int, c: int, j: int, k: u64, v: u64)
    requires
        bounded(n, lo, hi),
        n is Internal,
        0 <= c <= n->seps.len(),
        forall|a: int| 0 <= a < c ==> n->seps[a] <= k,
        c == n->seps.len() || k < n->seps[c],
        0 <= j < nkids(n),
        j != c,
    ensures
        !flat(*n->children[j]).contains((k, v)),
{
    if flat(*n->children[j]).contains((k, v)) {
        lemma_keys_in_bounds(*n->children[j], child_lo(n->seps@, lo, j), child_hi(n->seps@, hi, j), (k, v));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Route as in M161, then recurse on that one child with its own bounds as the Ghost arguments
    (R7). The routing loop also keeps route_from in step (R8), which settles reached_leaf. The proof is about where pairs live: flat(self) is the children's pairs in order
    (lemma_flat_from_contains), and a child's keys stay inside its bounds (lemma_keys_in_bounds),
    so a key routed to child c cannot be in another child (lemma_route_excludes).
H2. lemma_flat_from_contains is an induction on i with decreases nkids(n) - i (R2) plus the
    vstd concat lemma (R3). lemma_keys_in_bounds is a structural induction with decreases n (R5):
    the concatenation milestone gives an existential child, choose it (R6) and recurse on it.
    search: decreases self; routing invariants c <= seps.len(), the separators passed are <= k,
    and route_from(seps@, k, c as int) == route_from(seps@, k, 0) (R8); Some arm: one
    lemma_flat_from_contains call (W1); then, for both arms, an assert forall over v (R4) that
    chooses the child holding (k, v): child c gives r == Some(v), any other is excluded.
H3. search's loop: while c < seps.len() && seps[c] <= k
        invariant c <= seps.len(), forall|a: int| 0 <= a < c ==> seps[a] <= k,
            route_from(seps@, k, c as int) == route_from(seps@, k, 0),
    lemma_flat_from_contains: if i < nkids(n) { lemma_flat_from_contains(n, i + 1, p);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(flat(*n->children[i]), flat_from(n, i + 1), p); }
    lemma_keys_in_bounds, Internal { seps, children }: lemma_flat_from_contains(n, 0, p);
        let j = choose|j: int| 0 <= j < children.len() && flat(*children[j]).contains(p);
        lemma_keys_in_bounds(*children[j], child_lo(seps@, lo, j), child_hi(seps@, hi, j), p);
    search, after the match on r:
        assert forall|v: u64| #[trigger] flat(*self).contains((k, v)) implies r == Some(v) by {
            lemma_flat_from_contains(*self, 0, (k, v));
            let j = choose|j: int| 0 <= j < nkids(*self) && flat(*children[j]).contains((k, v));
            if j != c { lemma_route_excludes(*self, lo, hi, c as int, j, k, v); } }
*/
