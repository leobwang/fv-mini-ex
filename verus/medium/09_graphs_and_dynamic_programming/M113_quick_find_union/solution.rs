// M113 | Quick-find union | 5-10 min | labels saved before an overwriting loop, two-variable forall postcondition, &mut Vec relabelling, union-find
// GOAL
//   Disjoint sets over the elements 0..n-1 (n = id.len()) are stored as labels, the quick-find
//   representation: x and y are in the same set exactly when id[x] == id[y], which is
//   same(id@, x, y). union(id, a, b) merges the set of a with the set of b and changes nothing
//   else: afterwards x and y are together iff they were together before, or one of them was with
//   a and the other with b. Only which elements share a label is specified, not the labels.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · union
  1. Before the loop, read both labels once: let ra = id[a]; let rb = id[b]; and let
     n = id.len(). The loop overwrites id[b], so it must not read it again.                    R4
  2. One loop: for i in 0..n. In the body, if id[i] == rb then id.set(i, ra).                 R1
  3. Invariants; both per-element invariants are stated against old(id) (id at the start of union):
       id.len() == n                                  the loop writes id                      R2
       the scanned part is relabelled:
         forall|k: int| 0 <= k < i ==> id[k] == …     (b's old label became ra, the rest kept) R3
       the rest is untouched:
         forall|k: int| i <= k < n ==> id[k] == old(id)[k]                                     R3
  4. After the loop: nothing more. The pair clause of the postcondition follows from the
     scanned-part invariant at k = x and at k = y.                                            W1
  Checkpoints. Without the id.len() invariant: "precondition not satisfied" at id[i] and at
  id.set(i, ra), and "postcondition not satisfied" on final(id).len() == old(id).len(). Without
  the scanned-part invariant: "postcondition not satisfied" on the pair clause. Without the
  untouched-part invariant: "invariant not satisfied at end of loop body" on the scanned-part
  invariant. Reading id[b] inside the loop instead of rb: two errors together, "invariant not
  satisfied at end of loop body" on the scanned-part invariant and "precondition not satisfied" at
  id[b] (loop isolation: b < id.len() is not known in the loop); with a < n and b < n restated as
  invariants, only the first one remains, because id[b] really changes when the loop passes b.
*/
// BEGIN SPEC
spec fn same(id: Seq<usize>, x: int, y: int) -> bool {
    id[x] == id[y]
}

fn union(id: &mut Vec<usize>, a: usize, b: usize)
    requires
        a < old(id).len(),
        b < old(id).len(),
    ensures
        final(id).len() == old(id).len(),
        forall|x: int, y: int| 0 <= x < old(id).len() && 0 <= y < old(id).len() ==>
            (#[trigger] same(final(id)@, x, y) <==> same(old(id)@, x, y)
                || (same(old(id)@, x, a as int) && same(old(id)@, y, b as int))
                || (same(old(id)@, x, b as int) && same(old(id)@, y, a as int))),
// END SPEC
{
    // WHY: read both labels before the loop; the loop overwrites id[b] (and any entry labelled rb).
    let ra = id[a];
    let rb = id[b];
    let n = id.len();
    for i in 0..n
        invariant
            id.len() == n,
            forall|k: int| 0 <= k < i ==> #[trigger] id[k] == if old(id)[k] == rb { ra } else { old(id)[k] },
            forall|k: int| i <= k < n ==> #[trigger] id[k] == old(id)[k],
    {
        if id[i] == rb {
            id.set(i, ra);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read a's and b's labels once, before the loop (R4): the loop overwrites id[b]. Then one pass
    over id relabels every member of b's set with a's label, using id.set (R1).
H2. Three invariants: the length (R2); the scanned part relabelled and the rest untouched, both
    against old(id) (R3). After the loop nothing more is needed: the pair clause follows from the
    per-entry facts at x and at y, in both directions of the <==>, as W1's pair clauses do.
H3. let ra = id[a]; let rb = id[b]; let n = id.len();
    for i in 0..n
        invariant
            id.len() == n,
            forall|k: int| 0 <= k < i ==> #[trigger] id[k] == if old(id)[k] == rb { ra } else { old(id)[k] },
            forall|k: int| i <= k < n ==> #[trigger] id[k] == old(id)[k],
    {
        if id[i] == rb {
            id.set(i, ra);
        }
    }
*/
