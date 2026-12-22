// M285 | Quorum intersection | 10-15 min | induction on a Set (choose, remove), =~= on sets, set cardinality, lemma_len_subset, witness of an exists [R42]
// GOAL
//   A cluster has n nodes with the ids 0 .. n - 1; nodes(n) is the set of these ids. A quorum is a
//   set of nodes whose agreement is enough to decide something. Prove that two quorums q1, q2
//   with q1.len() + q2.len() > n share a node (s.len() is the number of elements of the set s;
//   every vstd Set is finite). The shared node is what stops two quorums from deciding
//   differently. A majority is a quorum with more than n / 2 nodes, so any two majorities share a
//   node: that is the third lemma, and with n = 3 it is the fact a three-acceptor Paxos rests on.
//   The first lemma is the counting step: the sizes of the union a.union(b) (elements in a or b)
//   and the intersection a.intersect(b) (elements in both) add up to a.len() + b.len(). vstd has
//   this lemma; here you prove it by induction, so BANNED lists it and the other vstd lemmas (on
//   sets, maps and sequences) that would replace the induction.
// BANNED: rlimit, lemma_set_intersect_union_lens, lemma_set_difference_len, lemma_set_disjoint_lens, group_set_properties, lemma_iset_intersect_union_lens, lemma_iset_difference_len, lemma_iset_disjoint_lens, group_iset_properties, lemma_disjoint_union_size, lemma_remove_keys_len, group_map_union, group_imap_union, lemma_to_seq_to_set_id
//
// GUIDE
//   Entries R1–R5 (one per construct) and worked combinations W1–W2, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three lemmas below have SKELETONs: the order in which those entries are used. To try a
//   checkpoint, delete the step in a copy and run `tools/check-file <copy>`.

use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

// BEGIN SPEC
spec fn nodes(n: nat) -> Set<nat> {
    Set::range(0, n)
}

spec fn is_majority(n: nat, q: Set<nat>) -> bool {
    q.subset_of(nodes(n)) && 2 * q.len() > n
}
// END SPEC

/* SKELETON · lemma_len_union_intersect
  An induction on the set b: take one element out of b, and put it back.
  1. After END SPEC, before `{`: the termination measure, `decreases` on the size of b.        R1
  2. Base case, b.len() == 0: say which set a.union(b) is and which set a.intersect(b) is,
     one =~= assert each.                                                                      R2
  3. Step case: let x be some element of b and c be b without x. The lemma's own call on (a, c)
     is the induction hypothesis.                                                              R1
  4. Rebuild the union for b from the union for c: one =~= assert. x goes back in; if x is
     in a, it was there already, and the hypothesis still counts correctly.                    R2
  5. Rebuild the intersection for b from the one for c. Whether x goes back in depends on
     whether a contains x: split on it, one =~= assert per branch.                             R3
  Checkpoints. Without step 1: "recursive function must have a decreases clause" (nothing is
  verified). Without the call in step 3, or without any one assert of steps 2, 4, 5:
  "postcondition not satisfied" on the ensures. Calling the lemma on (a, b) in step 3:
  "could not prove termination" on the call.
*/
// BEGIN SPEC
proof fn lemma_len_union_intersect(a: Set<nat>, b: Set<nat>)
    ensures
        a.union(b).len() + a.intersect(b).len() == a.len() + b.len(),
// END SPEC
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a.union(b) =~= a);
        assert(a.intersect(b) =~= Set::empty());
    } else {
        let x = b.choose();
        let c = b.remove(x);
        lemma_len_union_intersect(a, c);
        // WHY: one equation covers both cases, since inserting an x that is already there changes
        // nothing. For the intersection neither equation below holds in both cases, hence the split.
        assert(a.union(b) =~= a.union(c).insert(x));
        if a.contains(x) {
            assert(a.intersect(b) =~= a.intersect(c).insert(x));
        } else {
            assert(a.intersect(b) =~= a.intersect(c));
        }
    }
}

/* SKELETON · quorums_intersect
  Pigeonhole: the two quorums together have more than n elements, but their union has at most n.
  1. The first lemma on q1 and q2 relates the four sizes.                                      W2
  2. The union is a subset of nodes(n), so it has at most n elements: one library call. Its
     size n is known without a step.                                                           R4
  3. Now the intersection has a positive size (nothing to write). Turn that into a node: assert
     that the intersection contains its own choose().                                          R5
  Checkpoints. Without step 1 or without step 2: "assertion failed" on the assert of step 3.
  Without step 3: "postcondition not satisfied" on the exists. With the arguments of step 2
  swapped: "precondition not satisfied" on the call, and step 3's assert fails too.
*/
// BEGIN SPEC
proof fn quorums_intersect(n: nat, q1: Set<nat>, q2: Set<nat>)
    requires
        q1.subset_of(nodes(n)),
        q2.subset_of(nodes(n)),
        q1.len() + q2.len() > n,
    ensures
        exists|x: nat| q1.contains(x) && q2.contains(x),
// END SPEC
{
    lemma_len_union_intersect(q1, q2);
    lemma_len_subset(q1.union(q2), nodes(n));
    let i = q1.intersect(q2);
    // WHY: i.len() > 0 is known here, but no element is until i.contains(..) is written down.
    assert(i.contains(i.choose()));
}

/* SKELETON · majorities_intersect
  1. is_majority unfolds by itself, and two sizes with 2 * size > n add up to more than n. So the
     lemma above applies: call it.                                                             W2
  Checkpoint. Without the call: "postcondition not satisfied" on the exists.
*/
// BEGIN SPEC
proof fn majorities_intersect(n: nat, q1: Set<nat>, q2: Set<nat>)
    requires
        is_majority(n, q1),
        is_majority(n, q2),
    ensures
        exists|x: nat| q1.contains(x) && q2.contains(x),
// END SPEC
{
    quorums_intersect(n, q1, q2);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Counting lemma: how do the four sizes change when one element x leaves b? That is an induction
    on b (R1). Quorums: if the union has at most n elements and the sizes add up to more than n,
    what is left for the intersection?
H2. Counting lemma: x = b.choose(), recurse on b.remove(x) (R1), then describe the union and the
    intersection for b as the ones for b.remove(x) with x inserted or unchanged (R2), with a
    case split on a.contains(x) for the intersection (R3); W1 has the same shape. Quorums: the
    counting lemma, then lemma_len_subset with the smaller set first (R4), then a witness (R5), in
    the order of W2.
H3. decreases b.len(),
    base: a.union(b) =~= a and a.intersect(b) =~= Set::empty();
    step, with c = b.remove(x): a.union(b) =~= a.union(c).insert(x), and a.intersect(b) is
        a.intersect(c).insert(x) if a.contains(x), else a.intersect(c);
    quorums: lemma_len_subset(q1.union(q2), nodes(n)); then, with i = q1.intersect(q2),
        assert(i.contains(i.choose()));
*/
