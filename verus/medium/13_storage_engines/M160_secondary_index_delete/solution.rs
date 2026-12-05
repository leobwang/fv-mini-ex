// M160 | Keep a secondary index consistent on delete | 15-20 min | heap file and secondary index, two &mut Vecs, contains trigger, search loop, Vec::remove, choose witness, assert forall over pairs
// GOAL
//   A heap file is heap: Vec<Option<(u64, u64)>>. A row's record id (rid) is its position, and
//   heap[rid] == Some((key, payload)) is a live row (None: no row there). A secondary index on key
//   is index: Vec<(u64, u32)> of (key, rid) pairs, strictly sorted in the lexicographic order
//   pair_lt (by key, then by rid), so keys may repeat but pairs may not. consistent(heap, idx):
//   for every pair (k, r), idx.contains((k, r)) (some position of idx holds it) exactly when row r
//   exists and is live with key k. For an Option o, `o is Some` says o is a Some(..), and `o->0`
//   is the value inside it (here the whole (key, payload) tuple, so (o->0).0 is the key). Delete
//   row rid: the heap entry becomes None, and the index stays strictly sorted and consistent.
//   old(x) and final(x) are a &mut parameter at entry and at return.
//
// GUIDE
//   Entries R1–R6 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn pair_lt(a: (u64, u32), b: (u64, u32)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

spec fn strictly_sorted(idx: Seq<(u64, u32)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < idx.len() ==> pair_lt(#[trigger] idx[a], #[trigger] idx[b])
}

spec fn consistent(heap: Seq<Option<(u64, u64)>>, idx: Seq<(u64, u32)>) -> bool {
    forall|k: u64, r: u32|
        #[trigger] idx.contains((k, r)) <==> (r < heap.len() && heap[r as int] is Some && (heap[r as int]->0).0 == k)
}
// END SPEC

/* SKELETON · delete
  1. Read the row's key: key = heap[rid as usize].unwrap().0 (the requires says it is live).
  2. Name the pair for the verifier: assert that the index contains (key, rid). That fires
     consistent's forall at (key, rid), so a position holding the pair is known.                  R1
  3. Find that position j with one loop, while j < index.len() && index[j] != (key, rid)
     (exec `!=` on a pair of integers compares both fields). Invariant:
       forall|t: int| 0 <= t < j ==> index@[t] != (key, rid)    the pair is not before j         R2
     After the loop, step 2's fact gives j < index.len(): nothing more to add.
  4. index.remove(j), then heap.set(rid as usize, None). The heap clause and strict sortedness
     of the new index now hold with no step.                                                    R3, R4
  5. Consistency: one assert forall over (k: u64, r: u32), `#[trigger] index@.contains((k, r))
     <==> …` with consistent's right side over the new heap@, and one `if` per direction:
       ==>  assert that the OLD index contains (k, r): that fires the old consistent at (k, r).   R6
            Strict order keeps (k, r) apart from the removed (key, rid).                        R4
       <==  the same assert, then choose the old position i of (k, r), and assert that the new
            index holds (k, r) at i (when i < j) or at i - 1 (otherwise).                       R5
     In the body, old(index)@ and old(heap)@ still name the values at entry.
  Checkpoints. Without the step 2 assert, or without the R2 invariant: "precondition not
  satisfied" at `index.remove(j);` (pointing into std_specs/vec.rs), with "postcondition not
  satisfied" on `strictly_sorted(final(index)@)` and a "note: recommendation not met" at the
  `index@[i]` of step 5. Without the ==> assert: "assertion failed" on the assert forall, its tree
  marking ✘ the three heap conjuncts under `index@.contains((k, r)) ==>`. Without the <== assert:
  "assertion failed" on the assert forall and on both shifted asserts, with "note: recommendation
  not met: cannot prove that there exists values that satisfy the condition of the choose
  expression" at the choose. Without either shifted assert of step 5: "assertion failed" on the
  assert forall, ✘ on `.contains((k, r))` and also on the three forward heap conjuncts (the
  forward `if` is fine: assert each direction's goal at the end of its `if` to see which is open).
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn delete(heap: &mut Vec<Option<(u64, u64)>>, index: &mut Vec<(u64, u32)>, rid: u32)
    requires
        strictly_sorted(old(index)@),
        consistent(old(heap)@, old(index)@),
        rid < old(heap).len(),
        old(heap)[rid as int] is Some,
    ensures
        final(heap)@ == old(heap)@.update(rid as int, None),
        strictly_sorted(final(index)@),
        consistent(final(heap)@, final(index)@),
// END SPEC
{
    let key = heap[rid as usize].unwrap().0;
    // WHY: names the pair, so consistent's forall gives a position holding it; the loop then ends
    // in bounds.
    assert(index@.contains((key, rid)));
    let mut j: usize = 0;
    while j < index.len() && index[j] != (key, rid)
        invariant
            forall|t: int| 0 <= t < j ==> index@[t] != (key, rid),
        decreases index.len() - j,
    {
        j = j + 1;
    }
    index.remove(j);
    heap.set(rid as usize, None);
    assert forall|k: u64, r: u32| #[trigger] index@.contains((k, r)) <==> (r < heap.len() && heap@[r as int] is Some && (heap@[r as int]->0).0 == k) by {
        if index@.contains((k, r)) {
            // WHY: the old consistent fires only on the term old(index)@.contains((k, r)).
            assert(old(index)@.contains((k, r)));
        }
        if r < heap.len() && heap@[r as int] is Some && (heap@[r as int]->0).0 == k {
            assert(old(index)@.contains((k, r)));
            let i = choose|i: int| 0 <= i < old(index)@.len() && old(index)@[i] == (k, r);
            if i < j {
                assert(index@[i] == (k, r));
            } else {
                assert(index@[i - 1] == (k, r));
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Find the position of (key, rid) in the index with a search loop (R2), remove it (R3), clear the
    heap slot, then prove consistent for the new pair of Vecs one direction at a time (W1).
H2. Before the loop, assert(index@.contains((key, rid))) so the loop's end is in bounds (R1). In
    the assert forall, both directions start by asserting old(index)@.contains((k, r)) (R6); the
    backward one then chooses its old position i and shifts it past j (R5).
H3. let key = heap[rid as usize].unwrap().0;  assert(index@.contains((key, rid)));
    while j < index.len() && index[j] != (key, rid)
        invariant forall|t: int| 0 <= t < j ==> index@[t] != (key, rid),  decreases index.len() - j,
    backward: let i = choose|i: int| 0 <= i < old(index)@.len() && old(index)@[i] == (k, r);
              if i < j { assert(index@[i] == (k, r)); } else { assert(index@[i - 1] == (k, r)); }
*/
