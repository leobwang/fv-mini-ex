// M192 | KV block pool | 15-20 min | Ghost<Set<nat>> field, explicit well_formed with &mut self, Seq::contains witnesses, choose, assert forall
// GOAL
//   vLLM's paged KV cache (the attention keys and values of every running sequence) is cut into
//   n physical blocks with ids 0 .. n - 1. Its BlockPool hands blocks out to sequences and takes
//   them back: get_new_blocks takes ids off the free block queue, free_blocks puts them back.
//   Here the free list `free` is a Vec<u32> used as a stack, and the ghost set `used` holds the
//   ids handed out. The frozen well_formed has five conjuncts, named as the text below uses them:
//     (1) no duplicates   free has no repeated id;
//     (2) free ids        every free id is < n and not in used;
//     (3) used range      every used id is < n;
//     (4) cover           every id b < n is in used or listed in free (`free@.contains(b)`);
//     (5) count           free.len() + used.len() == n, so no block is ever lost.
//   1. new(n): a pool with every block free and used empty.
//   2. alloc: Some(b) hands out a block that was free (b < n, b not in used) and adds b to used.
//      None is allowed only when every block is already in use (no leak can hide behind None).
//   3. release(b): b must be in use (so a double free cannot even be written); b leaves used.
//   Model: one pool of n blocks (vLLM's BlockPool without prefix caching), one thread, one block
//   per call. No reference counts (a block has at most one holder) and no eviction order: the
//   free list is a stack, not vLLM's LRU queue.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct BlockPool {
    free: Vec<u32>,
    n: u32,
    used: Ghost<Set<nat>>,
}

impl BlockPool {
    spec fn well_formed(&self) -> bool {
        &&& self.free@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.free.len() ==> self.free[i] < self.n && !self.used@.contains(self.free[i] as nat)
        &&& forall|b: nat| self.used@.contains(b) ==> b < self.n
        &&& forall|b: u32| b < self.n ==> self.used@.contains(b as nat) || self.free@.contains(b)
        &&& self.free.len() + self.used@.len() == self.n
    }
// END SPEC

    /* SKELETON · new
      1. Build the free list of all n ids with one loop, for i in 0..n, pushing i. Its invariant
         is M037's "every entry pushed so far is right": free has i entries, and entry k is k.
      2. After the loop, the cover conjunct (4): every id b < n is listed in free (used is empty).
         Each `free@.contains(b)` is an exists, so prove all of them with one assert forall
         whose block names the entry where b sits (W1: there the entries run downwards, here
         they run upwards: work out the index).                                         R1, R3, W1
      3. Return BlockPool { free, n, used: Ghost(Set::empty()) }. Conjuncts (1), (2), (3) and
         (5) follow from the loop's invariant with no step.
      Checkpoints. Without step 2: "postcondition not satisfied" on `p.well_formed()`, with
      ✘ p.free.view().contains(b) in the tree. With step 2's block empty (`by { }`): "assertion
      failed" on the assert forall. Without the invariant "entry k is k": "assertion failed" on
      the witness assert inside step 2's block, and "postcondition not satisfied" on
      `p.well_formed()` with no ✔/✘ tree under it.
    */
    // BEGIN SPEC
    fn new(n: u32) -> (p: BlockPool)
        ensures
            p.well_formed(),
            p.n == n,
            p.used@ == Set::<nat>::empty(),
    // END SPEC
    {
        let mut free: Vec<u32> = Vec::new();
        for i in 0..n
            invariant
                free.len() == i,
                forall|k: int| 0 <= k < i ==> free[k] == k,
        {
            free.push(i);
        }
        // WHY: `free@.contains(b)` is an exists; the verifier needs the entry named for each b.
        assert forall|b: u32| b < n implies free@.contains(b) by {
            assert(free[b as int] == b);
        }
        BlockPool { free, n, used: Ghost(Set::empty()) }
    }

    /* SKELETON · alloc
      1. If free is empty, return None. The None ensures (every id < n is in used) follows from
         the cover conjunct (4) with no step: an empty Seq contains nothing.
      2. Name the old list, `let ghost before = self.free@;`, then pop the last free id b
         (`self.free.pop().unwrap()`) and add b to the ghost set in a proof block.           R4
      3. Give well_formed back (R5). Only the cover conjunct needs work: for each id x < n that
         is not in used now, x was not in the old used either, so the old cover conjunct listed
         it in `before` at some index j (choose j, R2); j is not the popped position (that id is
         in used now), so the same entry still lists x. One assert forall over x (R3), with the
         choose and one witness assert in its block.                                 R2, R3, W2
      Checkpoints. Without the witness assert: "assertion failed" on the assert forall.
      Without the whole assert forall: "postcondition not satisfied" on
      `final(self).well_formed()`, ✘ on `.free.view().contains(b)`. Without the proof block of
      step 2: "assertion failed" on the assert forall and on the witness assert, and nothing
      else. b, still outside used, is not listed any more ((1): the popped entry was its only
      one), and a failed assert is assumed afterwards: that assumption is a contradiction
      that hides the other errors.
    */
    // BEGIN SPEC
    fn alloc(&mut self) -> (r: Option<u32>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).n == old(self).n,
            r matches Some(b) ==> b < old(self).n && !old(self).used@.contains(b as nat)
                && final(self).used@ == old(self).used@.insert(b as nat),
            r is None ==> final(self).used@ == old(self).used@
                && forall|b: nat| b < old(self).n ==> old(self).used@.contains(b),
    // END SPEC
    {
        if self.free.len() == 0 {
            return None;
        }
        let ghost before = self.free@;
        let b = self.free.pop().unwrap();
        proof { self.used@ = self.used@.insert(b as nat); }
        assert forall|x: u32| x < self.n && !self.used@.contains(x as nat) implies self.free@.contains(x) by {
            // WHY: the old cover conjunct only says before.contains(x); choose opens that exists.
            let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
            assert(self.free@[j] == x);
        }
        Some(b)
    }

    /* SKELETON · release
      1. Name the old list, push b back on free, and remove b from the ghost set in a proof
         block. (1) still holds with no step: b is in used, and by (2) no free id is.        R4
      2. Give well_formed back with one assert forall over the ids x < n not in used now (R3).
         Split on x == b in its block:
           x == b    b is listed at the position the push just filled: name that entry (R1).
           x != b    x was not in the old used, so `before` listed it: choose its index and
                     name the same entry in the new list (R2).                           R1, R2, R3
      Checkpoints. Without the proof block of step 1: "postcondition not satisfied" on
      `final(self).well_formed()` (✘ on `!(….used.to_iset().contains(….free.view().index(i)))`
      and on the count) and on `final(self).used@ == old(self).used@.remove(b as nat)`. Without
      the x == b witness, or without the x != b witness: "assertion failed" on the assert
      forall. Without the whole assert forall: "postcondition not satisfied" on
      `final(self).well_formed()`, ✘ on `.free.view().contains(b)`.
    */
    // BEGIN SPEC
    fn release(&mut self, b: u32)
        requires
            old(self).well_formed(),
            old(self).used@.contains(b as nat),
        ensures
            final(self).well_formed(),
            final(self).n == old(self).n,
            final(self).used@ == old(self).used@.remove(b as nat),
    // END SPEC
    {
        let ghost before = self.free@;
        self.free.push(b);
        proof { self.used@ = self.used@.remove(b as nat); }
        assert forall|x: u32| x < self.n && !self.used@.contains(x as nat) implies self.free@.contains(x) by {
            if x == b {
                // WHY: b sits at the position the push filled, index before.len().
                assert(self.free@[before.len() as int] == x);
            } else {
                let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                assert(self.free@[j] == x);
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything in well_formed except the cover conjunct (every id < n is in used or in free)
    holds with no proof text. That conjunct is a forall of `contains`, and `contains` is an
    exists: each instance needs a named entry (R1), and a known `contains` is opened with
    choose (R2). new is W1, alloc is W2, release is W2 with a case split.
H2. new: loop with invariant free.len() == i and entry k == k, then an assert forall naming
    free[b]. alloc: pop, insert into used (R4), then an assert forall whose block chooses x's
    old index and names it in the new list. release: push, remove from used, then an assert
    forall split on x == b: the new last entry for b, the chosen old index otherwise.
H3. new:     invariant free.len() == i, forall|k: int| 0 <= k < i ==> free[k] == k,
             assert forall|b: u32| b < n implies free@.contains(b) by { assert(free[b as int] == b); }
    alloc:   let ghost before = self.free@; let b = self.free.pop().unwrap();
             proof { self.used@ = self.used@.insert(b as nat); }
             assert forall|x: u32| x < self.n && !self.used@.contains(x as nat) implies self.free@.contains(x) by {
                 let j = choose|j: int| 0 <= j < before.len() && before[j] == x;
                 assert(self.free@[j] == x);
             }
    release: the same assert forall, after the push and `self.used@.remove(b as nat)`, with
             `if x == b { assert(self.free@[before.len() as int] == x); } else { …choose as in alloc… }`
*/
