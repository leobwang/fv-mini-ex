// H107 | Paged KV-cache block manager | 1-2 h | learner-written struct invariant, Ghost<Map<nat, (nat, nat)>> owner map, two-way agreement with a ghost inverse map, two-state lemmas with let ghost pre = *self, bridging assert forall between two states, flat 2-D table with literal stride, Vec pop/push/set, loop whose invariant is the struct invariant, frame clauses, milestones
// GOAL
//   vLLM's block manager gives each running sequence the KV-cache blocks it needs. (The KV cache
//   holds the attention keys and values of every token a sequence has seen; a block holds those of
//   B = 16 consecutive tokens.) Here S = 4 sequences s = 0 .. 3 share N = 16 physical blocks with
//   ids 0 .. 15. lens[s] is the length of sequence s in tokens, so it needs
//   blocks(lens[s]) = ceil(lens[s] / 16) blocks. The block tables of all four sequences are one
//   flat Vec `table` of 16 entries in row-major order: blk(s, i) = table[s * 4 + i] is the
//   physical block of logical block i of sequence s (the layout of vLLM's block_tables tensor).
//   Only live entries mean anything: live(s, i) says s < 4 and i < blocks(lens[s]). `free` lists
//   the free blocks. used(lens) is blocks(lens[0]) + ... + blocks(lens[3]).
//   safe() is what the attention kernels rely on: table and lens have 16 and 4 entries; every
//   lens[s] <= 64 (at most 4 blocks); every live entry is a block id < 16; no block serves two
//   live entries (two sequences would overwrite each other's keys and values); the free list has
//   no repeated id, holds ids < 16, and no live entry uses a free block; every id < 16 is free or
//   live (no leak); and free.len() + used(lens) == 16.
//   1. well_formed is yours to write: an invariant that new establishes, append_token and
//      free_seq keep, and that implies safe(). The ghost map `owner` (block id -> (sequence,
//      logical index)) is there for it to use.
//   2. new: every sequence empty, every block free.
//   3. append_token(s): one more token for sequence s (lens[s] < 64). A new block is needed only
//      when lens[s] % 16 == 0; it comes off the free list. With none free, return false and change
//      nothing (vLLM would preempt). Other lengths and every live entry stay as they were.
//   4. free_seq(s): sequence s finishes. lens[s] becomes 0, its blocks go back to free, and the
//      other sequences keep their lengths and their live entries.
//   The four MILESTONE helpers are optional: two-state lemmas for the two cases of append_token
//   and for freeing one block, and the exec step that frees one block. While well_formed is still
//   `true // TODO`, the three milestone lemmas verify with empty bodies: their goal is
//   post.well_formed(), which is then `true`. They are not done until well_formed is written.
//   Model: vLLM's block manager (allocate, append slot, free; no sharing, no prefix caching, no
//   swapping), 4 sequences, 16 blocks of 16 tokens, one thread. Every theorem is a safety
//   property or a functional postcondition.
//
// GUIDE
//   Entries R2–R6 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the functions below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn blocks(len: int) -> int { (len + 15) / 16 }

spec fn used(lens: Seq<u32>) -> int {
    blocks(lens[0] as int) + blocks(lens[1] as int) + blocks(lens[2] as int) + blocks(lens[3] as int)
}

struct KvManager {
    table: Vec<u32>,
    lens: Vec<u32>,
    free: Vec<u32>,
    owner: Ghost<Map<nat, (nat, nat)>>,
}

impl KvManager {
    spec fn live(&self, s: int, i: int) -> bool {
        0 <= s < 4 && 0 <= i < blocks(self.lens[s] as int)
    }

    spec fn blk(&self, s: int, i: int) -> u32 {
        self.table[s * 4 + i]
    }

    spec fn safe(&self) -> bool {
        &&& self.table.len() == 16
        &&& self.lens.len() == 4
        &&& forall|s: int| 0 <= s < 4 ==> self.lens[s] <= 64
        &&& forall|s: int, i: int| self.live(s, i) ==> self.blk(s, i) < 16
        &&& forall|s1: int, i1: int, s2: int, i2: int|
            self.live(s1, i1) && self.live(s2, i2) && self.blk(s1, i1) == self.blk(s2, i2) ==> s1 == s2 && i1 == i2
        &&& self.free@.no_duplicates()
        &&& forall|j: int| 0 <= j < self.free.len() ==> self.free[j] < 16
        &&& forall|j: int, s: int, i: int| 0 <= j < self.free.len() && self.live(s, i) ==> self.free[j] != self.blk(s, i)
        &&& forall|b: u32| b < 16 ==> self.free@.contains(b) || exists|s: int, i: int| self.live(s, i) && self.blk(s, i) == b
        &&& self.free.len() + used(self.lens@) == 16
    }
// END SPEC

    /* SKELETON · well_formed
      Your invariant: every method `requires` it and must give it back, so it has to say what
      each proof needs, and safe() must follow from it at every return. The roles of its
      conjuncts (the formulas are yours):
        a. the sizes of table and lens, and the length bound, as in safe().
        b. the free list: no repeated id, every id < 16, and no free id is owned (in owner's
           domain).
        c. every owned id is < 16, and every id < 16 is free or owned.
        d. forward agreement: every live entry's block is owned, and its owner is exactly that
           entry's (sequence, logical index).                                                  R1
        e. backward agreement: every owned block's owner names a live entry, and that entry
           holds the block. With d, owner is the inverse of the live part of the table.        R1
        f. the count, as in safe().
      With d, two live entries never share a block (the block has one owner); with e, an owned
      block is live (the witness for safe()'s exists). Once d and e are there, safe() needs no
      proof text at any return.                                                                R1
      Checkpoints, each a conjunct deleted from the solution's well_formed. Without e:
      "postcondition not satisfied" on `final(self).safe()` in append_token and in free_seq,
      ✘ on safe()'s `exists |s, i| ….live(s, i) && ….blk(s, i) == b`. Without "every owned id
      is < 16": "postcondition not satisfied" on `post.well_formed()` in lemma_release (✘ on a
      free id being < 16: the freed block is pushed onto free) and on `final(self).safe()` in
      append_token and in free_seq (✘ `….blk(s, i) < 16`).
    */
    spec fn well_formed(&self) -> bool {
        &&& self.table.len() == 16
        &&& self.lens.len() == 4
        &&& forall|s: int| 0 <= s < 4 ==> self.lens[s] <= 64
        &&& self.free@.no_duplicates()
        &&& forall|j: int| 0 <= j < self.free.len() ==> self.free[j] < 16 && !self.owner@.contains_key(self.free[j] as nat)
        &&& forall|b: nat| self.owner@.contains_key(b) ==> b < 16
        &&& forall|b: u32| b < 16 ==> self.free@.contains(b) || self.owner@.contains_key(b as nat)
        // WHY: forward agreement; a block has one owner, so two live entries never share it.
        &&& forall|s: int, i: int| self.live(s, i) ==> self.owner@.contains_key(self.blk(s, i) as nat)
            && self.owner@[self.blk(s, i) as nat] == (s as nat, i as nat)
        // WHY: backward agreement; its terms are the witness for safe()'s "free or live".
        &&& forall|b: nat| self.owner@.contains_key(b) ==> self.live(self.owner@[b].0 as int, self.owner@[b].1 as int)
            && self.blk(self.owner@[b].0 as int, self.owner@[b].1 as int) == b
        &&& self.free.len() + used(self.lens@) == 16
    }

    // MILESTONE (optional: change or delete)
    // append_token inside the last block: only lens[s] grows, and blocks(lens[s]) stays the same.
    proof fn lemma_grow(pre: KvManager, post: KvManager, s: int)
        requires
            pre.well_formed(),
            0 <= s < 4,
            pre.lens[s] < 64,
            pre.lens[s] % 16 != 0,
            post.lens@ == pre.lens@.update(s, (pre.lens[s] + 1) as u32),
            post.table == pre.table,
            post.free == pre.free,
            post.owner == pre.owner,
        ensures
            post.well_formed(),
    {
        // WHY: well_formed(post) quantifies over post.live; pre's facts fire only on pre.live.
        assert forall|q: int, i: int| post.live(q, i) == pre.live(q, i) by {
        }
    }

    // MILESTONE (optional: change or delete)
    // append_token at a block boundary: the last free block b becomes logical block
    // lens[s] / 16 of sequence s.
    proof fn lemma_grow_block(pre: KvManager, post: KvManager, s: int, b: u32)
        requires
            pre.well_formed(),
            0 <= s < 4,
            pre.lens[s] < 64,
            pre.lens[s] % 16 == 0,
            pre.free.len() > 0,
            b == pre.free@.last(),
            post.free@ == pre.free@.drop_last(),
            post.table@ == pre.table@.update(s * 4 + pre.lens[s] / 16, b),
            post.lens@ == pre.lens@.update(s, (pre.lens[s] + 1) as u32),
            post.owner@ == pre.owner@.insert(b as nat, (s as nat, (pre.lens[s] / 16) as nat)),
        ensures
            post.well_formed(),
    {
        let k = pre.lens[s] / 16;
        // WHY: these two facts are not needed, but stated up front they cut the cost of the
        // final well_formed by 4x: b was free, so unowned; (s, k) is the new last live entry.
        assert(!pre.owner@.contains_key(b as nat));
        assert(blocks(post.lens[s] as int) == k + 1);
        assert forall|x: u32| x < 16 && !post.owner@.contains_key(x as nat) implies post.free@.contains(x) by {
            // WHY: x is not b (b is owned now), so x was free before, at an index below the popped one.
            assert(pre.free@.contains(x));
            let j = choose|j: int| 0 <= j < pre.free.len() && pre.free[j] == x;
            assert(post.free@[j] == x);
        }
        // WHY: every live entry of post other than the new one (s, k) was live in pre, with the same block.
        assert forall|q: int, i: int| post.live(q, i) && (q != s || i != k) implies pre.live(q, i) && post.blk(q, i) == pre.blk(q, i) by {
        }
    }

    // MILESTONE (optional: change or delete)
    // Freeing the last block t of sequence s: t goes back on the free list and lens[s] drops to
    // the end of the block before it.
    proof fn lemma_release(pre: KvManager, post: KvManager, s: int, t: u32)
        requires
            pre.well_formed(),
            0 <= s < 4,
            pre.lens[s] > 0,
            t == pre.blk(s, blocks(pre.lens[s] as int) - 1),
            post.free@ == pre.free@.push(t),
            post.table == pre.table,
            post.lens@ == pre.lens@.update(s, (16 * (blocks(pre.lens[s] as int) - 1)) as u32),
            post.owner@ == pre.owner@.remove(t as nat),
        ensures
            post.well_formed(),
    {
        let k = blocks(pre.lens[s] as int);
        // WHY: names the live entry (s, k - 1), so forward agreement says owner[t] == (s, k - 1).
        assert(pre.live(s, k - 1));
        assert forall|x: u32| x < 16 && !post.owner@.contains_key(x as nat) implies post.free@.contains(x) by {
            if x == t {
                assert(post.free@[pre.free.len() as int] == x);
            } else {
                assert(pre.free@.contains(x));
                let j = choose|j: int| 0 <= j < pre.free.len() && pre.free[j] == x;
                assert(post.free@[j] == x);
            }
        }
        assert forall|q: int, i: int| post.live(q, i) implies pre.live(q, i) && post.blk(q, i) == pre.blk(q, i) && (q != s || i != k - 1) by {
        }
    }

    // MILESTONE (optional: change or delete)
    // One pass of free_seq: free the last block of sequence s.
    fn release_last(&mut self, s: usize)
        requires
            old(self).well_formed(),
            s < 4,
            old(self).lens[s as int] > 0,
        ensures
            final(self).well_formed(),
            final(self).lens[s as int] == 16 * (blocks(old(self).lens[s as int] as int) - 1),
            forall|q: int| 0 <= q < 4 && q != s ==> final(self).lens[q] == old(self).lens[q],
            forall|q: int, i: int| final(self).live(q, i) ==> final(self).blk(q, i) == old(self).blk(q, i),
    {
        let ghost pre = *self;
        let k = (self.lens[s] + 15) / 16;
        let t = self.table[s * 4 + (k - 1) as usize];
        self.free.push(t);
        proof { self.owner@ = self.owner@.remove(t as nat); }
        self.lens.set(s, (k - 1) * 16);
        proof { Self::lemma_release(pre, *self, s as int, t); }
    }

    /* SKELETON · new
      1. Build the free list 0 .. 15 with one loop, as M192's new does, then prove that every id
         < 16 is listed with one assert forall that names its entry (M192 R1, R3).
      2. Return the manager with table = vec![0u32; 16], lens = vec![0u32; 4], that free list,
         and an empty ghost map. Every lens[s] is 0, so nothing is live: forward and backward
         agreement hold with nothing to prove, and blocks(0) == 0 (R3) gives the count.
      Checkpoints. Without step 1's assert forall: "postcondition not satisfied" on
      `m.well_formed()` and on `m.safe()`.
    */
    // BEGIN SPEC
    fn new() -> (m: KvManager)
        ensures
            m.well_formed(),
            m.safe(),
            forall|s: int| 0 <= s < 4 ==> m.lens[s] == 0,
    // END SPEC
    {
        let mut free: Vec<u32> = Vec::new();
        for b in 0..16u32
            invariant
                free.len() == b,
                forall|k: int| 0 <= k < b ==> free[k] == k,
        {
            free.push(b);
        }
        assert forall|b: u32| b < 16 implies free@.contains(b) by {
            assert(free[b as int] == b);
        }
        KvManager { table: vec![0u32; 16], lens: vec![0u32; 4], free, owner: Ghost(Map::empty()) }
    }

    /* SKELETON · append_token
      1. Read len = lens[s]. If len % 16 != 0 the token fits in the last block: name the state
         (`let ghost pre = *self;`), set lens[s] to len + 1, call the milestone lemma_grow, and
         return true. Its proof is one bridging assert forall: post.live(q, i) is pre.live(q, i)
         for every (q, i), since blocks(len + 1) == blocks(len) here.                  R3, R4, R5
      2. Otherwise (len % 16 == 0) a new block is needed. With free empty, return false before
         changing anything: the frozen clause `*final(self) == *old(self)` then holds by itself.
      3. Else name the state, pop b off free, write it at logical index k = len / 16 of row s
         (table.set(s * 4 + k, b)), record owner[b] = (s, k) in a proof block, set lens[s] to
         len + 1, and call the milestone lemma_grow_block. Its proof: first assert that b had no
         owner in pre and that blocks(post.lens[s]) == k + 1 (not needed, but without them the
         lemma costs 4x as much and can hit the rlimit; see Traps); the cover conjunct with
         M192's choose (an id not owned now is not b, so it was free before: assert that first,
         so the choose has its witness), and one bridging assert forall saying that every live
         entry of post other than (s, k) was live in pre with the same block (work out its
         exact form). The other conjuncts then follow by R2: b was free, so not owned, so no
         older owner entry changes.                                              R2, R4, R5, W1
      4. safe() and the frame clauses then need no step.
      Checkpoints, each a step deleted from the solution. Without the lemma_grow call:
      "postcondition not satisfied" on `final(self).well_formed()` and on `final(self).safe()`.
      Without lemma_grow's assert forall: "postcondition not satisfied" on `post.well_formed()`
      in lemma_grow, ✘ on forward agreement (`….owner.index(….blk(s, i)) == (clip(nat, s),
      clip(nat, i))`). Without lemma_grow_block's bridging assert forall: the same error in
      lemma_grow_block. Without the `assert(pre.free@.contains(x));` in its cover block:
      "assertion failed" on the assert forall and on `assert(post.free@[j] == x);`. Without the
      owner update: "precondition not satisfied" at the call of lemma_grow_block, ✘ on its
      `post.owner@ == …` clause.
    */
    // BEGIN SPEC
    fn append_token(&mut self, s: usize) -> (ok: bool)
        requires
            old(self).well_formed(),
            s < 4,
            old(self).lens[s as int] < 64,
        ensures
            final(self).well_formed(),
            final(self).safe(),
            ok ==> final(self).lens[s as int] == old(self).lens[s as int] + 1,
            ok ==> forall|q: int| 0 <= q < 4 && q != s ==> final(self).lens[q] == old(self).lens[q],
            ok ==> forall|q: int, i: int| old(self).live(q, i) ==> final(self).blk(q, i) == old(self).blk(q, i),
            !ok ==> old(self).free.len() == 0 && old(self).lens[s as int] % 16 == 0 && *final(self) == *old(self),
    // END SPEC
    {
        let len = self.lens[s];
        if len % 16 != 0 {
            let ghost pre = *self;
            self.lens.set(s, len + 1);
            proof { Self::lemma_grow(pre, *self, s as int); }
            return true;
        }
        if self.free.len() == 0 {
            return false;
        }
        let ghost pre = *self;
        let k = (len / 16) as usize;
        let b = self.free.pop().unwrap();
        self.table.set(s * 4 + k, b);
        proof { self.owner@ = self.owner@.insert(b as nat, (s as nat, k as nat)); }
        self.lens.set(s, len + 1);
        proof { Self::lemma_grow_block(pre, *self, s as int, b); }
        true
    }

    /* SKELETON · free_seq
      1. The milestone release_last frees the LAST block of s: t = blk(s, blocks(lens[s]) - 1)
         goes back on free, owner forgets t (R2), and lens[s] drops to 16 * (blocks(lens[s]) - 1),
         the end of the block before (R3). Each call keeps well_formed, which is why the loop
         below needs no special invariant. Its proof is the milestone lemma_release: assert
         that (s, k - 1) is live, so that forward agreement gives owner[t]; the cover conjunct
         split on x == t (M192's release); one bridging assert forall from post's live entries
         to pre's (R4). The exec arithmetic in release_last cannot overflow: well_formed bounds
         lens[s].                                                                   R2, R3, R4, R5
      2. free_seq: while lens[s] > 0, call release_last(s). Invariants: well_formed (the call's
         `requires`), s < 4 restated, and the frame: the other sequences' lengths, and their
         live entries, are those of old(self). decreases: lens[s].                         R6, W2
      Checkpoints, each a step deleted from the solution. Without the invariant well_formed:
      "precondition not satisfied" at `self.lens[s]` in the loop condition and at the call of
      release_last, and "postcondition not satisfied" on `final(self).well_formed()` and
      `final(self).safe()`. Without the frame invariant on live entries: "postcondition not
      satisfied" on the frozen clause `forall|q: int, i: int| old(self).live(q, i) && q != s
      ==> …`. Without the one on lengths: the same on the lengths clause, and "invariant not
      satisfied at end of loop body" on the live-entries invariant. In lemma_release, without
      the assert that (s, k - 1) is live: "postcondition not satisfied" on `post.well_formed()`;
      without the witness `assert(post.free@[pre.free.len() as int] == x);` for x == t:
      "assertion failed" on the assert forall.
    */
    // BEGIN SPEC
    fn free_seq(&mut self, s: usize)
        requires
            old(self).well_formed(),
            s < 4,
        ensures
            final(self).well_formed(),
            final(self).safe(),
            final(self).lens[s as int] == 0,
            forall|q: int| 0 <= q < 4 && q != s ==> final(self).lens[q] == old(self).lens[q],
            forall|q: int, i: int| old(self).live(q, i) && q != s ==> final(self).blk(q, i) == old(self).blk(q, i),
    // END SPEC
    {
        while self.lens[s] > 0
            invariant
                self.well_formed(),
                s < 4,
                forall|q: int| 0 <= q < 4 && q != s ==> self.lens[q] == old(self).lens[q],
                forall|q: int, i: int| old(self).live(q, i) && q != s ==> self.blk(q, i) == old(self).blk(q, i),
            decreases self.lens[s as int],
        {
            self.release_last(s);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Make owner the inverse of the live part of the table (R1): forward agreement (every live
    entry's block is owned by that entry) gives "no block serves two entries", and backward
    agreement (every owned block sits at the entry its owner names) gives "every block is free
    or live". Then every change is a two-state lemma (R4) whose real work is one bridging
    assert forall from post's live entries to pre's (R5), plus M192's choose for the cover.
H2. well_formed: the sizes and the bound; free has no repeats, ids < 16, none owned; owned ids
    < 16; every id < 16 free or owned; forward; backward; the count. append_token: if
    len % 16 != 0 just set lens (lemma_grow); else return false on an empty free list, or pop b,
    table.set(s * 4 + len / 16, b), owner.insert(b, (s, len / 16)), set lens (lemma_grow_block).
    free_seq: loop release_last while lens[s] > 0, with well_formed and the frame as invariants.
H3. forward:  forall|s: int, i: int| self.live(s, i) ==> self.owner@.contains_key(self.blk(s, i) as nat)
                  && self.owner@[self.blk(s, i) as nat] == (s as nat, i as nat)
    backward: forall|b: nat| self.owner@.contains_key(b) ==> self.live(self.owner@[b].0 as int, self.owner@[b].1 as int)
                  && self.blk(self.owner@[b].0 as int, self.owner@[b].1 as int) == b
    lemma_grow:       assert forall|q: int, i: int| post.live(q, i) == pre.live(q, i) by { }
    lemma_grow_block: assert(!pre.owner@.contains_key(b as nat));
        assert(blocks(post.lens[s] as int) == k + 1);
        the cover assert forall with assert(pre.free@.contains(x)) and choose, then
        assert forall|q: int, i: int| post.live(q, i) && (q != s || i != k) implies
            pre.live(q, i) && post.blk(q, i) == pre.blk(q, i) by { }        (k = pre.lens[s] / 16)
    lemma_release: assert(pre.live(s, k - 1)); the cover split on x == t; then
        assert forall|q: int, i: int| post.live(q, i) implies pre.live(q, i)
            && post.blk(q, i) == pre.blk(q, i) && (q != s || i != k - 1) by { }
    release_last: k = (lens[s] + 15) / 16; t = table[s * 4 + (k - 1) as usize]; free.push(t);
        owner.remove(t); lens.set(s, (k - 1) * 16); lemma_release(pre, *self, s, t).
*/
