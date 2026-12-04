// H109 | Prefix cache: never trust the hash | 1.5-2 h | HashMapWithView get/insert, recursive spec over a parent chain with a termination guard, induction along the chain, is_prefix_of frame, early return from a loop, exists through a named spec fn, assert forall with a lemma call, &mut self helpers, map insert frame under a distinct-keys hypothesis, opaque spec fn, milestones
// GOAL
//   vLLM's automatic prefix caching lets a request reuse the KV cache (the attention keys and
//   values) that an earlier request with the same prompt start already computed. Prompts are cut
//   into full blocks of 16 tokens. Cached block b keeps its 16 tokens, block(toks, b) =
//   toks[16b .. 16b + 16], and its parent block parent[b]: the cached block that came before it
//   in the prompt that created it, or ROOT (= u32::MAX) for a first block.
//   full_prefix(toks, parent, b) is every token from the first block of that chain down to b:
//   the parent's full_prefix, then b's own 16 tokens. well_formed: toks.len() == 16 *
//   parent.len(), fewer than 2^31 blocks, and each parent is ROOT or a smaller id (so every chain
//   ends).
//   index maps a 64-bit key to a block id. The key of prompt block i, block_key(prompt, i), is the
//   polynomial hash chain_hash of the prompt's first 16(i + 1) tokens (like vLLM's block hash, it
//   covers the block and everything before it). Keys of different prompts can collide, and
//   nothing ties index to the blocks: any key may map to any number. Trusting the hash serves one
//   prompt another prompt's KV cache (vLLM's CVE-2025-25183 was crafted collisions of exactly
//   this kind).
//   1. lookup(prompt) returns r, the hits. r[i] is the index entry at block_key(prompt, i), and it
//      is a cached block whose full_prefix is exactly the prompt's first 16(i + 1) tokens. r ends
//      only at the end of the prompt's full blocks, or at the first block i whose key is missing
//      from index, or whose index entry b fails accepts(b, prev, prompt, i): b is a block, its
//      parent is prev (the previous hit, ROOT for i = 0), and its tokens are prompt block i. A
//      collision costs a cache miss, never a wrong cache.
//   2. insert(prompt) adds blocks so that every full prompt block i is cached: some block's
//      full_prefix is the prompt's first 16(i + 1) tokens (cached). Old blocks never change (the
//      old toks and parent are prefixes of the new ones). And index finds them: when the prompt's
//      block keys are all different (keys_distinct), every block i is served (serves): its key is
//      in index and maps to a block whose full_prefix is the prompt's first 16(i + 1) tokens.
//      When two keys of one prompt collide only one block can own the key, and the spec asks
//      nothing of index.
//   Given and verified: hash_block extends chain_hash by one block, and lemma_hash_empty says the
//   hash of no tokens is 0. chain_hash is #[verifier::opaque], so your code knows it only through
//   these two (unfolding its mod-2^64 arithmetic is what makes a failed proof run out of time).
//   The milestones are optional.
//   Model: one cache, one thread, B = 16 tokens per block, full blocks only; no eviction, no
//   reference counts, and no block ever changes once written. Memory is not modeled: the spec
//   does not forbid appending a block that is already cached.
//
// GUIDE
//   Entries R1–R11 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::hash_map::HashMapWithView;

verus! {

// BEGIN SPEC
const ROOT: u32 = 0xFFFF_FFFF;

struct PrefixCache {
    toks: Vec<u32>,
    parent: Vec<u32>,
    index: HashMapWithView<u64, u32>,
}

spec fn block(toks: Seq<u32>, b: int) -> Seq<u32> {
    toks.subrange(16 * b, 16 * b + 16)
}

spec fn full_prefix(toks: Seq<u32>, parent: Seq<u32>, b: nat) -> Seq<u32>
    decreases b,
{
    if parent[b as int] < b {
        full_prefix(toks, parent, parent[b as int] as nat) + block(toks, b as int)
    } else {
        block(toks, b as int)
    }
}

#[verifier::opaque]
spec fn chain_hash(prompt: Seq<u32>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        ((chain_hash(prompt, n - 1) * 1_000_003) % 0x1_0000_0000_0000_0000 + prompt[n - 1])
            % 0x1_0000_0000_0000_0000
    }
}

spec fn block_key(prompt: Seq<u32>, i: int) -> u64 {
    chain_hash(prompt, 16 * i + 16) as u64
}

spec fn keys_distinct(prompt: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < j < prompt.len() / 16
        ==> #[trigger] block_key(prompt, i) != #[trigger] block_key(prompt, j)
}

spec fn cached(toks: Seq<u32>, parent: Seq<u32>, prompt: Seq<u32>, i: int) -> bool {
    exists|b: nat| b < parent.len() && #[trigger] full_prefix(toks, parent, b) == prompt.subrange(0, 16 * i + 16)
}

impl PrefixCache {
    spec fn well_formed(&self) -> bool {
        &&& self.toks.len() == 16 * self.parent.len()
        &&& self.parent.len() < 0x8000_0000
        &&& forall|b: int| 0 <= b < self.parent.len() ==> self.parent[b] == ROOT || self.parent[b] < b
    }

    spec fn accepts(&self, b: u32, prev: u32, prompt: Seq<u32>, i: int) -> bool {
        &&& b < self.parent.len()
        &&& self.parent[b as int] == prev
        &&& block(self.toks@, b as int) == prompt.subrange(16 * i, 16 * i + 16)
    }

    spec fn serves(&self, prompt: Seq<u32>, i: int) -> bool {
        &&& self.index@.contains_key(block_key(prompt, i))
        &&& self.index@[block_key(prompt, i)] < self.parent.len()
        &&& full_prefix(self.toks@, self.parent@, self.index@[block_key(prompt, i)] as nat)
            == prompt.subrange(0, 16 * i + 16)
    }
}

// Given and verified: the hash of no tokens is 0.
proof fn lemma_hash_empty(prompt: Seq<u32>)
    ensures
        chain_hash(prompt, 0) == 0,
{
    reveal_with_fuel(chain_hash, 1);
}

// Given and verified: extends the hash of the first 16i tokens by prompt block i.
fn hash_block(h: u64, prompt: &Vec<u32>, i: usize) -> (r: u64)
    requires
        16 * i + 16 <= prompt.len(),
        h == chain_hash(prompt@, 16 * i),
    ensures
        r == chain_hash(prompt@, 16 * i + 16),
        r == block_key(prompt@, i as int),
{
    let mut r = h;
    let mut j: usize = 0;
    while j < 16
        invariant
            j <= 16,
            16 * i + 16 <= prompt.len(),
            r == chain_hash(prompt@, 16 * i + j),
        decreases 16 - j,
    {
        proof { reveal_with_fuel(chain_hash, 1); }
        r = r.wrapping_mul(1_000_003).wrapping_add(prompt[16 * i + j] as u64);
        j = j + 1;
    }
    r
}
// END SPEC

impl PrefixCache {
    // MILESTONE (optional: change or delete)
    // Compare cached block b with prompt block i, token by token.
    fn block_matches(&self, b: u32, prompt: &Vec<u32>, i: usize) -> (r: bool)
        requires
            self.well_formed(),
            b < self.parent.len(),
            16 * i + 16 <= prompt.len(),
        ensures
            r == (block(self.toks@, b as int) == prompt@.subrange(16 * i, 16 * i + 16)),
    {
        let base = 16 * (b as usize);
        let mut j: usize = 0;
        while j < 16
            invariant
                j <= 16,
                base == 16 * b,
                base + 16 <= self.toks.len(),
                16 * i + 16 <= prompt.len(),
                forall|k: int| 0 <= k < j ==> block(self.toks@, b as int)[k] == prompt@.subrange(16 * i, 16 * i + 16)[k],
            decreases 16 - j,
        {
            if self.toks[base + j] != prompt[16 * i + j] {
                // WHY: `return false` needs a counterexample: name the entry where the two differ.
                assert(block(self.toks@, b as int)[j as int] != prompt@.subrange(16 * i, 16 * i + 16)[j as int]);
                return false;
            }
            j = j + 1;
        }
        // WHY: element-by-element equality of the two 16-token sequences.
        assert(block(self.toks@, b as int) =~= prompt@.subrange(16 * i, 16 * i + 16));
        true
    }

    /* SKELETON · lookup
      1. n = prompt.len() / 16 full blocks. Keep r (the hits so far, a Vec), the running hash h
         (start 0) and prev (the last hit, ROOT before the first). Before the loop, call the given
         lemma_hash_empty(prompt@): chain_hash is opaque, so h == chain_hash(prompt@, 0) is
         unknown without it. Loop while r.len() < n, so i = r.len() is the prompt block being
         looked up.                                                                         R4, R11
      2. Invariants, by role:                                                                     R4
           self.well_formed(), restated: a loop does not see the function's `requires`
           n == prompt.len() / 16 and r.len() <= n
           h is chain_hash of the first 16 * r.len() prompt tokens (what hash_block needs)
           prev is r's last element, or ROOT while r is empty (the fourth postcondition's prev)
           every hit so far is right: the second postcondition, for the r built so far
           every hit so far is its index entry: the third postcondition, for the r built so far,
             with the same trigger (block_key(prompt@, k), not r[k])
      3. Body: h = hash_block(h, prompt, i), so h is block_key(prompt@, i); then match
         self.index.get(&h).                                                                      R1
           None: return r. The key is missing: the middle case of the fourth postcondition.       R4
           Some(b): never trust b. One `if` with three tests joined by &&, the bounds test
             first: b is a block id, its parent is prev, and block_matches(b, prompt, i). If one
             fails, return r: accepts fails, the last case.                                   R2, W1
           All three pass: push b and set prev = b. The every-hit invariant for b needs no lemma
           call: full_prefix(b) unfolds one level by itself. For i > 0, prev is a block id (below
           2^31), so prev != ROOT and well_formed gives prev < b: full_prefix(b) is
           full_prefix(prev) + block(b). For i = 0 the parent is ROOT, which is not < b, so
           full_prefix(b) is block(b) alone.                                                      R3
      4. block_matches (milestone): a 16-step loop whose invariant says the first j entries of
         the two 16-token sequences agree. At a mismatch, assert that they differ at entry j,
         then return false (a counterexample); after the loop, assert them equal with =~=. The
         index sums base + j and 16 * i + j need no overflow step: two invariants bound them by a
         Vec length (base + 16 <= self.toks.len() and 16 * i + 16 <= prompt.len()).              R4
      Checkpoints, each a change to the solution. Without the well_formed invariant:
      "precondition not satisfied" at the block_matches call (✘ self.well_formed()), and
      "invariant not satisfied at end of loop body" on the every-hit invariant. Without the
      parent test, or without the block_matches call (a lookup that trusts the index):
      "invariant not satisfied at end of loop body" on the every-hit invariant. With the parent
      test before the bounds test: "precondition not satisfied" on self.parent[b as usize].
      Without the prev invariant: "postcondition not satisfied" on the fourth postcondition, plus
      the every-hit invariant as above. Without the hash invariant: "precondition not
      satisfied" at the hash_block call (✘ h == chain_hash(prompt.view(), 16 * i)). Without the
      lemma_hash_empty call: "invariant not satisfied before loop" on the hash invariant. Without
      the index-entry invariant: "postcondition not satisfied" on the third postcondition. With
      that invariant's trigger on r[k], or with no #[trigger]: the same, plus "invariant not
      satisfied at end of loop body" on it (✘ on its contains_key part). In block_matches,
      without either assert: "postcondition not satisfied". Without 16 * i + 16 <= prompt.len()
      in its invariant: "possible arithmetic underflow/overflow" on 16 * i (✘ 16 * i < 4294967296)
      and "precondition not satisfied" on prompt[16 * i + j]. Without base + 16 <=
      self.toks.len(): "precondition not satisfied" on self.toks[base + j].
    */
    // BEGIN SPEC
    fn lookup(&self, prompt: &Vec<u32>) -> (r: Vec<u32>)
        requires
            self.well_formed(),
        ensures
            r.len() <= prompt.len() / 16,
            forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] < self.parent.len()
                && full_prefix(self.toks@, self.parent@, r[i] as nat) == prompt@.subrange(0, 16 * i + 16),
            forall|i: int| 0 <= i < r.len() ==> self.index@.contains_key(#[trigger] block_key(prompt@, i))
                && r[i] == self.index@[block_key(prompt@, i)],
            r.len() == prompt.len() / 16
                || !self.index@.contains_key(block_key(prompt@, r.len() as int))
                || !self.accepts(self.index@[block_key(prompt@, r.len() as int)],
                    if r.len() == 0 { ROOT } else { r[r.len() - 1] }, prompt@, r.len() as int),
    // END SPEC
    {
        let n = prompt.len() / 16;
        let mut r: Vec<u32> = Vec::new();
        let mut h: u64 = 0;
        let mut prev: u32 = ROOT;
        // WHY: chain_hash is opaque; this is the only way to learn chain_hash(prompt@, 0) == 0.
        proof { lemma_hash_empty(prompt@); }
        while r.len() < n
            invariant
                self.well_formed(),
                n == prompt.len() / 16,
                r.len() <= n,
                h == chain_hash(prompt@, 16 * r.len()),
                prev == if r.len() == 0 { ROOT } else { r[r.len() - 1] },
                forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] < self.parent.len()
                    && full_prefix(self.toks@, self.parent@, r[k] as nat) == prompt@.subrange(0, 16 * k + 16),
                // WHY: triggered on the key, as in the postcondition; with r[k] the contains_key part is lost.
                forall|k: int| 0 <= k < r.len() ==> self.index@.contains_key(#[trigger] block_key(prompt@, k))
                    && r[k] == self.index@[block_key(prompt@, k)],
            decreases n - r.len(),
        {
            let i = r.len();
            h = hash_block(h, prompt, i);
            match self.index.get(&h) {
                None => {
                    return r;
                },
                Some(bp) => {
                    let b = *bp;
                    // WHY: the index promises nothing about b. Bounds test first: && guards its right side.
                    if !((b as usize) < self.parent.len() && self.parent[b as usize] == prev
                        && self.block_matches(b, prompt, i)) {
                        return r;
                    }
                    r.push(b);
                    prev = b;
                },
            }
        }
        r
    }
}

// MILESTONE (optional: change or delete)
// Appending blocks (the old toks and parent are prefixes of the new ones) changes no old
// block's full_prefix.
proof fn lemma_append_frame(t1: Seq<u32>, p1: Seq<u32>, t2: Seq<u32>, p2: Seq<u32>, b: nat)
    requires
        t1.len() == 16 * p1.len(),
        t1.is_prefix_of(t2),
        p1.is_prefix_of(p2),
        b < p1.len(),
    ensures
        full_prefix(t2, p2, b) == full_prefix(t1, p1, b),
    decreases b,
{
    if p1[b as int] < b {
        // WHY: the induction hypothesis, at the parent (a smaller id).
        lemma_append_frame(t1, p1, t2, p2, p1[b as int] as nat);
    }
}

impl PrefixCache {
    // MILESTONE (optional: change or delete)
    // Append prompt block i as a new block whose parent is prev. The index is left alone.
    fn push_block(&mut self, prompt: &Vec<u32>, i: usize, prev: u32) -> (b: u32)
        requires
            old(self).well_formed(),
            old(self).parent.len() + 1 < 0x8000_0000,
            16 * i + 16 <= prompt.len(),
            prev == ROOT || prev < old(self).parent.len(),
        ensures
            final(self).well_formed(),
            b == old(self).parent.len(),
            final(self).parent@ == old(self).parent@.push(prev),
            final(self).toks@ == old(self).toks@ + prompt@.subrange(16 * i, 16 * i + 16),
            final(self).index@ == old(self).index@,
    {
        let b = self.parent.len() as u32;
        let ghost t0 = self.toks@;
        let mut j: usize = 0;
        while j < 16
            invariant
                j <= 16,
                16 * i + 16 <= prompt.len(),
                self.toks@ == t0 + prompt@.subrange(16 * i, 16 * i + j),
            decreases 16 - j,
        {
            self.toks.push(prompt[16 * i + j]);
            j = j + 1;
        }
        self.parent.push(prev);
        b
    }

    /* SKELETON · insert
      1. Reuse what is cached: let mut r = self.lookup(prompt). A call tells the caller only the
         callee's ensures: lookup's second one says that every block before r.len() is cached,
         with r[k] as the witness, and its third that r[k] is the index entry at that block's
         key. Then rehash the reused part: lemma_hash_empty, then a loop of hash_block calls for
         i in 0 .. r.len(), so that h == chain_hash(prompt@, 16 * i) when appending starts.   R7, R11
      2. Append the rest: loop while i < n, after ghost snapshots t0 = toks@ and p0 = parent@.
         Invariants, by role:                                                                 R6, R7
           self.well_formed(), and room for the blocks still to come (parent.len() + (n - i)
             below 2^31): push_block's requires
           the old blocks are kept: t0 and p0 are prefixes of the current toks@ and parent@
           h is chain_hash of the first 16 * i tokens, as in lookup
           r.len() == i, and lookup's every-hit invariant for this r (true after step 1)
           the index serves every block before i: under keys_distinct(prompt@), lookup's
             index-entry invariant for this r. It holds only under that hypothesis: write the
             invariant as an implication.                                                         W3
         No invariant ties t0 and p0 to old(self): inside the body only the invariant is known,
         but after the loop the earlier facts about what it never assigns come back, among them
         t0 == old(self).toks@ and p0 == old(self).parent@.
      3. Body: prev = ROOT if i == 0, else r[i - 1]; h = hash_block(h, prompt, i), so h is
         block_key(prompt@, i). Ghost snapshots t1 = toks@ and p1 = parent@, then
         b = self.push_block(prompt, i, prev) (milestone; its ensures must say that index is
         unchanged) and self.index.insert(h, b). The other keys of the prompt keep their entries
         (keys_distinct makes them different from h). Old hits keep their full_prefix: one assert
         forall over k < r.len() whose `by` block calls lemma_append_frame (milestone) on r[k].
         Then r.push(b): the new hit is right by the one-level unfolding, as in lookup.  R8, R10, W2
      4. After the loop: assert forall i < n that `cached` holds; inside the `by` block, assert
         r[i]'s full_prefix fact, which names the witness. The serves clause then needs no
         step: the index invariant at i = n, with the every-hit invariant.                        R9
      5. Milestones. push_block: 16 pushes in a loop whose invariant says toks@ is t0 plus the
         first j tokens of prompt block i (and 16 * i + 16 <= prompt.len(), for the reads), then
         one push onto parent. The loop assigns only self.toks, so self.parent@ ==
         old(self).parent@ and self.index@ == old(self).index@ stay known with no invariant.
         lemma_append_frame: induction on b with one recursive call at the parent when it is
         smaller.                                                                             R5, W2
      Checkpoints, each a change to the solution. Without the lemma call in step 3's `by` block:
      "assertion failed" on that assert forall; without the whole assert forall: "invariant not
      satisfied at end of loop body" on the every-hit invariant. Without the witness assert in
      step 4: "assertion failed" on that assert forall. Without the p0 invariant: "postcondition
      not satisfied" on old(self).parent@.is_prefix_of(final(self).parent@). Without the room
      invariant: "precondition not satisfied" at the push_block call (✘ on its room requires).
      Without the index invariant: "postcondition not satisfied" on the serves clause. With that invariant
      not conditional on keys_distinct: "invariant not satisfied at end of loop body" on it.
      Without self.index.insert(h, b), or without push_block's index ensures: "invariant not
      satisfied at end of loop body" on the index invariant. In lemma_append_frame, without the
      recursive call: "postcondition not satisfied". In push_block, without the loop invariant:
      "postcondition not satisfied" on well_formed and on the toks@ clause.
    */
    // BEGIN SPEC
    fn insert(&mut self, prompt: &Vec<u32>)
        requires
            old(self).well_formed(),
            old(self).parent.len() + prompt.len() / 16 < 0x8000_0000,
        ensures
            final(self).well_formed(),
            old(self).toks@.is_prefix_of(final(self).toks@),
            old(self).parent@.is_prefix_of(final(self).parent@),
            forall|i: int| 0 <= i < prompt.len() / 16 ==> #[trigger] cached(final(self).toks@, final(self).parent@, prompt@, i),
            keys_distinct(prompt@) ==> forall|i: int| 0 <= i < prompt.len() / 16
                ==> #[trigger] final(self).serves(prompt@, i),
    // END SPEC
    {
        let n = prompt.len() / 16;
        let mut r = self.lookup(prompt);
        let mut h: u64 = 0;
        let mut i: usize = 0;
        proof { lemma_hash_empty(prompt@); }
        while i < r.len()
            invariant
                i <= r.len() <= n,
                n == prompt.len() / 16,
                h == chain_hash(prompt@, 16 * i),
            decreases r.len() - i,
        {
            h = hash_block(h, prompt, i);
            i = i + 1;
        }
        let ghost t0 = self.toks@;
        let ghost p0 = self.parent@;
        while i < n
            invariant
                self.well_formed(),
                n == prompt.len() / 16,
                r.len() == i <= n,
                self.parent.len() + (n - i) < 0x8000_0000,
                t0.is_prefix_of(self.toks@),
                p0.is_prefix_of(self.parent@),
                h == chain_hash(prompt@, 16 * i),
                forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] < self.parent.len()
                    && full_prefix(self.toks@, self.parent@, r[k] as nat) == prompt@.subrange(0, 16 * k + 16),
                // WHY: a later block with the same key would overwrite an earlier entry.
                keys_distinct(prompt@) ==> forall|k: int| 0 <= k < i ==> self.index@.contains_key(#[trigger] block_key(prompt@, k))
                    && self.index@[block_key(prompt@, k)] == r[k],
            decreases n - i,
        {
            let prev = if i == 0 { ROOT } else { r[i - 1] };
            h = hash_block(h, prompt, i);
            let ghost t1 = self.toks@;
            let ghost p1 = self.parent@;
            let b = self.push_block(prompt, i, prev);
            self.index.insert(h, b);
            proof {
                assert forall|k: int| 0 <= k < r.len() implies
                    full_prefix(self.toks@, self.parent@, #[trigger] r[k] as nat) == full_prefix(t1, p1, r[k] as nat) by {
                    // WHY: push_block appended one block; every old hit keeps its full_prefix.
                    lemma_append_frame(t1, p1, self.toks@, self.parent@, r[k] as nat);
                }
            }
            r.push(b);
            i = i + 1;
        }
        assert forall|i: int| 0 <= i < prompt.len() / 16 implies #[trigger] cached(self.toks@, self.parent@, prompt@, i) by {
            // WHY: names the witness r[i]; the exists in `cached` is not searched for.
            assert(full_prefix(self.toks@, self.parent@, r[i] as nat) == prompt@.subrange(0, 16 * i + 16));
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lookup is one loop over the prompt's full blocks that stops at the first miss, and each of its
    early returns must prove the fourth postcondition (R4). A hit counts only after the three
    tests of accepts, done in exec code (R1, R2, W1). chain_hash is opaque: start from
    lemma_hash_empty (R11). insert = lookup, then append the missing blocks with each new block's
    parent the previous hit; old hits survive by the frame lemma (W2, R8), `cached` needs its
    witness named (R9), and the index part is a conditional invariant (R10, W3).
H2. lookup's invariant: well_formed, n == prompt.len() / 16, r.len() <= n, the running hash
    h == chain_hash(prompt@, 16 * r.len()), prev as the last element of r (ROOT when empty), and
    the second and third postconditions with r's current length. insert's append loop:
    well_formed, room (parent.len() + (n - i) < 2^31), the two is_prefix_of facts against ghost
    snapshots taken before the loop, the hash fact, r.len() == i, the same every-hit invariant,
    and keys_distinct(prompt@) ==> (lookup's index-entry invariant for k < i).
    lemma_append_frame: induction on b, one recursive call at the parent when it is smaller.
H3. lookup: `proof { lemma_hash_empty(prompt@); } while r.len() < n invariant self.well_formed(),
      n == prompt.len() / 16, r.len() <= n, h == chain_hash(prompt@, 16 * r.len()),
      prev == if r.len() == 0 { ROOT } else { r[r.len() - 1] },
      forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] < self.parent.len()
          && full_prefix(self.toks@, self.parent@, r[k] as nat) == prompt@.subrange(0, 16 * k + 16),
      forall|k: int| 0 <= k < r.len() ==> self.index@.contains_key(#[trigger] block_key(prompt@, k))
          && r[k] == self.index@[block_key(prompt@, k)],`
    body: `h = hash_block(h, prompt, r.len()); match self.index.get(&h) { None => { return r; },
      Some(bp) => { let b = *bp; if !((b as usize) < self.parent.len()
      && self.parent[b as usize] == prev && self.block_matches(b, prompt, r.len())) { return r; }
      r.push(b); prev = b; } }`
    insert's index invariant: `keys_distinct(prompt@) ==> forall|k: int| 0 <= k < i ==>
      self.index@.contains_key(#[trigger] block_key(prompt@, k)) && self.index@[block_key(prompt@, k)] == r[k],`
    insert's append body: `let ghost t1 = self.toks@; let ghost p1 = self.parent@;
      let b = self.push_block(prompt, i, prev); self.index.insert(h, b);
      proof { assert forall|k: int| 0 <= k < r.len() implies full_prefix(self.toks@, self.parent@,
          #[trigger] r[k] as nat) == full_prefix(t1, p1, r[k] as nat)
          by { lemma_append_frame(t1, p1, self.toks@, self.parent@, r[k] as nat); } }
      r.push(b);`
    push_block's loop invariant: self.toks@ == t0 + prompt@.subrange(16 * i, 16 * i + j); its
    ensures add final(self).index@ == old(self).index@.
*/
