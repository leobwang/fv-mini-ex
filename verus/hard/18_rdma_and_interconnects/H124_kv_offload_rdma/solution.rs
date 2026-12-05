// H124 | KV-cache offload never reads a block in flight | 1.5-2 h | learner-written struct invariant, Copy enum per entry with exec match, ghost Seq tags updated in proof blocks, slot ownership in both directions with exists, no slot named twice, two-state lemmas with let ghost pre = *self, bridging assert forall, exists witness, free-slot search loop over Vec<bool>, Vec::set on enum entries, milestones
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC (reliable connected) transport only, RDMA WRITE and
//   RDMA READ; this problem is an LLM server that moves KV-cache blocks between its GPU and a
//   remote host's memory with RDMA (remote direct memory access: the network card, the NIC,
//   copies the memory; no CPU touches it). The KV cache holds the attention keys and
//   values of the tokens seen so far, cut into logical blocks
//   b = 0 .. st.len() - 1. GPU memory has gpu_mem@.len() slots and remote memory
//   rem_mem@.len() slots, one block each. Data is ghost int tags: content@[b] is block b's
//   current data, gpu_mem@[g] and rem_mem@[r] what GPU slot g and remote slot r hold.
//   st[b] says where block b is: Gpu(g); Remote(r); Evicting(g, r), an RDMA WRITE in flight
//   copying GPU slot g to remote slot r; Fetching(g, r), an RDMA READ in flight copying remote
//   slot r into GPU slot g. gslot(x) and rslot(x) are the GPU and remote slot that x names (-1
//   for none); gpu_free(st, g) and rem_free(st, r) say that no block names that slot.
//   gpu_used and rem_used are bookkeeping bits, yours to keep right.
//   DMA (direct memory access) model: a transfer copies its data when it completes
//   (complete(b)), and completions arrive in any order (the transfers use several queue pairs),
//   so complete may be called on any in-flight block. Policy: a block in flight counts as gone
//   for readers and writers.
//   1. wf is yours to write: an invariant that new establishes and every method keeps.
//   2. new: blocks 0, 1 in GPU slots 0, 1; blocks 2, 3 in remote slots 0, 1; 2 GPU slots and 4
//      remote slots; block tags 10, 11, 12, 13; the free remote slots 2, 3 hold tag 0.
//   3. read_block(b) returns Some(g) exactly when st[b] is Gpu(g), and then
//      gpu_mem@[g] == content@[b]: a reader never gets a block in flight or a stale slot.
//   4. append(b, v) succeeds exactly when st[b] is Gpu(g); then content@[b] and gpu_mem@[g]
//      become v.
//   5. evict(b) and fetch(b) issue a transfer. evict returns Some(x) exactly when st[b] is Gpu
//      and some remote slot is free; x is a slot no block names, and st[b] becomes
//      Evicting(g, x). fetch is the mirror (Remote, a free GPU slot x, Fetching(x, r)). No data
//      moves yet. None changes nothing.
//   6. complete(b) lands the transfer of an in-flight block: the destination slot gets the
//      source slot's tag, and st[b] becomes Remote(r) (after Evicting) or Gpu(g) (after
//      Fetching).
//   Only append changes content. The five MILESTONE helpers are optional. While wf is still
//   `true // TODO`, the four milestone lemmas verify with empty bodies (their goal is post.wf(),
//   which is then `true`); they are not done until wf is written.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the functions below each have a SKELETON: the order in which those
//   entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
enum Blk {
    Gpu(usize),
    Evicting(usize, usize),
    Remote(usize),
    Fetching(usize, usize),
}

spec fn gslot(x: Blk) -> int {
    match x {
        Blk::Gpu(g) => g as int,
        Blk::Evicting(g, _) => g as int,
        Blk::Remote(_) => -1,
        Blk::Fetching(g, _) => g as int,
    }
}

spec fn rslot(x: Blk) -> int {
    match x {
        Blk::Gpu(_) => -1,
        Blk::Evicting(_, r) => r as int,
        Blk::Remote(r) => r as int,
        Blk::Fetching(_, r) => r as int,
    }
}

spec fn gpu_free(st: Seq<Blk>, g: int) -> bool {
    forall|b: int| 0 <= b < st.len() ==> gslot(#[trigger] st[b]) != g
}

spec fn rem_free(st: Seq<Blk>, r: int) -> bool {
    forall|b: int| 0 <= b < st.len() ==> rslot(#[trigger] st[b]) != r
}

struct Offload {
    st: Vec<Blk>,
    gpu_used: Vec<bool>,
    rem_used: Vec<bool>,
    content: Ghost<Seq<int>>,
    gpu_mem: Ghost<Seq<int>>,
    rem_mem: Ghost<Seq<int>>,
}
// END SPEC

// MILESTONE (optional: change or delete)
// The first false bit, or None when every bit is true.
fn find_free(used: &Vec<bool>) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < used.len() && !used[i as int],
        r is None ==> forall|i: int| 0 <= i < used.len() ==> used[i],
{
    for i in 0..used.len()
        invariant
            forall|k: int| 0 <= k < i ==> used[k],
    {
        if !used[i] {
            return Some(i);
        }
    }
    None
}

// The tag that block state x's valid copy holds: the source while a transfer is in flight.
spec fn holds(x: Blk, gpu_mem: Seq<int>, rem_mem: Seq<int>) -> int {
    match x {
        Blk::Gpu(g) => gpu_mem[g as int],
        Blk::Evicting(g, _) => gpu_mem[g as int],
        Blk::Remote(r) => rem_mem[r as int],
        Blk::Fetching(_, r) => rem_mem[r as int],
    }
}

impl Offload {
    /* SKELETON · wf
      Your invariant: every method `requires` it and must give it back, so it has to say what
      each proof needs. The roles of its conjuncts (the formulas are yours):
        a. sizes: one content tag per block; gpu_used as long as gpu_mem, rem_used as long as
           rem_mem.
        b. every slot a block names is in range, GPU and remote (-1, no slot, passes).
        c. a named slot is used, for GPU and for remote slots. Then a false bit means a free
           slot.
        d. a used slot is named: a used bit has some block b that names it (an exists). Then
           "every bit true" means "no slot free" (R6).
        e. no slot is named twice: two different blocks never name the same GPU slot, nor the
           same remote slot (when the first names one at all).
        f. content tags match the valid copy: content@[b] is gpu_mem@[g] for Gpu(g) and for
           Evicting(g, _) (the WRITE has not landed, so its source still holds the data), and
           rem_mem@[r] for Remote(r) and for Fetching(_, r) (the READ has not landed: GPU slot g
           holds garbage until complete). A helper spec fn with a match on Blk keeps it short.
      Write c and d as separate foralls, not as one `==` with !gpu_free: the `==` form makes
      every lemma prove an equality between two foralls, both directions, slot by slot. With c
      and d, each milestone lemma is a bridging assert forall plus a witness (R4, R5).
      Checkpoints, each a conjunct deleted from the solution's wf. Without f: "postcondition not
      satisfied" on read_block's `r matches Some(g) ==> …`. Without e for GPU slots: the same on
      `post.wf()` in lemma_evict_done and lemma_fetch_done, and on `final(self).wf()` in append.
      Without c for GPU slots: the same on `post.wf()` in lemma_fetch_issue, and "assertion
      failed" on fetch's witness `assert(gpu_free(self.st@, g as int));`. Without d for GPU
      slots: "assertion failed" on the assert forall in fetch's None branch.
    */
    spec fn wf(&self) -> bool {
        &&& self.content@.len() == self.st.len()
        &&& self.gpu_used.len() == self.gpu_mem@.len()
        &&& self.rem_used.len() == self.rem_mem@.len()
        &&& forall|b: int| 0 <= b < self.st.len() ==> gslot(#[trigger] self.st[b]) < self.gpu_used.len()
            && rslot(self.st[b]) < self.rem_used.len()
        &&& forall|b: int| 0 <= b < self.st.len() && gslot(#[trigger] self.st[b]) >= 0
            ==> self.gpu_used[gslot(self.st[b])]
        &&& forall|b: int| 0 <= b < self.st.len() && rslot(#[trigger] self.st[b]) >= 0
            ==> self.rem_used[rslot(self.st[b])]
        // WHY: the reverse direction; without it "every bit true" says nothing about freeness.
        &&& forall|g: int| 0 <= g < self.gpu_used.len() && #[trigger] self.gpu_used[g]
            ==> exists|b: int| 0 <= b < self.st.len() && gslot(#[trigger] self.st[b]) == g
        &&& forall|r: int| 0 <= r < self.rem_used.len() && #[trigger] self.rem_used[r]
            ==> exists|b: int| 0 <= b < self.st.len() && rslot(#[trigger] self.st[b]) == r
        // WHY: when a transfer lands, its destination slot's tag changes; no other block may read it.
        &&& forall|b1: int, b2: int| 0 <= b1 < self.st.len() && 0 <= b2 < self.st.len() && b1 != b2
            && gslot(#[trigger] self.st[b1]) >= 0 ==> gslot(self.st[b1]) != gslot(#[trigger] self.st[b2])
        &&& forall|b1: int, b2: int| 0 <= b1 < self.st.len() && 0 <= b2 < self.st.len() && b1 != b2
            && rslot(#[trigger] self.st[b1]) >= 0 ==> rslot(self.st[b1]) != rslot(#[trigger] self.st[b2])
        &&& forall|b: int| 0 <= b < self.st.len()
            ==> holds(#[trigger] self.st[b], self.gpu_mem@, self.rem_mem@) == self.content@[b]
    }

    // MILESTONE (optional: change or delete)
    // evict issued: block b goes from Gpu(g) to Evicting(g, x), and the free remote slot x
    // becomes used. No data moves.
    proof fn lemma_evict_issue(pre: Offload, post: Offload, b: int, g: usize, x: usize)
        requires
            pre.wf(),
            0 <= b < pre.st.len(),
            pre.st[b] == Blk::Gpu(g),
            x < pre.rem_used.len(),
            !pre.rem_used[x as int],
            post.st@ == pre.st@.update(b, Blk::Evicting(g, x)),
            post.rem_used@ == pre.rem_used@.update(x as int, true),
            post.gpu_used == pre.gpu_used,
            post.content == pre.content,
            post.gpu_mem == pre.gpu_mem,
            post.rem_mem == pre.rem_mem,
        ensures
            post.wf(),
    {
        assert forall|k: int| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}
        assert(rslot(post.st[b]) == x);
    }

    // MILESTONE (optional: change or delete)
    // The WRITE of an Evicting(g, x) block lands: rem_mem@[x] gets gpu_mem@[g], the block
    // becomes Remote(x), and GPU slot g is released.
    proof fn lemma_evict_done(pre: Offload, post: Offload, b: int, g: usize, x: usize)
        requires
            pre.wf(),
            0 <= b < pre.st.len(),
            pre.st[b] == Blk::Evicting(g, x),
            post.st@ == pre.st@.update(b, Blk::Remote(x)),
            post.gpu_used@ == pre.gpu_used@.update(g as int, false),
            post.rem_used == pre.rem_used,
            post.content == pre.content,
            post.gpu_mem == pre.gpu_mem,
            post.rem_mem@ == pre.rem_mem@.update(x as int, pre.gpu_mem@[g as int]),
        ensures
            post.wf(),
    {
        assert forall|k: int| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}
        assert(rslot(post.st[b]) == x);
    }

    // MILESTONE (optional: change or delete)
    // fetch issued: block b goes from Remote(x) to Fetching(g, x), and the free GPU slot g
    // becomes used. No data moves.
    proof fn lemma_fetch_issue(pre: Offload, post: Offload, b: int, g: usize, x: usize)
        requires
            pre.wf(),
            0 <= b < pre.st.len(),
            pre.st[b] == Blk::Remote(x),
            g < pre.gpu_used.len(),
            !pre.gpu_used[g as int],
            post.st@ == pre.st@.update(b, Blk::Fetching(g, x)),
            post.gpu_used@ == pre.gpu_used@.update(g as int, true),
            post.rem_used == pre.rem_used,
            post.content == pre.content,
            post.gpu_mem == pre.gpu_mem,
            post.rem_mem == pre.rem_mem,
        ensures
            post.wf(),
    {
        assert forall|k: int| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}
        // WHY: the witness for "gpu_used[g] ==> some block names g": the term post.st[b] is new.
        assert(gslot(post.st[b]) == g);
    }

    // MILESTONE (optional: change or delete)
    // The READ of a Fetching(g, x) block lands: gpu_mem@[g] gets rem_mem@[x], the block
    // becomes Gpu(g), and remote slot x is released.
    proof fn lemma_fetch_done(pre: Offload, post: Offload, b: int, g: usize, x: usize)
        requires
            pre.wf(),
            0 <= b < pre.st.len(),
            pre.st[b] == Blk::Fetching(g, x),
            post.st@ == pre.st@.update(b, Blk::Gpu(g)),
            post.rem_used@ == pre.rem_used@.update(x as int, false),
            post.gpu_used == pre.gpu_used,
            post.content == pre.content,
            post.rem_mem == pre.rem_mem,
            post.gpu_mem@ == pre.gpu_mem@.update(g as int, pre.rem_mem@[x as int]),
        ensures
            post.wf(),
    {
        assert forall|k: int| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}
        assert(gslot(post.st[b]) == g);
    }

    /* SKELETON · new
      1. st is a vec! literal of the four entries; gpu_used and rem_used are vec! literals of
         bools, true exactly for the slots those entries name.
      2. The ghost tags: bind each sequence first, `let ghost t = seq![…];`, then put Ghost(t)
         in the struct literal.
      Once wf is right, nothing else is needed: wf is checked on the literal values.
      Checkpoints. Ghost(seq![10int, 11, 12, 13]) written inside the struct literal: "unexpected
      ghost block attribute None" (before verification). rem_used with a third true bit:
      "postcondition not satisfied" on `s.wf()`.
    */
    // BEGIN SPEC
    fn new() -> (s: Offload)
        ensures
            s.wf(),
            s.st@ == seq![Blk::Gpu(0), Blk::Gpu(1), Blk::Remote(0), Blk::Remote(1)],
            s.gpu_used.len() == 2,
            s.rem_used.len() == 4,
            s.content@ == seq![10int, 11, 12, 13],
            s.gpu_mem@ == seq![10int, 11],
            s.rem_mem@ == seq![12int, 13, 0, 0],
    // END SPEC
    {
        let st = vec![Blk::Gpu(0), Blk::Gpu(1), Blk::Remote(0), Blk::Remote(1)];
        let ghost content = seq![10int, 11, 12, 13];
        let ghost gpu_mem = seq![10int, 11];
        let ghost rem_mem = seq![12int, 13, 0, 0];
        Offload {
            st,
            gpu_used: vec![true, true],
            rem_used: vec![true, true, false, false],
            content: Ghost(content),
            gpu_mem: Ghost(gpu_mem),
            rem_mem: Ghost(rem_mem),
        }
    }

    /* SKELETON · read_block
      1. match self.st[b]: Gpu(g) gives Some(g), every other variant None (the arms bind only
         usize payloads, which are copied).                                                 R1
      The second ensures then comes from wf's conjunct f, with no step.
      Checkpoints. Some(g) also for Evicting(g, _): "postcondition not satisfied" on the first
      ensures. Without wf's conjunct f: the same on `r matches Some(g) ==> …`.
    */
    // BEGIN SPEC
    fn read_block(&self, b: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            b < self.st.len(),
        ensures
            r == match self.st[b as int] {
                Blk::Gpu(g) => Some(g),
                _ => None::<usize>,
            },
            r matches Some(g) ==> g < self.gpu_mem@.len() && self.gpu_mem@[g as int] == self.content@[b as int],
    // END SPEC
    {
        match self.st[b] {
            Blk::Gpu(g) => Some(g),
            _ => None,
        }
    }

    /* SKELETON · append
      1. match self.st[b]. For Gpu(g): one proof block that writes both ghost tags,
         content@[b] and gpu_mem@[g], to v@ (with Seq::update); return true. Any other
         variant: return false.                                                          R1 R2
      wf is kept with no step: GPU slot g is named by b alone (conjunct e).
      Checkpoints. Without the content update: "postcondition not satisfied" on
      `final(self).wf()` and on `ok ==> final(self).content@ == …`. Without the gpu_mem update:
      the same on `final(self).wf()` and on `ok ==> final(self).gpu_mem@ == …`. Both also print
      the note "not all errors may have been reported", which is harmless.
    */
    // BEGIN SPEC
    fn append(&mut self, b: usize, v: Ghost<int>) -> (ok: bool)
        requires
            old(self).wf(),
            b < old(self).st.len(),
        ensures
            final(self).wf(),
            ok == old(self).st[b as int] is Gpu,
            final(self).st@ == old(self).st@,
            final(self).rem_mem@ == old(self).rem_mem@,
            ok ==> final(self).content@ == old(self).content@.update(b as int, v@),
            ok ==> final(self).gpu_mem@ == old(self).gpu_mem@.update(gslot(old(self).st[b as int]), v@),
            !ok ==> final(self).content@ == old(self).content@,
            !ok ==> final(self).gpu_mem@ == old(self).gpu_mem@,
    // END SPEC
    {
        match self.st[b] {
            Blk::Gpu(g) => {
                proof {
                    self.content@ = self.content@.update(b as int, v@);
                    self.gpu_mem@ = self.gpu_mem@.update(g as int, v@);
                }
                true
            }
            _ => false,
        }
    }

    /* SKELETON · evict
      1. match self.st[b]: only Gpu(g) can be evicted; every other variant returns None.     R1
      2. Ask the milestone find_free for a remote slot: find_free(&self.rem_used). Its body is a
         loop over the bits that returns Some(i) at the first false one; its invariant says
         every bit before i is true.                                                         R7
      3. Some(x). First assert rem_free(self.st@, x as int): wf's conjunct c gives it from the
         false bit, and the assert puts the term in front of the `exists` in the `r is Some <==>`
         clause (its witness).                                                                R5
         Then name the state (`let ghost pre = *self;`), set rem_used[x] to true and st[b] to
         Evicting(g, x) (Vec::set), call the milestone lemma_evict_issue(pre, *self, b as int,
         g, x), and return Some(x).                                                           R3
      4. None. Every bit is true; show that no remote slot is free with one assert forall over
         the slots y whose body mentions rem_used[y], so that wf's conjunct d fires and names a
         block. Return None: the frozen `*final(self) == *old(self)` needs no step.        R6 W2
      The milestone lemma_evict_issue: b keeps its GPU slot, and the new remote slot x was
      free. One bridging assert forall saying that every entry other than b is unchanged (R4),
      then, as in W1, the witness that b names x (R5). At this pin the verifier finds this
      witness alone, so it is optional here; lemma_fetch_issue's twin is not.         R4 R5 W1
      Checkpoints. Without step 3's assert: "postcondition not satisfied" on `r is Some <==> …`.
      Without the lemma call: the same on `final(self).wf()`. Without step 4's assert forall:
      the same on `r is Some <==> …`; with it but without the mention of rem_used[y] in its
      body: "assertion failed" on the assert forall. In lemma_evict_issue, without the bridging
      assert forall: "postcondition not satisfied" on `post.wf()`. In find_free, without the
      invariant: the same on `r is None ==> …`. Try them on a copy with
      `tools/check-file <copy>`.
    */
    // BEGIN SPEC
    fn evict(&mut self, b: usize) -> (r: Option<usize>)
        requires
            old(self).wf(),
            b < old(self).st.len(),
        ensures
            final(self).wf(),
            r is Some <==> (old(self).st[b as int] is Gpu
                && exists|x: int| 0 <= x < old(self).rem_mem@.len() && rem_free(old(self).st@, x)),
            r matches Some(x) ==> x < old(self).rem_mem@.len() && rem_free(old(self).st@, x as int)
                && final(self).st@ == old(self).st@.update(b as int,
                    Blk::Evicting(gslot(old(self).st[b as int]) as usize, x)),
            r is Some ==> final(self).content@ == old(self).content@
                && final(self).gpu_mem@ == old(self).gpu_mem@
                && final(self).rem_mem@ == old(self).rem_mem@,
            r is None ==> *final(self) == *old(self),
    // END SPEC
    {
        match self.st[b] {
            Blk::Gpu(g) => match find_free(&self.rem_used) {
                Some(x) => {
                    // WHY: the witness for the exists in the `r is Some <==>` clause.
                    assert(rem_free(self.st@, x as int));
                    let ghost pre = *self;
                    self.rem_used.set(x, true);
                    self.st.set(b, Blk::Evicting(g, x));
                    proof { Self::lemma_evict_issue(pre, *self, b as int, g, x); }
                    Some(x)
                }
                None => {
                    assert forall|y: int| 0 <= y < self.rem_mem@.len() implies !rem_free(self.st@, y) by {
                        // WHY: mentions the bit, so wf's "used ==> some block names it" fires.
                        assert(self.rem_used[y]);
                    }
                    None
                }
            },
            _ => None,
        }
    }

    /* SKELETON · fetch
      evict's mirror: Remote(x) is the only state that can be fetched; find_free(&self.gpu_used)
      gives the GPU slot g; assert gpu_free(self.st@, g as int) (R5); name the state, set
      gpu_used[g] and st[b] to Fetching(g, x), call the milestone lemma_fetch_issue(pre, *self,
      b as int, g, x) (R3). None: the assert forall over GPU slots mentioning gpu_used[y] (R6).
      The milestone lemma_fetch_issue: the bridging assert forall (R4) and the witness that b
      names g now (R5).                                                           R1 R3 R5 R6 W1
      Checkpoints. In lemma_fetch_issue, without the witness `assert(gslot(post.st[b]) == g);`:
      "postcondition not satisfied" on `post.wf()`; without the bridging assert forall: the
      same. In fetch, without the assert of gpu_free: "postcondition not satisfied" on
      `r is Some <==> …`.
    */
    // BEGIN SPEC
    fn fetch(&mut self, b: usize) -> (r: Option<usize>)
        requires
            old(self).wf(),
            b < old(self).st.len(),
        ensures
            final(self).wf(),
            r is Some <==> (old(self).st[b as int] is Remote
                && exists|x: int| 0 <= x < old(self).gpu_mem@.len() && gpu_free(old(self).st@, x)),
            r matches Some(x) ==> x < old(self).gpu_mem@.len() && gpu_free(old(self).st@, x as int)
                && final(self).st@ == old(self).st@.update(b as int,
                    Blk::Fetching(x, rslot(old(self).st[b as int]) as usize)),
            r is Some ==> final(self).content@ == old(self).content@
                && final(self).gpu_mem@ == old(self).gpu_mem@
                && final(self).rem_mem@ == old(self).rem_mem@,
            r is None ==> *final(self) == *old(self),
    // END SPEC
    {
        match self.st[b] {
            Blk::Remote(x) => match find_free(&self.gpu_used) {
                Some(g) => {
                    assert(gpu_free(self.st@, g as int));
                    let ghost pre = *self;
                    self.gpu_used.set(g, true);
                    self.st.set(b, Blk::Fetching(g, x));
                    proof { Self::lemma_fetch_issue(pre, *self, b as int, g, x); }
                    Some(g)
                }
                None => {
                    assert forall|y: int| 0 <= y < self.gpu_mem@.len() implies !gpu_free(self.st@, y) by {
                        assert(self.gpu_used[y]);
                    }
                    None
                }
            },
            _ => None,
        }
    }

    /* SKELETON · complete
      1. Name the state before any change (`let ghost pre = *self;`), then match self.st[b].  R3
      2. Evicting(g, x): the WRITE lands. Clear gpu_used[g] (no block names the source slot
         now), set st[b] to Remote(x), and in one proof block copy the tag,
         rem_mem@[x] := gpu_mem@[g], then call the milestone lemma_evict_done(pre, *self,
         b as int, g, x).                                                                 R2 R3
      3. Fetching(g, x): the READ lands, mirrored: clear rem_used[x], st[b] := Gpu(g),
         gpu_mem@[g] := rem_mem@[x], lemma_fetch_done.
      4. The other variants cannot occur (the requires): `_ => {}`.
      The two milestone lemmas: the bridging assert forall (R4) and the witness that b still
      names its destination slot (R5; lemma_fetch_done needs it, lemma_evict_done passes
      without it at this pin). The released source slot needs no step: conjunct e says only b
      named it, and conjunct f holds for b because the copied tag is the source's.        R4 R5
      Checkpoints. Without the copy in step 2: "postcondition not satisfied" on the
      `matches Blk::Evicting(g, x) ==> …` clause, and "precondition not satisfied" at the call
      of lemma_evict_done (and the note "not all errors may have been reported", which is
      harmless). Without clearing gpu_used[g]: "precondition not satisfied" at that call.
      Without the call: "postcondition not satisfied" on `final(self).wf()`. In
      lemma_fetch_done, without the witness: "postcondition not satisfied" on `post.wf()`. In
      either lemma, without the bridging assert forall: the same.
    */
    // BEGIN SPEC
    fn complete(&mut self, b: usize)
        requires
            old(self).wf(),
            b < old(self).st.len(),
            old(self).st[b as int] is Evicting || old(self).st[b as int] is Fetching,
        ensures
            final(self).wf(),
            final(self).content@ == old(self).content@,
            old(self).st[b as int] matches Blk::Evicting(g, x) ==> {
                &&& final(self).st@ == old(self).st@.update(b as int, Blk::Remote(x))
                &&& final(self).gpu_mem@ == old(self).gpu_mem@
                &&& final(self).rem_mem@ == old(self).rem_mem@.update(x as int, old(self).gpu_mem@[g as int])
            },
            old(self).st[b as int] matches Blk::Fetching(g, x) ==> {
                &&& final(self).st@ == old(self).st@.update(b as int, Blk::Gpu(g))
                &&& final(self).rem_mem@ == old(self).rem_mem@
                &&& final(self).gpu_mem@ == old(self).gpu_mem@.update(g as int, old(self).rem_mem@[x as int])
            },
    // END SPEC
    {
        let ghost pre = *self;
        match self.st[b] {
            Blk::Evicting(g, x) => {
                self.gpu_used.set(g, false);
                self.st.set(b, Blk::Remote(x));
                proof {
                    self.rem_mem@ = self.rem_mem@.update(x as int, self.gpu_mem@[g as int]);
                    Self::lemma_evict_done(pre, *self, b as int, g, x);
                }
            }
            Blk::Fetching(g, x) => {
                self.rem_used.set(x, false);
                self.st.set(b, Blk::Gpu(g));
                proof {
                    self.gpu_mem@ = self.gpu_mem@.update(g as int, self.rem_mem@[x as int]);
                    Self::lemma_fetch_done(pre, *self, b as int, g, x);
                }
            }
            _ => {}
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Let the used bits mirror the block states exactly, in both directions (wf's c and d), forbid
    a slot being named twice (e), and say where each block's valid copy is (f): the SOURCE slot
    while its transfer is in flight. Then every method changes one entry of st and one bit, and
    each milestone lemma is one bridging assert forall (R4) plus a witness (R5), as in W1.
H2. wf: the sizes; every named slot in range; named ==> used; used ==> exists a naming block (R6
    uses it); no slot named twice; content@[b] == the tag of b's valid copy. evict/fetch: match
    (R1), find_free (R7), assert the slot is free (R5), let ghost pre, two sets, the issue lemma
    (R3); None: an assert forall that mentions the bit (R6, W2). complete: let ghost pre, match,
    clear the source bit, set st[b], copy the tag in a proof block (R2), the done lemma.
H3. spec fn holds(x: Blk, gm: Seq<int>, rm: Seq<int>) -> int { match x { Blk::Gpu(g) => gm[g as int],
        Blk::Evicting(g, _) => gm[g as int], Blk::Remote(r) => rm[r as int], Blk::Fetching(_, r) => rm[r as int] } }
    wf, conjuncts d and f:
        forall|g: int| 0 <= g < self.gpu_used.len() && #[trigger] self.gpu_used[g]
            ==> exists|b: int| 0 <= b < self.st.len() && gslot(#[trigger] self.st[b]) == g
        forall|b: int| 0 <= b < self.st.len() ==> holds(#[trigger] self.st[b], self.gpu_mem@, self.rem_mem@) == self.content@[b]
    every lemma: assert forall|k: int| 0 <= k < post.st.len() && k != b implies post.st[k] == pre.st[k] by {}
        then assert(gslot(post.st[b]) == g); (or rslot … == x for the remote slot b names)
    evict, None: assert forall|y: int| 0 <= y < self.rem_mem@.len() implies !rem_free(self.st@, y)
        by { assert(self.rem_used[y]); }
*/
