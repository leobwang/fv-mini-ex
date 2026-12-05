// H120 | MTT translation: DMA touches only registered pages | 1-1.5 h | overflow-safe bounds check, / and % by the literal 4096, page-splitting while loop, guarded and disjunctive loop invariants, recursive spec flattening segments to addresses, push lemma with =~=, exists in a spec predicate, induction over drop_last, milestones
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); this problem is the responder NIC's address translation for one memory
//   region, as in the mlx4/mlx5 MPT/MTT: one page size of 4096 bytes and a page-aligned start.
//   A remote request names a virtual address range; the NIC's DMA (direct memory access) engine
//   reads and writes physical memory. A memory region (MR) mr covers the virtual range
//   [mr.va, mr.va + mr.len) ([a, b) means a to b - 1). Its MTT (memory translation table)
//   mr.mtt lists one physical frame start per virtual page: page p of the region (the bytes
//   va + 4096p .. va + 4096p + 4095) lives in the frame [mtt[p], mtt[p] + 4096).
//   mr_wf(mr): va is a multiple of 4096, va + len fits in u64, mtt has (len + 4095) / 4096
//   entries (one per page, the last one possibly partly used), and each entry is a multiple of
//   4096 below 2^52. page(mr, a) == (a - va) / 4096 is the page of virtual address a, and
//   pa_of(mr, a) == mtt[page(mr, a)] + (a - va) % 4096 its physical address.
//   A segment Seg { pa, slen } is one DMA descriptor: slen physical bytes from pa. addrs(segs)
//   lists the physical addresses the DMA engine touches for segs, in order. in_frame(mr, s): s
//   lies inside one registered frame. registered(mr, x): x lies inside some registered frame.
//   1. translate(mr, addr, n), for a request of n bytes from virtual address addr, returns None
//      exactly when n == 0 (no DMA at all; IBA C9-88 lets a zero-length op skip the check) or
//      [addr, addr + n) is not inside [va, va + len) (the Remote Access Error NAK). Otherwise it
//      returns Some(segs) with one segment per page that the range touches, every segment
//      nonempty and in_frame, and addrs(segs) == the sequence pa_of(mr, addr),
//      pa_of(mr, addr + 1), …, pa_of(mr, addr + n - 1).
//   2. dma_isolation(mr, segs): if every segment of segs is in_frame, every address in
//      addrs(segs) is registered: the DMA engine touches only registered pages.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Mr {
    pub va: u64,
    pub len: u64,
    pub mtt: Vec<u64>,
}

pub struct Seg {
    pub pa: u64,
    pub slen: u64,
}
// END SPEC

/* SKELETON · translate
  1. Check first. Return None if n == 0 or [addr, addr + n) is not inside [mr.va, mr.va + mr.len).
     Write the range test so that no exec + or - can overflow (M217's check).                 R6
  2. After the check, end = addr + n cannot overflow. A Vec segs, a cursor cur = addr, and one
     loop: while cur < end (decreases end - cur).
  3. In the body: cur's offset in its page, off = (cur - mr.va) % 4096, and its page index,
     (cur - mr.va) / 4096. The segment runs to the end of that page or to end, whichever comes
     first: slen = min(4096 - off, end - cur). Its pa is the page's mtt entry plus off. In a
     proof block before the push, call the milestone lemma_addrs_push on segs@ and the new
     segment. Push it, then move cur by slen.                                               R1 R2
  4. Invariants, in words (the formulas are yours):
       mr_wf restated                      loop isolation: the mtt read and pa's bound need it
       addr <= cur <= end, mr.va <= addr,  cur - mr.va cannot underflow; cur's page index is
         end <= mr.va + mr.len             below mtt.len()
       cur is addr, or end, or the start   every segment but the first and the last is a whole
         of a page                         page                                              R4
       the segment count, once cur > addr  one segment per page touched so far: the page of
                                           the last byte copied, minus addr's page, plus one
                                           (guarded: at cur == addr it is false when addr
                                           is mid-page)                                    R3 R4
       every segment so far                nonempty and in_frame (the postcondition's clause)
       addrs of the segments so far        the first cur - addr entries of the postcondition's
                                           sequence, as a Seq::new                            R2
  5. After the loop return Some(segs): at cur == end the invariants are the postconditions.
     The equation between sequences is proved entry by entry; in_frame's witness and the page
     arithmetic need no step (R1).
  The milestone lemma_addrs_push: addrs peels the last segment, so addrs(segs.push(s)) unfolds
  only once the verifier knows that segs.push(s) without its last entry is segs (`=~=`).      R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Range test written as
  addr + n > mr.va + mr.len: "possible arithmetic underflow/overflow" on addr + n. Without the
  lemma_addrs_push call: the note "while loop: not all errors may have been reported", then
  "invariant not satisfied at end of loop body" on the count invariant and on the addrs
  invariant. Without the restated mr_wf, or without end <= mr.va + mr.len: the same note, then
  "invariant not satisfied at end of loop body" on the every-segment invariant and
  "precondition not satisfied" on the mtt read. Without the alignment invariant: "invariant not
  satisfied at end of loop body" on the count invariant. Without the count invariant:
  "postcondition not satisfied". Without the addrs invariant: "postcondition not satisfied" and
  "invariant not satisfied at end of loop body" on the count invariant (an empty addrs is what
  says segs is still empty). The notes "not all errors may have been reported" and
  "recommendation not met" that come with some of these are harmless. In lemma_addrs_push,
  without its step: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn mr_wf(mr: Mr) -> bool {
    &&& mr.va % 4096 == 0
    &&& mr.va + mr.len <= u64::MAX
    &&& mr.mtt.len() == (mr.len + 4095) / 4096
    &&& forall|k: int| 0 <= k < mr.mtt.len() ==> #[trigger] mr.mtt[k] % 4096 == 0
        && mr.mtt[k] < 0x10_0000_0000_0000
}

spec fn page(mr: Mr, a: int) -> int {
    (a - mr.va) / 4096
}

spec fn pa_of(mr: Mr, a: int) -> int {
    mr.mtt[page(mr, a)] + (a - mr.va) % 4096
}

spec fn seg_addrs(s: Seg) -> Seq<int> {
    Seq::new(s.slen as nat, |i: int| s.pa + i)
}

spec fn addrs(segs: Seq<Seg>) -> Seq<int>
    decreases segs.len(),
{
    if segs.len() == 0 {
        Seq::empty()
    } else {
        addrs(segs.drop_last()) + seg_addrs(segs.last())
    }
}

spec fn in_frame(mr: Mr, s: Seg) -> bool {
    exists|k: int| 0 <= k < mr.mtt.len() && #[trigger] mr.mtt[k] <= s.pa
        && s.pa + s.slen <= mr.mtt[k] + 4096
}

fn translate(mr: &Mr, addr: u64, n: u64) -> (r: Option<Vec<Seg>>)
    requires
        mr_wf(*mr),
    ensures
        r is None <==> (n == 0 || !(mr.va <= addr && addr + n <= mr.va + mr.len)),
        r matches Some(segs) ==> {
            &&& segs.len() == page(*mr, addr + n - 1) - page(*mr, addr as int) + 1
            &&& forall|j: int| 0 <= j < segs.len() ==> #[trigger] segs[j].slen > 0
                && in_frame(*mr, segs[j])
            &&& addrs(segs@) == Seq::new(n as nat, |i: int| pa_of(*mr, addr + i))
        },
// END SPEC
{
    // WHY: addr + n could overflow u64; each test below is safe given the ones before it.
    if n == 0 || addr < mr.va || n > mr.len || addr - mr.va > mr.len - n {
        return None;
    }
    let end = addr + n;
    let mut segs: Vec<Seg> = Vec::new();
    let mut cur = addr;
    while cur < end
        invariant
            mr_wf(*mr),
            mr.va <= addr <= cur <= end,
            end <= mr.va + mr.len,
            // WHY: without it the count cannot grow by exactly one page per segment.
            cur == addr || cur == end || (cur - mr.va) % 4096 == 0,
            cur > addr ==> segs.len() == page(*mr, cur - 1) - page(*mr, addr as int) + 1,
            forall|j: int| 0 <= j < segs.len() ==> #[trigger] segs[j].slen > 0
                && in_frame(*mr, segs[j]),
            addrs(segs@) == Seq::new((cur - addr) as nat, |i: int| pa_of(*mr, addr + i)),
        decreases end - cur,
    {
        let off = (cur - mr.va) % 4096;
        let pg = (cur - mr.va) / 4096;
        let room = 4096 - off;
        let slen = if end - cur < room { end - cur } else { room };
        let pa = mr.mtt[pg as usize] + off;
        let s = Seg { pa, slen };
        proof {
            lemma_addrs_push(segs@, s);
        }
        segs.push(s);
        cur = cur + slen;
    }
    Some(segs)
}

// MILESTONE (optional: change or delete)
// Pushing a segment appends its addresses.
proof fn lemma_addrs_push(segs: Seq<Seg>, s: Seg)
    ensures
        addrs(segs.push(s)) == addrs(segs) + seg_addrs(s),
{
    // WHY: addrs unfolds by drop_last; the verifier does not see segs.push(s).drop_last() == segs.
    assert(segs.push(s).drop_last() =~= segs);
}

/* SKELETON · dma_isolation
  An induction on segs from the back, with the milestone lemma_registered_push as the step.
  1. The milestone lemma_registered_push: if every address of addrs(segs) is registered and s is
     in_frame, every address of addrs(segs.push(s)) is. Call lemma_addrs_push; the split of the
     indices into the old part and s's part, and in_frame's witness, need no step.            W1
  2. dma_isolation, `decreases segs.len()` in its statement. For an empty segs there is nothing
     to do. Otherwise, with d = segs.drop_last(): the recursive call on d (R5), then
     lemma_registered_push on d and segs.last(), then one `=~=`: d with segs.last() pushed is
     segs, so the milestone's conclusion is about segs.                                       W2
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the recursive call:
  "precondition not satisfied" on the lemma_registered_push call. Without the
  lemma_registered_push call, or without the `=~=`: "postcondition not satisfied". In
  lemma_registered_push, without the lemma_addrs_push call: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn registered(mr: Mr, x: int) -> bool {
    exists|k: int| 0 <= k < mr.mtt.len() && #[trigger] mr.mtt[k] <= x && x < mr.mtt[k] + 4096
}

proof fn dma_isolation(mr: Mr, segs: Seq<Seg>)
    requires
        forall|j: int| 0 <= j < segs.len() ==> #[trigger] in_frame(mr, segs[j]),
    ensures
        forall|t: int| 0 <= t < addrs(segs).len() ==> #[trigger] registered(mr, addrs(segs)[t]),
    decreases segs.len(),
// END SPEC
{
    if segs.len() > 0 {
        let d = segs.drop_last();
        dma_isolation(mr, d);
        lemma_registered_push(mr, d, segs.last());
        // WHY: the milestone speaks of d.push(last); this tells the verifier that is segs.
        assert(d.push(segs.last()) =~= segs);
    }
}

// MILESTONE (optional: change or delete)
// One more in_frame segment keeps every touched address registered.
proof fn lemma_registered_push(mr: Mr, segs: Seq<Seg>, s: Seg)
    requires
        forall|t: int| 0 <= t < addrs(segs).len() ==> #[trigger] registered(mr, addrs(segs)[t]),
        in_frame(mr, s),
    ensures
        forall|t: int| 0 <= t < addrs(segs.push(s)).len()
            ==> #[trigger] registered(mr, addrs(segs.push(s))[t]),
{
    lemma_addrs_push(segs, s);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. translate: check first without overflow (R6), then walk a cursor from addr to addr + n,
    one segment per page: each runs to the end of the cursor's page or to the end of the range
    (R1). dma_isolation: an induction from the back (R5) whose step is the milestone
    lemma_registered_push (W2), which rests on lemma_addrs_push (R2, W1).
H2. The loop's invariants: mr_wf and the bounds restated; "cur is addr, end or a page start"
    (R4); the count, guarded by cur > addr (R3, R4); every segment nonempty and in_frame; addrs
    of the segments is the Seq::new of the first cur - addr translated addresses. Call
    lemma_addrs_push before each push. dma_isolation: recursive call on segs.drop_last(), the
    milestone on it and segs.last(), then the `=~=` that puts segs back together (W2).
H3. if n == 0 || addr < mr.va || n > mr.len || addr - mr.va > mr.len - n { return None; }
    invariant mr_wf(*mr), mr.va <= addr <= cur <= end, end <= mr.va + mr.len,
        cur == addr || cur == end || (cur - mr.va) % 4096 == 0,
        cur > addr ==> segs.len() == page(*mr, cur - 1) - page(*mr, addr as int) + 1,
        forall|j: int| 0 <= j < segs.len() ==> #[trigger] segs[j].slen > 0 && in_frame(*mr, segs[j]),
        addrs(segs@) == Seq::new((cur - addr) as nat, |i: int| pa_of(*mr, addr + i)),
    lemma_addrs_push: assert(segs.push(s).drop_last() =~= segs);
    dma_isolation: let d = segs.drop_last(); dma_isolation(mr, d);
        lemma_registered_push(mr, d, segs.last()); assert(d.push(segs.last()) =~= segs);
*/
