// H145 | IOMMU domains: map, unmap, isolation | 1-2 h | learner-written struct invariant, at-most-one-mapping conjunct, exists conjunct kept across an update (witness assert and choose), assert forall with a case split, two-state lemmas with let ghost pre = *self, nested Vec read and set (t[d][p], t[d].set(p, x)), enum with a payload, Result with a frozen errno order, loop around a &mut self call with frame invariants, page arithmetic by a literal, milestones
// GOAL
//   An IOMMU puts every device in a domain: an I/O page table through which each DMA of the
//   device (a memory access the device makes by itself, at an I/O virtual address, IOVA) is
//   translated, so a device reaches only memory the kernel mapped for it. Isolation: no DMA
//   ever reaches a frame of the kernel or of another device. Model (named subset): 2 devices
//   d = 0, 1 (NDEV), each attached to its own domain; one single-level table per domain
//   of NPAGES = 16 IOVA pages of PAGE = 4096 bytes; NFRAMES = 32 physical frames; permission bits
//   IOMMU_READ = 1 and IOMMU_WRITE = 2 (include/linux/iommu.h); a frame is mapped at most once
//   (a frozen policy). entry(d, pg) = table[d][pg] is Some((frame, perms)) when IOVA page pg of
//   device d is mapped to physical frame `frame` with permission bits perms, and None when it is
//   unmapped. owner[f] says who holds frame f: Owner::Kernel (the kernel's own memory), Free, or
//   Dev(d) (handed to device d). safety(): 2 tables of 16 entries and 32 owners, and every mapped
//   entry of device d names a frame < NFRAMES owned by Dev(d). perm_ok and translate_spec are
//   M259's, per device: translate_spec(d, a, write) is Some(frame * PAGE + a % PAGE) when
//   d < NDEV, page a / PAGE < NPAGES is mapped to frame, and perm_ok(perms, write); else None
//   (a DMA fault). isolated(d, pa): frame pa / PAGE is < NFRAMES and owned by Dev(d). Errno is
//   this topic's error enum (E144). Write inv (a spec fn, yours): new establishes it, every
//   operation keeps it, and it implies safety().
//   1. new(reserved): no page mapped; frame f is Kernel when reserved[f], else Free.
//   2. dma_map(dev, pg, frame, perm), Linux's iommu_map: errors in map_err's order: EINVAL when
//      dev, pg or frame is out of range; EEXIST when page pg of dev is mapped (io-pgtable-arm's
//      answer); EPERM when frame is not Free. The ownership check is the model's (pKVM, Android's
//      protected KVM hypervisor, tracks page ownership this way; Linux's iommu_map does not).
//      Otherwise map the page and set owner[frame] = Dev(dev). On an error nothing changes.
//   3. dma_unmap(dev, pg), Linux's iommu_unmap: EINVAL when dev or pg is out of range or the page
//      is unmapped (stricter: Linux returns 0 bytes unmapped). Otherwise clear the entry, free
//      its frame, and return Ok(frame).
//   4. dma_access(dev, iova, write): one DMA address, Linux's iommu_iova_to_phys with the
//      permission check added (M259's translate). Return what translate_spec gives; every
//      address returned must be isolated(dev, pa), and no check of owner is needed for that.
//   5. dma_detach(dev), the teardown before iommu_detach_device: every page of dev unmapped,
//      every frame dev held becomes Free, the other table and the other frames unchanged.
//   dev, pg, frame, perm, iova and write are arbitrary (dma_detach requires dev < NDEV). Exec
//   arithmetic must not overflow. Single CPU. The MILESTONE helpers are optional. While inv is
//   `true // TODO`, the two milestone lemmas verify with empty bodies (their goal post.inv() is
//   then `true`): they are not done until inv is written.
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes). M037's entries (push loops) and M259's (translate) are
//   assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the functions below each have a SKELETON: the order in which those entries
//   are used. The MILESTONE helpers are named in them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Errno {
    EPERM,   // 1
    EIO,     // 5
    EBADF,   // 9
    ECHILD,  // 10
    EAGAIN,  // 11
    ENOMEM,  // 12
    EFAULT,  // 14
    EBUSY,   // 16
    EEXIST,  // 17
    EINVAL,  // 22
    ENFILE,  // 23
    EMFILE,  // 24
}

pub const PAGE: u64 = 4096;

pub const NDEV: u64 = 2;

pub const NPAGES: u64 = 16;

pub const NFRAMES: u64 = 32;

pub const IOMMU_READ: u8 = 1;

pub const IOMMU_WRITE: u8 = 2;

#[derive(Clone, Copy)]
pub enum Owner {
    Kernel,
    Free,
    Dev(u64),
}

pub open spec fn perm_ok(perms: u8, write: bool) -> bool {
    if write {
        perms & IOMMU_WRITE == IOMMU_WRITE
    } else {
        perms & IOMMU_READ == IOMMU_READ
    }
}

pub struct Iommu {
    pub table: Vec<Vec<Option<(u64, u8)>>>,
    pub owner: Vec<Owner>,
}

impl Iommu {
    pub open spec fn entry(&self, d: int, pg: int) -> Option<(u64, u8)> {
        self.table@[d]@[pg]
    }

    pub open spec fn shape(&self) -> bool {
        &&& self.table@.len() == NDEV
        &&& forall|d: int| 0 <= d < NDEV ==> (#[trigger] self.table@[d])@.len() == NPAGES
        &&& self.owner@.len() == NFRAMES
    }

    pub open spec fn safety(&self) -> bool {
        &&& self.shape()
        &&& forall|d: int, pg: int| 0 <= d < NDEV && 0 <= pg < NPAGES && (#[trigger] self.entry(d, pg)) is Some
            ==> (self.entry(d, pg)->0).0 < NFRAMES
                && self.owner@[(self.entry(d, pg)->0).0 as int] == Owner::Dev(d as u64)
    }

    // Some(pa): device d's DMA to IOVA a reaches physical address pa. None: it faults.
    pub open spec fn translate_spec(&self, d: int, a: int, write: bool) -> Option<int> {
        let p = a / (PAGE as int);
        if 0 <= d < NDEV && 0 <= a && p < NPAGES {
            match self.entry(d, p) {
                Some((frame, perms)) => if perm_ok(perms, write) {
                    Some(frame * PAGE + a % (PAGE as int))
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        }
    }

    pub open spec fn isolated(&self, d: int, pa: int) -> bool {
        &&& 0 <= pa / (PAGE as int) < NFRAMES
        &&& self.owner@[pa / (PAGE as int)] == Owner::Dev(d as u64)
    }

    pub open spec fn map_err(&self, dev: u64, pg: u64, frame: u64) -> Option<Errno> {
        if dev >= NDEV || pg >= NPAGES || frame >= NFRAMES {
            Some(Errno::EINVAL)
        } else if self.entry(dev as int, pg as int) is Some {
            Some(Errno::EEXIST)
        } else if !(self.owner@[frame as int] is Free) {
            Some(Errno::EPERM)
        } else {
            None
        }
    }

    pub open spec fn unmap_ok(&self, dev: u64, pg: u64) -> bool {
        dev < NDEV && pg < NPAGES && self.entry(dev as int, pg as int) is Some
    }
}
// END SPEC

impl Iommu {
    /* SKELETON · inv
      Your invariant: every operation `requires` it and must give it back, new must establish
      it, and safety() must follow from it at every return. The roles of its conjuncts (the
      formulas are yours):
        a. safety() itself.
        b. at most one mapping per frame: two mapped entries (of either device) that name the
           same frame are the same entry. Without it, unmapping one entry could free a frame
           that another entry still names.                                                    R5
        c. no leak: a frame owned by Dev(d) has d < NDEV and is named by some entry of
           device d (an exists over the page). dma_detach needs it: once every page of dev is
           unmapped, no frame can still be Dev(dev).                                    R2 R3
      That is all: a Free or Kernel frame is in no table already by a.
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each a conjunct deleted
      from the solution's inv. Without b: "postcondition not satisfied" on `post.inv()` in
      lemma_unmap. Without c (and the assert forall that serves it in each lemma): "postcondition
      not satisfied" on dma_detach's owner clause (`forall|f: int| … final(self).owner@[f] == if
      old(self).owner@[f] == Owner::Dev(dev) …`).
    */
    spec fn inv(&self) -> bool {
        &&& self.safety()
        &&& forall|d1: int, p1: int, d2: int, p2: int|
            0 <= d1 < NDEV && 0 <= p1 < NPAGES && 0 <= d2 < NDEV && 0 <= p2 < NPAGES
                && (#[trigger] self.entry(d1, p1)) is Some && (#[trigger] self.entry(d2, p2)) is Some
                && (self.entry(d1, p1)->0).0 == (self.entry(d2, p2)->0).0
                ==> d1 == d2 && p1 == p2
        &&& forall|f: int| 0 <= f < NFRAMES && (#[trigger] self.owner@[f]) is Dev ==> self.owner@[f]->0 < NDEV
            && exists|p: int| 0 <= p < NPAGES && maps(#[trigger] self.entry((self.owner@[f]->0) as int, p), f)
    }

    // MILESTONE (optional: change or delete)
    // dma_map keeps inv: the frame was Free, so no entry named it.
    proof fn lemma_map(pre: Iommu, post: Iommu, dev: u64, pg: u64, frame: u64, perm: u8)
        requires
            pre.inv(),
            pre.map_err(dev, pg, frame) is None,
            post.shape(),
            forall|d: int, p: int| 0 <= d < NDEV && 0 <= p < NPAGES ==> #[trigger] post.entry(d, p)
                == if d == dev && p == pg { Some((frame, perm)) } else { pre.entry(d, p) },
            post.owner@ == pre.owner@.update(frame as int, Owner::Dev(dev)),
        ensures
            post.inv(),
    {
        // WHY: the exists of conjunct c is not searched for: name the entry at every frame.
        assert forall|f: int| 0 <= f < NFRAMES && (#[trigger] post.owner@[f]) is Dev implies post.owner@[f]->0 < NDEV
            && exists|p: int| 0 <= p < NPAGES && maps(#[trigger] post.entry((post.owner@[f]->0) as int, p), f) by {
            if f == frame {
                assert(maps(post.entry(dev as int, pg as int), f));
            } else {
                let d = (pre.owner@[f]->0) as int;
                let p = choose|p: int| 0 <= p < NPAGES && maps(#[trigger] pre.entry(d, p), f);
                assert(maps(post.entry(d, p), f));
            }
        }
    }

    // MILESTONE (optional: change or delete)
    // dma_unmap keeps inv: the frame it frees is named by no other entry.
    proof fn lemma_unmap(pre: Iommu, post: Iommu, dev: u64, pg: u64)
        requires
            pre.inv(),
            pre.unmap_ok(dev, pg),
            post.shape(),
            forall|d: int, p: int| 0 <= d < NDEV && 0 <= p < NPAGES ==> #[trigger] post.entry(d, p)
                == if d == dev && p == pg { None } else { pre.entry(d, p) },
            post.owner@ == pre.owner@.update((pre.entry(dev as int, pg as int)->0).0 as int, Owner::Free),
        ensures
            post.inv(),
    {
        assert forall|f: int| 0 <= f < NFRAMES && (#[trigger] post.owner@[f]) is Dev implies post.owner@[f]->0 < NDEV
            && exists|p: int| 0 <= p < NPAGES && maps(#[trigger] post.entry((post.owner@[f]->0) as int, p), f) by {
            let d = (pre.owner@[f]->0) as int;
            let p = choose|p: int| 0 <= p < NPAGES && maps(#[trigger] pre.entry(d, p), f);
            assert(maps(post.entry(d, p), f));
        }
    }

    /* SKELETON · new
      1. The milestone empty_table(): 16 Nones pushed by a loop (M037's push loop: the length
         and "every entry pushed so far is None" as invariants).
      2. owner: the same kind of loop over reserved, pushing Kernel or Free.
      3. table: a new Vec and two pushes of empty_table(). Return Iommu { table, owner }.
         Nothing is mapped and no frame is Dev(_), so inv needs no proof text.
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each a step deleted from
      the solution. Without the "every entry pushed" invariant of the owner loop: "postcondition
      not satisfied" on `s.inv()` and on the owner clause. Without empty_table's: "postcondition
      not satisfied" on empty_table's `forall|p: int| … t@[p] is None`.
    */
    // BEGIN SPEC
    fn new(reserved: &Vec<bool>) -> (s: Iommu)
        requires
            reserved.len() == NFRAMES,
        ensures
            s.inv(),
            s.safety(),
            forall|d: int, p: int| 0 <= d < NDEV && 0 <= p < NPAGES ==> #[trigger] s.entry(d, p) is None,
            forall|f: int| 0 <= f < NFRAMES ==> #[trigger] s.owner@[f] == if reserved@[f] { Owner::Kernel } else { Owner::Free },
    // END SPEC
    {
        let mut owner: Vec<Owner> = Vec::new();
        for f in 0..reserved.len()
            invariant
                owner.len() == f,
                forall|k: int| 0 <= k < f ==> #[trigger] owner@[k] == if reserved@[k] { Owner::Kernel } else { Owner::Free },
        {
            if reserved[f] {
                owner.push(Owner::Kernel);
            } else {
                owner.push(Owner::Free);
            }
        }
        let mut table: Vec<Vec<Option<(u64, u8)>>> = Vec::new();
        table.push(empty_table());
        table.push(empty_table());
        Iommu { table, owner }
    }

    /* SKELETON · dma_map
      1. The EINVAL test on dev, pg and frame first: it bounds the indexes of steps 2 and 3.
      2. match self.table[d][p] (two indexes: inv's shape gives both lengths): Some(_) returns
         EEXIST. Exec `==` on these enums has no spec, so tell variants apart with match.     R1
      3. match self.owner[f]: anything but Owner::Free returns EPERM.
      4. Name the state (`let ghost pre = *self;`), write the entry with
         self.table[d].set(p, Some((frame, perm))), set owner[f] to Dev(dev), and call the
         milestone lemma_map(pre, *self, …).                                              R1 R4
      5. lemma_map's proof: conjuncts a and b need no text (the frame was Free, so by a no
         entry named it). Conjunct c needs an assert forall over the frames f, split on
         f == frame: for the new frame, assert that entry (dev, pg) names it (the witness);
         for any other Dev frame, choose its page in pre and assert that post's entry there
         still names it.                                                              R2 R3 W1
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each a step deleted from
      the solution. Without the lemma_map call: "postcondition not satisfied" on
      `final(self).inv()` and on `final(self).safety()`. In lemma_map, without the assert forall:
      "postcondition not satisfied" on `post.inv()`; without the witness assert of either branch:
      "assertion failed" on the assert forall.
    */
    // BEGIN SPEC
    fn dma_map(&mut self, dev: u64, pg: u64, frame: u64, perm: u8) -> (r: Result<(), Errno>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).safety(),
            match r {
                Ok(()) => old(self).map_err(dev, pg, frame) is None
                    && (forall|d: int, p: int| 0 <= d < NDEV && 0 <= p < NPAGES ==> #[trigger] final(self).entry(d, p)
                        == if d == dev && p == pg { Some((frame, perm)) } else { old(self).entry(d, p) })
                    && final(self).owner@ == old(self).owner@.update(frame as int, Owner::Dev(dev)),
                Err(e) => old(self).map_err(dev, pg, frame) == Some(e) && *final(self) == *old(self),
            },
    // END SPEC
    {
        if dev >= NDEV || pg >= NPAGES || frame >= NFRAMES {
            return Err(Errno::EINVAL);
        }
        let d = dev as usize;
        let p = pg as usize;
        let f = frame as usize;
        match self.table[d][p] {
            Some(_) => {
                return Err(Errno::EEXIST);
            },
            None => {},
        }
        match self.owner[f] {
            Owner::Free => {},
            _ => {
                return Err(Errno::EPERM);
            },
        }
        let ghost pre = *self;
        self.table[d].set(p, Some((frame, perm)));
        self.owner.set(f, Owner::Dev(dev));
        proof {
            Iommu::lemma_map(pre, *self, dev, pg, frame, perm);
        }
        Ok(())
    }

    /* SKELETON · dma_unmap
      1. EINVAL when dev or pg is out of range; then match self.table[d][p]: None is EINVAL
         too, Some((f, _)) gives the frame.                                                 R1
      2. Name the state, clear the entry with self.table[d].set(p, None), set owner[f] to Free,
         call the milestone lemma_unmap(pre, *self, dev, pg), and return Ok(f).            R1 R4
      3. lemma_unmap's proof: a and b need no text once inv has b: no other entry names f, so
         freeing it breaks no entry (R5). For c, the assert forall over the Dev frames, as in
         lemma_map without the new-frame case: choose the frame's page in pre and assert that
         post's entry there still names it.                                                 R3
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each a step deleted from
      the solution. Without the lemma_unmap call: "postcondition not satisfied" on
      `final(self).inv()` and on `final(self).safety()`. In lemma_unmap, without the assert
      forall: "postcondition not satisfied" on `post.inv()`; without the assert inside it:
      "assertion failed" on the assert forall.
    */
    // BEGIN SPEC
    fn dma_unmap(&mut self, dev: u64, pg: u64) -> (r: Result<u64, Errno>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).safety(),
            match r {
                Ok(f) => old(self).unmap_ok(dev, pg) && f == (old(self).entry(dev as int, pg as int)->0).0
                    && (forall|d: int, p: int| 0 <= d < NDEV && 0 <= p < NPAGES ==> #[trigger] final(self).entry(d, p)
                        == if d == dev && p == pg { None } else { old(self).entry(d, p) })
                    && final(self).owner@ == old(self).owner@.update(f as int, Owner::Free),
                Err(e) => e == Errno::EINVAL && !old(self).unmap_ok(dev, pg) && *final(self) == *old(self),
            },
    // END SPEC
    {
        if dev >= NDEV || pg >= NPAGES {
            return Err(Errno::EINVAL);
        }
        let d = dev as usize;
        let p = pg as usize;
        let frame = match self.table[d][p] {
            Some((f, _)) => f,
            None => {
                return Err(Errno::EINVAL);
            },
        };
        let ghost pre = *self;
        self.table[d].set(p, None);
        self.owner.set(frame as usize, Owner::Free);
        proof {
            Iommu::lemma_unmap(pre, *self, dev, pg);
        }
        Ok(frame)
    }

    /* SKELETON · dma_access
      1. M259's translate, per device: None when dev >= NDEV, or when page = iova / PAGE is
         >= NPAGES. Both tests come before the read self.table[dev][page].                   R1
      2. match that entry: None is None; Some((frame, perms)) tests perm_ok's own form
         (`perms & IOMMU_WRITE == IOMMU_WRITE`, or READ) and returns
         Some(frame * PAGE + iova % PAGE). inv gives frame < NFRAMES, so the product cannot
         overflow.
      3. Isolation needs no proof text: inv's safety part says the entry's frame is owned by
         Dev(dev), and (frame * PAGE + iova % PAGE) / PAGE == frame is division by a literal,
         which the solver does by itself.
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each a step changed in the
      solution. Without the dev test: "precondition not satisfied" twice at the table read (one
      per index). Without the page test: the same once, and "postcondition not satisfied" on the
      match clause. With `perms & need != 0` as the permission test (need the bit): "postcondition
      not satisfied" on the match clause (the ordinary solver does not know `&`; M259 R3).
    */
    // BEGIN SPEC
    fn dma_access(&self, dev: u64, iova: u64, write: bool) -> (r: Option<u64>)
        requires
            self.inv(),
        ensures
            match r {
                Some(pa) => self.translate_spec(dev as int, iova as int, write) == Some(pa as int),
                None => self.translate_spec(dev as int, iova as int, write) is None,
            },
            r matches Some(pa) ==> self.isolated(dev as int, pa as int),
    // END SPEC
    {
        if dev >= NDEV {
            return None;
        }
        let page = iova / PAGE;
        if page >= NPAGES {
            return None;
        }
        match self.table[dev as usize][page as usize] {
            None => None,
            Some((frame, perms)) => {
                let ok = if write {
                    perms & IOMMU_WRITE == IOMMU_WRITE
                } else {
                    perms & IOMMU_READ == IOMMU_READ
                };
                if ok {
                    Some(frame * PAGE + iova % PAGE)
                } else {
                    None
                }
            },
        }
    }

    /* SKELETON · dma_detach
      1. One loop, for p in 0..NPAGES, whose body calls self.dma_unmap(dev, p) and ignores the
         result: an unmapped page gives Err, which changes nothing.                          R6
      2. Invariants, by role (the formulas are yours):
           inv() holds after every page (the call's `requires`);                             R6
           dev < NDEV, restated (loop isolation);
           the pages of dev below p are unmapped;
           the other device's entries are those of old(self);                                R6
           a frame that old(self) had not given to Dev(dev) keeps its old owner;
           a frame that old(self) had given to Dev(dev) is now Free or still Dev(dev).
      3. After the loop no proof text: every page of dev is unmapped, so by inv's no-leak
         conjunct (c) no frame is still Dev(dev), and the last invariant leaves Free.
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each an invariant deleted
      from the solution. inv(): "precondition not satisfied" at the dma_unmap call, "postcondition
      not satisfied" on `final(self).inv()` and on `final(self).safety()`, and "invariant not
      satisfied at end of loop body" on the "keeps its old owner" invariant. dev < NDEV:
      "invariant not satisfied at end of loop body" on the "below p" invariant (plus two
      harmless "note: recommendation not met" on `old(self).owner@[f]`). "below p":
      "postcondition not satisfied" on the every-page clause and on the owner clause. The other
      device's entries: "postcondition not satisfied" on the other-device clause. Either owner
      invariant: "postcondition not satisfied" on the owner clause.
    */
    // BEGIN SPEC
    fn dma_detach(&mut self, dev: u64)
        requires
            old(self).inv(),
            dev < NDEV,
        ensures
            final(self).inv(),
            final(self).safety(),
            forall|p: int| 0 <= p < NPAGES ==> #[trigger] final(self).entry(dev as int, p) is None,
            forall|d: int, p: int| 0 <= d < NDEV && d != dev && 0 <= p < NPAGES
                ==> #[trigger] final(self).entry(d, p) == old(self).entry(d, p),
            forall|f: int| 0 <= f < NFRAMES ==> #[trigger] final(self).owner@[f]
                == if old(self).owner@[f] == Owner::Dev(dev) { Owner::Free } else { old(self).owner@[f] },
    // END SPEC
    {
        for p in 0..NPAGES
            invariant
                self.inv(),
                dev < NDEV,
                forall|q: int| 0 <= q < p ==> #[trigger] self.entry(dev as int, q) is None,
                forall|d: int, q: int| 0 <= d < NDEV && d != dev && 0 <= q < NPAGES
                    ==> #[trigger] self.entry(d, q) == old(self).entry(d, q),
                forall|f: int| 0 <= f < NFRAMES && old(self).owner@[f] != Owner::Dev(dev)
                    ==> #[trigger] self.owner@[f] == old(self).owner@[f],
                forall|f: int| 0 <= f < NFRAMES && old(self).owner@[f] == Owner::Dev(dev)
                    ==> #[trigger] self.owner@[f] == Owner::Free || self.owner@[f] == Owner::Dev(dev),
        {
            // WHY: an unmapped page gives Err, which changes nothing; the invariants cover both.
            let _ = self.dma_unmap(dev, p);
        }
    }
}

spec fn maps(e: Option<(u64, u8)>, f: int) -> bool {
    e is Some && (e->0).0 == f
}

// MILESTONE (optional: change or delete)
fn empty_table() -> (t: Vec<Option<(u64, u8)>>)
    ensures
        t@.len() == NPAGES,
        forall|p: int| 0 <= p < NPAGES ==> #[trigger] t@[p] is None,
{
    let mut t: Vec<Option<(u64, u8)>> = Vec::new();
    for p in 0..NPAGES
        invariant
            t@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] t@[q] is None,
    {
        t.push(None);
    }
    t
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv is safety() plus two facts safety() lacks: no frame is named by two entries (R5), and
    every Dev(d) frame is named by an entry of device d (an exists, R2). Then each update lemma
    is one assert forall over the frames that re-proves the exists (W1: a witness for a new
    frame, choose plus an assert for the others), called after the writes (R4). dma_detach is a
    loop around dma_unmap with inv and frame facts as invariants (R6).
H2. lemma_map and lemma_unmap: assert forall|f| (f is a Dev frame of post) implies (its device
    is < NDEV and some page of that device maps f) by { if f == frame { the witness
    (dev, pg) } else { choose the page p of pre; assert that post's entry at (d, p) maps f } }.
    dma_detach invariants: inv, dev < NDEV, the pages of dev below p are None, the other
    device's entries unchanged, frames not Dev(dev) in old(self) unchanged, frames Dev(dev) in
    old(self) now Free or Dev(dev).
H3. spec fn maps(e: Option<(u64, u8)>, f: int) -> bool { e is Some && (e->0).0 == f }
    inv:
        &&& self.safety()
        &&& forall|d1: int, p1: int, d2: int, p2: int| 0 <= d1 < NDEV && 0 <= p1 < NPAGES
                && 0 <= d2 < NDEV && 0 <= p2 < NPAGES
                && (#[trigger] self.entry(d1, p1)) is Some && (#[trigger] self.entry(d2, p2)) is Some
                && (self.entry(d1, p1)->0).0 == (self.entry(d2, p2)->0).0 ==> d1 == d2 && p1 == p2
        &&& forall|f: int| 0 <= f < NFRAMES && (#[trigger] self.owner@[f]) is Dev ==> self.owner@[f]->0 < NDEV
                && exists|p: int| 0 <= p < NPAGES && maps(#[trigger] self.entry((self.owner@[f]->0) as int, p), f)
    lemma_map, inside the assert forall: if f == frame { assert(maps(post.entry(dev as int, pg as int), f)); }
        else { let d = (pre.owner@[f]->0) as int;
               let p = choose|p: int| 0 <= p < NPAGES && maps(#[trigger] pre.entry(d, p), f);
               assert(maps(post.entry(d, p), f)); }
    dma_detach owner invariants:
        forall|f: int| 0 <= f < NFRAMES && old(self).owner@[f] != Owner::Dev(dev)
            ==> #[trigger] self.owner@[f] == old(self).owner@[f],
        forall|f: int| 0 <= f < NFRAMES && old(self).owner@[f] == Owner::Dev(dev)
            ==> #[trigger] self.owner@[f] == Owner::Free || self.owner@[f] == Owner::Dev(dev),
*/
