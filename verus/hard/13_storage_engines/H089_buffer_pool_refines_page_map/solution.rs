// H089 | Buffer pool refines a page map | 1-2 h | buffer pool, pin counts, write-back on eviction, learner-written wf, Ghost<Map> field, Map::insert, exists witness, trigger direction after Vec::set, forall-ensures lemma, refinement to a Map
// GOAL
//   A buffer pool keeps copies of disk pages in memory frames. disk holds 8 pages of one u64
//   each (page p is disk[p]); frames holds 4 frames. Frame { valid, pid, data, dirty, pin } is
//   M165's frame plus a pin count: a valid frame holds page pid's contents in data, dirty means
//   data was changed in memory and not yet written back to disk, and pin counts the callers
//   using the frame. A pinned frame (pin > 0) is never evicted (reused for another page).
//   resident(fs, p): some valid frame of fs holds page p. same_residence(a, b): a and b agree on
//   valid, pid and pin. written_back(disk, fr): disk after frame fr's page is written to it if fr
//   is valid and dirty, and disk itself otherwise.
//   The pool refines a page map: the ghost field logical (spec-only state, never compiled) is the
//   Map<u32, u64> from page to contents that a caller sees. Write the body of wf (the stub's
//   false): the invariant every method requires and gives back, which ties frames and disk to
//   logical. Then write new, fetch (pin page pid; on a miss, when no frame holds pid, evict an
//   unpinned frame, writing it back first if dirty, and load the page), write, read and unpin.
//   read returns logical[pid] and write changes logical by insert(pid, v) while leaving disk
//   alone (the new data reaches disk only when the frame is evicted); with new's
//   logical[p] == disk[p], that makes the ghost map the real contents. The contracts also fix the
//   disk after each method: only a fetch that evicts a dirty page changes it, and only that page. A
//   loaded page is clean. The check sees the disk when a method returns, not each access to it: a
//   store undone before the return is not seen. old(x) / final(x) are x at the start / at the
//   return. The client at the end is frozen and verifies from the contracts alone.
//
// GUIDE
//   Entries R1–R6 and the worked combinations W1–W2: one per construct, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf, new and the four methods below have a SKELETON: the order in which those entries are
//   used. The four MILESTONE helpers are named in fetch's.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
struct Frame {
    valid: bool,
    pid: u32,
    data: u64,
    dirty: bool,
    pin: u32,
}

struct Pool {
    frames: Vec<Frame>,
    disk: Vec<u64>,
    logical: Ghost<Map<u32, u64>>,
}

spec fn resident(fs: Seq<Frame>, p: u32) -> bool {
    exists|k: int| 0 <= k < fs.len() && (#[trigger] fs[k]).valid && fs[k].pid == p
}

spec fn same_residence(a: Frame, b: Frame) -> bool {
    a.valid == b.valid && a.pid == b.pid && a.pin == b.pin
}

spec fn written_back(disk: Seq<u64>, fr: Frame) -> Seq<u64> {
    if fr.valid && fr.dirty { disk.update(fr.pid as int, fr.data) } else { disk }
}
// END SPEC

impl Pool {
    /* SKELETON · wf
      The contracts speak only of the frames' valid, pid and pin and of logical; wf is where data
      and disk get tied to logical. The guide's ok() in Part W has the same shape on other
      objects. One `&&&` conjunct per role:
        a. the shape: 4 frames and 8 disk pages (every frames[f] and disk[p] needs it)
        b. a valid frame holds a real page, pid < 8 (the write-back's disk.set needs it)
        c. distinct residence: two different valid frames never hold the same page                W2
        d. a valid frame shows its page's logical contents (read's ensures)                       R2
        e. a valid clean frame matches the disk (so evicting it may skip the write-back)
        f. a page that no frame holds has its logical contents on disk (a miss loads it)          R1
      b, d and e are foralls over k with 0 <= k < 4, triggered on `(#[trigger] self.frames[k]).valid`
      (M165's shape). c compares two frames, so it is a forall over i and j (0 <= i, j < 4,
      i != j) with two triggers, `(#[trigger] self.frames[i]).valid` and the same on j: W2's
      off-row shows it on tables. f is a forall over p: u32 with p < 8 && !resident(self.frames@, p),
      triggered on self.logical@[p]. No conjunct about logical's domain is needed: only new's
      ensures mentions it, and write inserts at a page already in it.
      Checkpoints (each conjunct deleted from the solution, with the solution's methods).
      Without a: "precondition not satisfied" at the frames[…] reads and disk[…] reads, the set
      calls and the lemma calls of every method, and at fetch's self.load(f, pid) call (its
      requires `!resident(old(self).frames@, pid)`: lookup's ensures no longer gives it), and
      "postcondition not satisfied" at lookup's `r is None ==> !resident(self.frames@, pid)`. Without b:
      "precondition not satisfied" at evict's disk.set(…) only. Without c: "postcondition not
      satisfied" at write's final(self).wf(), ✘ on d (another frame holding the same page keeps
      its old data). Without d: the same postcondition at evict (✘ on f) and at read's ensures.
      Without e: the same at evict (✘ on f). Without f: the same at load (✘ on d).
      On the untouched stub, false makes every other method's requires false, so ./check shows
      errors only in new: "postcondition not satisfied" at s.wf() and at its frames clause, then
      "note: function body check: not all errors may have been reported": Verus stops after
      those two, so new's two logical clauses are not reported yet.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.frames.len() == 4
        &&& self.disk.len() == 8
        &&& forall|k: int| 0 <= k < 4 && (#[trigger] self.frames[k]).valid ==> self.frames[k].pid < 8
        &&& forall|i: int, j: int|
            0 <= i < 4 && 0 <= j < 4 && i != j && (#[trigger] self.frames[i]).valid && (#[trigger] self.frames[j]).valid
                ==> self.frames[i].pid != self.frames[j].pid
        &&& forall|k: int|
            0 <= k < 4 && (#[trigger] self.frames[k]).valid ==> self.logical@[self.frames[k].pid] == self.frames[k].data
        &&& forall|k: int|
            0 <= k < 4 && (#[trigger] self.frames[k]).valid && !self.frames[k].dirty
                ==> self.frames[k].data == self.disk[self.frames[k].pid as int]
        // WHY: resident is an exists; this conjunct is what forces the write-back on eviction.
        &&& forall|p: u32| p < 8 && !resident(self.frames@, p) ==> #[trigger] self.logical@[p] == self.disk[p as int]
    }

    /* SKELETON · new
      1. Four invalid frames with pin 0: vec![Frame { … }; 4] is a Vec of 4 copies.
      2. A `let ghost` map: Map::<u32, u64>::empty() and 8 calls .insert(p, disk[p]), p = 0 … 7.  R2
         The domain clause then needs no step.
      3. Pool { frames, disk, logical: Ghost(m) }. wf holds with no step: no frame is valid, so
         no page is resident and f is exactly `logical[p] == disk[p]`.
      Checkpoint. Leaving out .insert(7, disk[7]): "postcondition not satisfied" at s.wf()
      (✘ on f) and at the domain clause.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    fn new(disk: Vec<u64>) -> (s: Pool)
        requires
            disk.len() == 8,
        ensures
            s.wf(),
            forall|k: int| 0 <= k < 4 ==> !s.frames[k].valid && s.frames[k].pin == 0,
            forall|p: u32| s.logical@.dom().contains(p) <==> p < 8,
            forall|p: u32| p < 8 ==> s.logical@[p] == disk[p as int],
            s.disk@ == disk@,
    // END SPEC
    {
        let frames = vec![Frame { valid: false, pid: 0, data: 0, dirty: false, pin: 0 }; 4];
        let ghost m = Map::<u32, u64>::empty()
            .insert(0, disk[0]).insert(1, disk[1]).insert(2, disk[2]).insert(3, disk[3])
            .insert(4, disk[4]).insert(5, disk[5]).insert(6, disk[6]).insert(7, disk[7]);
        Pool { frames, disk, logical: Ghost(m) }
    }

    // MILESTONE (optional: change or delete)
    // The hit test: the frame that holds page pid, if any.
    fn lookup(&self, pid: u32) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            r matches Some(f) ==> f < 4 && self.frames[f as int].valid && self.frames[f as int].pid == pid,
            r is None ==> !resident(self.frames@, pid),
    {
        for i in 0..4
            invariant
                self.wf(),
                forall|k: int| 0 <= k < i ==> !(self.frames[k].valid && self.frames[k].pid == pid),
        {
            if self.frames[i].valid && self.frames[i].pid == pid {
                return Some(i);
            }
        }
        None
    }

    // MILESTONE (optional: change or delete)
    // An eviction victim: any unpinned frame (the replacement policy is topic 17's).
    fn victim(&self) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            r matches Some(f) ==> f < 4 && self.frames[f as int].pin == 0,
            r is None ==> forall|k: int| 0 <= k < 4 ==> self.frames[k].pin > 0,
    {
        for i in 0..4
            invariant
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.frames[k].pin > 0,
        {
            if self.frames[i].pin == 0 {
                return Some(i);
            }
        }
        None
    }

    // MILESTONE (optional: change or delete)
    // Evict frame f: write its page back if it is dirty, then mark the frame invalid.
    fn evict(&mut self, f: usize)
        requires
            old(self).wf(),
            f < 4,
        ensures
            final(self).wf(),
            final(self).logical@ == old(self).logical@,
            !final(self).frames[f as int].valid,
            final(self).frames[f as int].pin == old(self).frames[f as int].pin,
            forall|k: int| 0 <= k < 4 && k != f ==> final(self).frames[k] == old(self).frames[k],
            final(self).disk@ == written_back(old(self).disk@, old(self).frames[f as int]),
    {
        let fr = self.frames[f];
        if fr.valid && fr.dirty {
            self.disk.set(fr.pid as usize, fr.data);
        }
        self.frames.set(f, Frame { valid: false, ..fr });
        proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
    }

    // MILESTONE (optional: change or delete)
    // The miss path: read page pid from disk into the free frame f, clean, with pin 1.
    fn load(&mut self, f: usize, pid: u32)
        requires
            old(self).wf(),
            f < 4,
            pid < 8,
            !old(self).frames[f as int].valid,
            old(self).frames[f as int].pin == 0,
            !resident(old(self).frames@, pid),
        ensures
            final(self).wf(),
            final(self).logical@ == old(self).logical@,
            final(self).frames[f as int].valid,
            final(self).frames[f as int].pid == pid,
            final(self).frames[f as int].pin == 1,
            !final(self).frames[f as int].dirty,
            forall|k: int| 0 <= k < 4 && k != f ==> final(self).frames[k] == old(self).frames[k],
            final(self).disk@ == old(self).disk@,
    {
        let d = self.disk[pid as usize];
        self.frames.set(f, Frame { valid: true, pid, data: d, dirty: false, pin: 1 });
        proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
    }

    /* SKELETON · fetch
      1. Hit: match self.lookup(pid) (MILESTONE). Some(f): store frame f back with pin + 1        R4
         (M165's `Frame { pin: …, ..fr }`), call your residence lemma, return Some(f).
      2. Miss: match self.victim() (MILESTONE). None: every frame is pinned; return None.
      3. Some(f): self.evict(f); self.load(f, pid); (both MILESTONEs), return Some(f).        R6, W1
         Between the calls you know only evict's ensures, so they must give load's requires:
         frame f invalid, its pin still 0, every other frame unchanged. The victim's pin 0 is
         also why the ensures about pinned frames (they keep valid and pid) holds at f. The
         disk clause needs no step: evict writes at most one page, load and a hit write none.
      Milestones.
        lookup, victim: a for loop over the 4 frames, early return, invariants:                   R5
            self.wf()                                    restated (loop isolation)
            forall|k: int| 0 <= k < i ==> …              no frame before i matches
        evict: write back if fr is valid and dirty: disk.set(fr.pid as usize, fr.data);       R3, R4
           store the frame with valid false; then the lemma call.
        load: read disk[pid]; store the clean frame with pin 1; then the lemma call.              R4
        Every store into self.frames breaks wf's f until the lemma call.
      The residence lemma (write it yourself, outside impl Pool; the verifier proves it with an
      empty body, R4): for two 4-frame sequences a and b equal at every index except f,
        (1) every page p that frame f holds in neither a nor b is resident in a exactly when it
            is resident in b, and
        (2) if b[f] is valid, its page is resident in b.
      Checkpoints. Without the lemma call on the hit path: "postcondition not satisfied" at
      final(self).wf() (✘ on f). Without it in evict, or in load: the same, in that milestone.
      With evict's write-back deleted: the same at evict, and "postcondition not satisfied" at its
      disk clause. Without the evict(f) call: "precondition not satisfied" at the load call. With
      dirty: true in load: "postcondition not satisfied" at `!final(self).frames[f as int].dirty`.
      In lookup, without wf in the invariant: "precondition not satisfied" at self.frames[i];
      without the "no frame before i" invariant: "postcondition not satisfied" at
      `r is None ==> !resident(self.frames@, pid)`.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    fn fetch(&mut self, pid: u32) -> (r: Option<usize>)
        requires
            old(self).wf(),
            pid < 8,
            forall|k: int| 0 <= k < 4 ==> old(self).frames[k].pin < 0xFFFF_FFFF,
        ensures
            final(self).wf(),
            final(self).logical@ == old(self).logical@,
            r matches Some(f) ==> f < 4 && final(self).frames[f as int].valid && final(self).frames[f as int].pid == pid
                && final(self).frames[f as int].pin == old(self).frames[f as int].pin + 1,
            r is None ==> !resident(old(self).frames@, pid) && forall|k: int| 0 <= k < 4 ==> old(self).frames[k].pin > 0,
            forall|k: int| 0 <= k < 4 && r != Some(k as usize) ==> final(self).frames[k] == old(self).frames[k],
            forall|k: int|
                0 <= k < 4 && old(self).frames[k].pin > 0
                    ==> final(self).frames[k].valid == old(self).frames[k].valid && final(self).frames[k].pid == old(self).frames[k].pid,
            // A page is dirty only after a write, and only a miss that evicts a dirty page changes the disk.
            r matches Some(f) ==> final(self).frames[f as int].dirty
                == (resident(old(self).frames@, pid) && old(self).frames[f as int].dirty),
            final(self).disk@ == match r {
                Some(f) if !resident(old(self).frames@, pid) => written_back(old(self).disk@, old(self).frames[f as int]),
                _ => old(self).disk@,
            },
    // END SPEC
    {
        match self.lookup(pid) {
            Some(f) => {
                let fr = self.frames[f];
                self.frames.set(f, Frame { pin: fr.pin + 1, ..fr });
                proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
                Some(f)
            },
            None => match self.victim() {
                None => None,
                Some(f) => {
                    self.evict(f);
                    self.load(f, pid);
                    Some(f)
                },
            },
        }
    }

    /* SKELETON · write
      1. Read fr = self.frames[f] and store Frame { data: v, dirty: true, ..fr }.
      2. Update the ghost map: self.logical becomes Ghost of the old map with insert(fr.pid, v).  R2
      3. The residence lemma call. Its part (2) says fr.pid is still resident, so f does not  R4, R1
         ask for logical[fr.pid] == disk[fr.pid]. W2 is these three steps on other objects.
      Checkpoints. Without step 2: "postcondition not satisfied" at final(self).wf() (✘ on d)
      and at the logical clause. Without step 3: "postcondition not satisfied" at
      final(self).wf() (✘ on f).
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    fn write(&mut self, f: usize, v: u64)
        requires
            old(self).wf(),
            f < 4,
            old(self).frames[f as int].valid,
            old(self).frames[f as int].pin > 0,
        ensures
            final(self).wf(),
            final(self).logical@ == old(self).logical@.insert(old(self).frames[f as int].pid, v),
            final(self).disk@ == old(self).disk@,
            forall|k: int| 0 <= k < 4 ==> same_residence(final(self).frames[k], old(self).frames[k]),
            final(self).frames[f as int].data == v,
            final(self).frames[f as int].dirty,
            forall|k: int| 0 <= k < 4 && k != f ==> final(self).frames[k] == old(self).frames[k],
    // END SPEC
    {
        let fr = self.frames[f];
        self.frames.set(f, Frame { data: v, dirty: true, ..fr });
        self.logical = Ghost(self.logical@.insert(fr.pid, v));
        proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
    }

    /* SKELETON · read
      1. Return self.frames[f].data: wf's d says it is logical[pid].                              R2
      Checkpoint. With wf's d deleted: "postcondition not satisfied" at the ensures (and at
      evict's final(self).wf(), as wf's SKELETON says).
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    fn read(&self, f: usize) -> (r: u64)
        requires
            self.wf(),
            f < 4,
            self.frames[f as int].valid,
        ensures
            r == self.logical@[self.frames[f as int].pid],
    // END SPEC
    {
        self.frames[f].data
    }

    /* SKELETON · unpin
      1. Read fr = self.frames[f] and store it with pin - 1 (no underflow: pin > 0 is required).
      2. The residence lemma call.                                                                R4
      Checkpoint. Without step 2: "postcondition not satisfied" at final(self).wf() (✘ on f).
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    // BEGIN SPEC
    fn unpin(&mut self, f: usize)
        requires
            old(self).wf(),
            f < 4,
            old(self).frames[f as int].pin > 0,
        ensures
            final(self).wf(),
            final(self).logical@ == old(self).logical@,
            final(self).frames[f as int].pin == old(self).frames[f as int].pin - 1,
            final(self).frames[f as int].valid == old(self).frames[f as int].valid,
            final(self).frames[f as int].pid == old(self).frames[f as int].pid,
            final(self).frames[f as int].dirty == old(self).frames[f as int].dirty,
            forall|k: int| 0 <= k < 4 && k != f ==> final(self).frames[k] == old(self).frames[k],
            final(self).disk@ == old(self).disk@,
    // END SPEC
    {
        let fr = self.frames[f];
        self.frames.set(f, Frame { pin: fr.pin - 1, ..fr });
        proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
    }
}

// WHY: Vec::set's fact fires only on the NEW vector's entries, but a witness of resident(old, p)
// is an OLD entry. This requires-forall fires on either side, so inside the lemma the witness
// moves across; the ensures then gives every page at once.
proof fn lemma_residence(a: Seq<Frame>, b: Seq<Frame>, f: int)
    requires
        a.len() == 4,
        b.len() == 4,
        0 <= f < 4,
        forall|k: int| 0 <= k < 4 && k != f ==> a[k] == b[k],
    ensures
        forall|p: u32|
            !(a[f].valid && a[f].pid == p) && !(b[f].valid && b[f].pid == p) ==> (resident(a, p) <==> resident(b, p)),
        b[f].valid ==> resident(b, b[f].pid),
{
}

// Given: a client. It verifies from the contracts of new, fetch, read, write and unpin alone.
// BEGIN SPEC
fn client(disk: Vec<u64>)
    requires
        disk.len() == 8,
{
    let ghost d = disk@;
    let mut bp = Pool::new(disk);
    assert(bp.frames[0].pin == 0);
    let r = bp.fetch(3);
    assert(r is Some);
    let f = r.unwrap();
    let a = bp.read(f);
    assert(a == d[3]);
    bp.write(f, 42);
    let b = bp.read(f);
    assert(b == 42);
    bp.unpin(f);
    let r2 = bp.fetch(3);
    assert(r2 is Some);
    let c = bp.read(r2.unwrap());
    assert(c == 42);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with wf (the guide's ok() has the same shape): what must read know about a valid frame,
    and what must a miss know about a page no frame holds (R1)? Every store into self.frames then
    breaks the conjunct about pages no frame holds, until one lemma call carries residence from
    the old frames to the new (R3, R4). fetch is lookup, then victim, evict and load (R5, R6).
H2. wf: 4 frames, 8 pages; for every valid frame k: pid < 8, logical[pid] == data, and data ==
    disk[pid] if clean; two valid frames hold different pages; every page p < 8 that is not
    resident has logical[p] == disk[p]. fetch = lookup, then pin + 1 on a hit; victim, evict and
    load on a miss. The lemma (R4): a, b agree off index f ==> resident agrees for the pages
    frame f holds in neither, and b[f] valid ==> resident(b, b[f].pid). Call it after every
    self.frames.set(f, …), in evict, load, fetch's hit path, write and unpin.
H3. wf body (the last conjunct is the one that needs the lemma):
      &&& self.frames.len() == 4
      &&& self.disk.len() == 8
      &&& forall|k: int| 0 <= k < 4 && (#[trigger] self.frames[k]).valid ==> self.frames[k].pid < 8
      &&& forall|i: int, j: int| 0 <= i < 4 && 0 <= j < 4 && i != j && (#[trigger] self.frames[i]).valid
              && (#[trigger] self.frames[j]).valid ==> self.frames[i].pid != self.frames[j].pid
      &&& forall|k: int| 0 <= k < 4 && (#[trigger] self.frames[k]).valid ==> self.logical@[self.frames[k].pid] == self.frames[k].data
      &&& forall|k: int| 0 <= k < 4 && (#[trigger] self.frames[k]).valid && !self.frames[k].dirty
              ==> self.frames[k].data == self.disk[self.frames[k].pid as int]
      &&& forall|p: u32| p < 8 && !resident(self.frames@, p) ==> #[trigger] self.logical@[p] == self.disk[p as int]
    proof fn lemma_residence(a: Seq<Frame>, b: Seq<Frame>, f: int)
        requires a.len() == 4, b.len() == 4, 0 <= f < 4, forall|k: int| 0 <= k < 4 && k != f ==> a[k] == b[k],
        ensures forall|p: u32| !(a[f].valid && a[f].pid == p) && !(b[f].valid && b[f].pid == p)
                    ==> (resident(a, p) <==> resident(b, p)),
                b[f].valid ==> resident(b, b[f].pid),
    { }
    and after every self.frames.set(f, …): proof { lemma_residence(old(self).frames@, self.frames@, f as int); }
*/
