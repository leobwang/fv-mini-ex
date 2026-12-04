// H143 | virtqueue driver: driver xor device ownership | 1-2 h | learner-found struct invariant (distinct free list, set-vs-Vec length), Set views via to_set and filter, unique_seq_to_set, lemma_len_subset, choose witness for contains, u16 wrapping indices, validation of adversarial device input, &mut self ops, milestones
// GOAL
//   The driver side of a virtio 1.x split virtqueue (Linux's virtqueue_add_split and
//   virtqueue_get_buf_ctx_split, drivers/virtio/virtio_ring.c) with QSZ = 8 descriptors, the ids
//   0..7. At every moment each descriptor is owned by exactly one side. The driver owns the free
//   ones: free is its stack of free ids and num_free counts them (Linux threads the free list
//   through desc_extra[].next, which is driver-private memory, so the device cannot corrupt it,
//   and keeps vq->vq.num_free). The device owns the ones the driver has published and not yet
//   got back: dev_owned[i] (Linux: desc_state[i].data != NULL).
//   driver_owned() is the set of ids in free, and device_owned() the set of ids i < QSZ with
//   dev_owned[i]. safety(): the two sets are disjoint, together they are {0, ..., QSZ-1}, and
//   num_free is the size of driver_owned(). desc_frame(q, q2): from state q to q2, desc changes
//   only at ids the driver owned in q, so the driver never writes a descriptor the device may
//   be reading.
//   new() starts with every descriptor free. add_buf(addr, len, write) takes a free id h, writes
//   desc[h] (flags VIRTQ_DESC_F_WRITE = 2 when the device is to write into the buffer, else 0),
//   publishes h in avail[slot(avail_idx)], where slot(x) = x % QSZ, and bumps avail_idx, a
//   free-running u16 index that wraps at 2^16. It returns None, changing nothing, when no id is
//   free. get_used(used, used_idx) reads the device's used ring: used[k] is a pair (id, len), and
//   used_idx is the device's index. The device is adversarial, so every entry of used and
//   used_idx are arbitrary. get_used returns Ok(None) when used_idx == last_used (nothing new);
//   Err(Errno::EIO), changing nothing, when the id at used[slot(last_used)] is not device-owned
//   (out of range, or not in flight: Linux's "id %u out of range" and "id %u is not a head!");
//   and otherwise Ok(Some((id, len))), with id back in the free list and last_used bumped.
//   inv() is yours (its body is the hole): every operation requires it and ensures it, and new()
//   establishes it. Set notation: s.to_set() is the set of a Seq's entries; S.contains(x),
//   S.insert(x), S.remove(x), S.len() (the number of elements), S + T (union), S.disjoint(T),
//   S.filter(f) (the elements x with f(x)), Set::<u16>::range(lo, hi) = {lo, ..., hi - 1}, and
//   Set::<u16>::empty() = {}. Seq notation: s.no_duplicates() (no value occurs twice in s),
//   s.last() (its final entry), s.drop_last() (s without that entry), s.push(x) (s with x
//   appended).
//   Named subset: one descriptor per buffer (no NEXT chains, no INDIRECT, no EVENT_IDX, no
//   notifications), and the used length is passed through unchecked. Linux marks the queue
//   broken on a bad id; this model returns EIO and stays usable. Errno is the topic's enum
//   (EIO = 5). Exec arithmetic must not overflow.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W3, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and each function below have a SKELETON: the order in which those entries are
//   used. Work bottom-up: inv and the four milestone lemmas first, then the operations.

use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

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

pub const QSZ: u16 = 8;

pub const VIRTQ_DESC_F_WRITE: u16 = 2;

// One descriptor: a buffer at guest-physical address addr, len bytes long.
#[derive(Clone, Copy)]
pub struct Desc {
    pub addr: u64,
    pub len: u32,
    pub flags: u16,
}

pub struct Virtq {
    pub desc: Vec<Desc>,       // the descriptor table, shared with the device
    pub avail: Vec<u16>,       // the avail ring: ids the driver has published
    pub avail_idx: u16,        // free-running: the next avail slot is slot(avail_idx)
    pub last_used: u16,        // free-running: the next used entry to read is slot(last_used)
    pub free: Vec<u16>,        // driver-private: a stack of the free ids
    pub num_free: u16,         // driver-private: how many ids are free
    pub dev_owned: Vec<bool>,  // driver-private: dev_owned[i] means the device holds id i
}

// The ring slot of a free-running u16 index.
pub open spec fn slot(x: u16) -> int {
    (x % QSZ) as int
}

// The descriptor that add_buf(addr, len, write) writes.
pub open spec fn desc_for(addr: u64, len: u32, write: bool) -> Desc {
    Desc { addr, len, flags: if write { VIRTQ_DESC_F_WRITE } else { 0 } }
}

impl Virtq {
    pub open spec fn driver_owned(&self) -> Set<u16> {
        self.free@.to_set()
    }

    pub open spec fn device_owned(&self) -> Set<u16> {
        Set::<u16>::range(0, QSZ).filter(|i: u16| self.dev_owned@[i as int])
    }

    // Driver xor device: every id has exactly one owner, and num_free counts the driver's.
    pub open spec fn safety(&self) -> bool {
        &&& self.driver_owned().disjoint(self.device_owned())
        &&& self.driver_owned() + self.device_owned() == Set::<u16>::range(0, QSZ)
        &&& self.num_free == self.driver_owned().len()
    }
}

// From q to q2, a descriptor changes only where the driver owned it in q.
pub open spec fn desc_frame(q: Virtq, q2: Virtq) -> bool {
    forall|i: u16| #![trigger q2.desc@[i as int]]
        i < QSZ && q2.desc@[i as int] != q.desc@[i as int] ==> q.driver_owned().contains(i)
}
// END SPEC

/* SKELETON · inv and the milestones
  inv is yours: the facts about the fields that each operation needs and keeps. Start from what
  the code must know (every Vec read or set is in bounds, pop() meets a non-empty list,
  num_free + 1 cannot overflow) and from safety(); then add what each conjunct needs to survive
  add_buf and get_used, reading the ✔/✘ tree of each failing `ensures final(self).inv()`.
  Write one conjunct per line, with a comment naming its role. The solution has seven, in four
  roles (the formulas are yours):
    1. shapes: desc, avail and dev_owned each have QSZ entries;
    2. the free list holds valid ids (below QSZ), each at most once;                    R1, R2
    3. an id below QSZ is in the free list exactly when it is not device-owned: the xor;
    4. num_free is the free list's length.                                                  R5
  The four milestones below are about plain Seqs or one Virtq, so the operations call them on
  self.free@ or *self.
    lemma_distinct_len: one library call turns the length of s into the size of its set (R1); a
      second bounds that size by QSZ, s.to_set() being a subset of Set::<u16>::range(0, QSZ).  R2
    lemma_pop: one direction of the forall needs help, "x in s and x is not the last entry ==>
      x in s.drop_last()": choose x's index in s and assert s.drop_last() at it. The rest of
      the ensures Verus proves alone.                                                     R3, W1
    lemma_push: the same witness for "y in s ==> y in s.push(x)", plus a mention of the new last
      entry for y == x.                                                                       R3
    lemma_safety: lemma_distinct_len on q.free@ (the num_free conjunct), then an =~= assert for
      the union.                                                                              R4
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`), each with every other body
  from a working solution. Verus stops listing errors in a function after the first few ("not
  all errors may have been reported"), so a run can show fewer than you expect.
    inv = true: in lemma_safety "postcondition not satisfied" on `q.safety()`, "precondition not
      satisfied" on its lemma_distinct_len call and "assertion failed" on its =~= assert; in
      add_buf "precondition not satisfied" on the lemma_pop call and on
      `self.dev_owned.set(h as usize, true)`; in get_used the same on the read
      `self.dev_owned[id as usize]` and on the lemma_push call. (new verifies: true is easy.)
    Without the xor (role 3): "postcondition not satisfied" on `q.safety()` and "assertion
      failed" on the =~= assert in lemma_safety, and "precondition not satisfied" on the
      lemma_push call, ✘ `!(tmp%.contains(id))`.
    Without "each at most once" (role 2): "precondition not satisfied" on the four milestone
      calls that need it (lemma_safety's lemma_distinct_len, lemma_pop, lemma_push and get_used's
      lemma_distinct_len), ✘ `tmp%.no_duplicates()`.
    Without "below QSZ" (role 2): "precondition not satisfied" on both lemma_distinct_len calls
      and on add_buf's `self.dev_owned.set` and `self.desc.set`, plus "assertion failed" on the
      =~= assert.
    Without role 4: "postcondition not satisfied" on `q.safety()`,
      ✘ `old(q).num_free == old(q).driver_owned().len()`, and "precondition not satisfied" on the
      lemma_pop call and on `self.free.pop().unwrap()`, ✘ `tmp%.len() > 0`.
    Without one shape (role 1): "precondition not satisfied" on each set or read of that Vec
      (for dev_owned also on add_buf's second lemma_safety call).
    A milestone with an empty body: "postcondition not satisfied" on its ensures (two of them,
      for the first three). lemma_distinct_len without the second call: the same on
      `s.len() <= QSZ` only. lemma_pop or lemma_push without the witness assert: "assertion
      failed" on its assert forall. lemma_push without the mention of the new last entry:
      "postcondition not satisfied" on its forall and on its set equality. lemma_safety without
      lemma_distinct_len: "postcondition not satisfied" on `q.safety()`,
      ✘ `old(q).num_free == old(q).driver_owned().len()`; without the =~= assert: the same error,
      ✘ `old(q).driver_owned().union(old(q).device_owned()) == range_set(0, QSZ())`.
*/
impl Virtq {
    pub closed spec fn inv(&self) -> bool {
        // shapes
        &&& self.desc.len() == QSZ
        &&& self.avail.len() == QSZ
        &&& self.dev_owned.len() == QSZ
        // the free list holds valid ids, each at most once
        &&& self.free@.no_duplicates()
        &&& forall|k: int| 0 <= k < self.free.len() ==> #[trigger] self.free@[k] < QSZ
        // driver xor device, id by id
        &&& forall|i: u16| i < QSZ ==> (self.free@.contains(i) <==> !#[trigger] self.dev_owned@[i as int])
        // the counter mirrors the list
        &&& self.num_free == self.free.len()
    }
}

// MILESTONE (optional: change or delete)
// A free list with distinct ids below QSZ: its set has one element per entry, at most QSZ.
proof fn lemma_distinct_len(s: Seq<u16>)
    requires
        s.no_duplicates(),
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < QSZ,
    ensures
        s.to_set().len() == s.len(),
        s.len() <= QSZ,
{
    s.unique_seq_to_set();
    lemma_len_subset(s.to_set(), Set::<u16>::range(0, QSZ));
}

// MILESTONE (optional: change or delete)
// Popping a distinct list moves exactly its last id out of it.
proof fn lemma_pop(s: Seq<u16>)
    requires
        s.no_duplicates(),
        s.len() > 0,
    ensures
        s.drop_last().no_duplicates(),
        forall|x: u16| #[trigger] s.drop_last().contains(x) <==> s.contains(x) && x != s.last(),
        s.drop_last().to_set() == s.to_set().remove(s.last()),
{
    assert forall|x: u16| s.contains(x) && x != s.last() implies #[trigger] s.drop_last().contains(x) by {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
        // WHY: k < s.len() - 1, since s[k] is not the last entry; this names the witness.
        assert(s.drop_last()[k] == x);
    }
}

// MILESTONE (optional: change or delete)
// Pushing an id that is not in the list (no double free) keeps it distinct.
proof fn lemma_push(s: Seq<u16>, x: u16)
    requires
        s.no_duplicates(),
        !s.contains(x),
    ensures
        s.push(x).no_duplicates(),
        forall|y: u16| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x,
        s.push(x).to_set() == s.to_set().insert(x),
{
    assert forall|y: u16| s.contains(y) implies #[trigger] s.push(x).contains(y) by {
        let k = choose|k: int| 0 <= k < s.len() && s[k] == y;
        assert(s.push(x)[k] == y);
    }
    assert(s.push(x)[s.len() as int] == x);
}

// MILESTONE (optional: change or delete)
// The invariant gives the frozen safety property.
proof fn lemma_safety(q: Virtq)
    requires
        q.inv(),
    ensures
        q.safety(),
{
    lemma_distinct_len(q.free@);
    // WHY: inside safety() the set == is not proved element by element; =~= asks for that.
    assert(q.driver_owned() + q.device_owned() =~= Set::<u16>::range(0, QSZ));
}

/* SKELETON · new
  1. Four empty Vecs, then one loop, for i in 0..QSZ, that pushes a zero descriptor, an avail
     entry 0, the id i onto free and false onto dev_owned (M037's push loop).
  2. Invariants: the four lengths are i; each free entry so far equals its index; no id so far
     is device-owned.
  3. After the loop, build r with num_free = QSZ. Every id below QSZ is in r.free@: an assert
     forall whose by block mentions r.free@ at the id's own index (R3's witness).              R3
  4. lemma_safety(r) in a proof block gives r.safety(). device_owned() == empty needs nothing
     more.                                                                                     R4
  Checkpoints. Without the witness assert: "assertion failed" on the assert forall. Without the
  invariant "each free entry equals its index": "assertion failed" on the witness assert and
  "precondition not satisfied" on lemma_safety(r). Without "no id so far is device-owned":
  "postcondition not satisfied" on `r.inv()` and "precondition not satisfied" on
  lemma_safety(r). Without lemma_safety(r): "postcondition not satisfied" on `r.safety()`.
*/
// BEGIN SPEC
impl Virtq {
    pub fn new() -> (r: Virtq)
        ensures
            r.inv(),
            r.safety(),
            r.device_owned() == Set::<u16>::empty(),
            r.avail_idx == 0,
            r.last_used == 0,
// END SPEC
    {
        let mut desc: Vec<Desc> = Vec::new();
        let mut avail: Vec<u16> = Vec::new();
        let mut free: Vec<u16> = Vec::new();
        let mut dev_owned: Vec<bool> = Vec::new();
        for i in 0..QSZ
            invariant
                desc.len() == i,
                avail.len() == i,
                free.len() == i,
                dev_owned.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] free@[k] == k,
                forall|k: int| 0 <= k < i ==> !#[trigger] dev_owned@[k],
        {
            desc.push(Desc { addr: 0, len: 0, flags: 0 });
            avail.push(0);
            free.push(i);
            dev_owned.push(false);
        }
        let r = Virtq { desc, avail, avail_idx: 0, last_used: 0, free, num_free: QSZ, dev_owned };
        assert forall|i: u16| i < QSZ implies r.free@.contains(i) by {
            assert(r.free@[i as int] == i);
        }
        proof {
            lemma_safety(r);
        }
        r
    }

    /* SKELETON · add_buf
      1. lemma_safety(*self) first, in a proof block. A lemma call on *self speaks about self's
         value at that line, and the None return keeps the old state, where
         final(self).safety() is a goal too.                                               R4
      2. If num_free == 0, return None: inv links the count to the list, so the list is empty
         there, and non-empty after the test.                                              R5
      3. lemma_pop(self.free@) BEFORE the pop, while it still speaks about the whole list. Then
         h = self.free.pop().unwrap() and num_free - 1.                                R5, W1
      4. dev_owned.set(h, true); desc.set(h, …) with flags VIRTQ_DESC_F_WRITE when write, else
         0; avail.set at (avail_idx % QSZ) as usize; avail_idx.wrapping_add(1).             R6
      5. lemma_safety(*self) again, now on the new state; return Some(h).                  R4
      Checkpoints. Without step 1: "postcondition not satisfied" on `final(self).safety()` at
      the None return. Without the early return of step 2: "precondition not satisfied" on the
      lemma_pop call and on `self.free.pop().unwrap()`. Without the lemma_pop call:
      "postcondition not satisfied" on `final(self).inv()` and "precondition not satisfied" on
      step 5's lemma_safety call, ✘ on the xor conjunct. With `self.avail_idx + 1`: "possible
      arithmetic underflow/overflow" on it. Without step 5: "postcondition not satisfied" on
      `final(self).safety()` at the end of the function.
    */
// BEGIN SPEC
    pub fn add_buf(&mut self, addr: u64, len: u32, write: bool) -> (r: Option<u16>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).safety(),
            desc_frame(*old(self), *final(self)),
            match r {
                None => old(self).driver_owned() == Set::<u16>::empty() && *final(self) == *old(self),
                Some(h) => old(self).driver_owned().contains(h)
                    && final(self).driver_owned() == old(self).driver_owned().remove(h)
                    && final(self).device_owned() == old(self).device_owned().insert(h)
                    && final(self).desc@ == old(self).desc@.update(h as int, desc_for(addr, len, write))
                    && final(self).avail@ == old(self).avail@.update(slot(old(self).avail_idx), h)
                    && final(self).avail_idx == (old(self).avail_idx + 1) % 65536
                    && final(self).last_used == old(self).last_used,
            },
// END SPEC
    {
        // WHY: the None return leaves the state as it was, and safety() is ensured there too.
        proof {
            lemma_safety(*self);
        }
        if self.num_free == 0 {
            return None;
        }
        proof {
            lemma_pop(self.free@);
        }
        let h = self.free.pop().unwrap();
        self.num_free = self.num_free - 1;
        self.dev_owned.set(h as usize, true);
        self.desc.set(h as usize, Desc { addr, len, flags: if write { VIRTQ_DESC_F_WRITE } else { 0 } });
        let s = (self.avail_idx % QSZ) as usize;
        self.avail.set(s, h);
        self.avail_idx = self.avail_idx.wrapping_add(1);
        proof {
            lemma_safety(*self);
        }
        Some(h)
    }

    /* SKELETON · get_used
      1. lemma_safety(*self) first: both early returns keep the old state.                    R4
      2. If used_idx == last_used, return Ok(None).
      3. let (id, n) = used[(self.last_used % QSZ) as usize]; the device wrote both, so id is
         arbitrary. Return Err(Errno::EIO) unless id is in range AND device-owned, with the
         range test first, so that dev_owned[id] is read in bounds.                    R7, W3
      4. In a proof block before the push: lemma_push(self.free@, id), whose requires
         !contains(id) is the xor at a device-owned id (this is what rules out a double free),
         and lemma_distinct_len(self.free@): num_free <= QSZ, so num_free + 1 cannot
         overflow.                                                                         W2
      5. Push id onto free, num_free + 1, dev_owned.set(id, false), and
         last_used.wrapping_add(1).                                                        R6
      6. lemma_safety(*self) on the new state; return Ok(Some((id, n))).
      Checkpoints. Without step 1: "postcondition not satisfied" on `final(self).safety()`, once
      at each early return. Without the range test: "precondition not satisfied" on the read
      `self.dev_owned[id as usize]` and on `self.dev_owned.set(id as usize, false)`. With the two
      tests swapped (`!self.dev_owned[id as usize] || id >= QSZ`): "precondition not satisfied"
      on the read. Without the ownership test, so that the device can hand back a free id:
      "precondition not satisfied" on the lemma_push call, ✘ `!(tmp%.contains(id))`. Without
      the lemma_push call: "postcondition not satisfied" on `final(self).inv()` and
      "precondition not satisfied" on step 6's lemma call. Without the lemma_distinct_len call:
      "possible arithmetic underflow/overflow" on `self.num_free + 1`. With
      `self.last_used + 1`: the same error on it. Without step 6: "postcondition not satisfied"
      on `final(self).safety()` at the end of the function.
    */
// BEGIN SPEC
    pub fn get_used(&mut self, used: &Vec<(u16, u32)>, used_idx: u16) -> (r: Result<Option<(u16, u32)>, Errno>)
        requires
            old(self).inv(),
            used.len() == QSZ,
        ensures
            final(self).inv(),
            final(self).safety(),
            desc_frame(*old(self), *final(self)),
            match r {
                Ok(None) => used_idx == old(self).last_used && *final(self) == *old(self),
                Err(e) => e == Errno::EIO && used_idx != old(self).last_used
                    && !old(self).device_owned().contains(used@[slot(old(self).last_used)].0)
                    && *final(self) == *old(self),
                Ok(Some((id, n))) => used_idx != old(self).last_used
                    && (id, n) == used@[slot(old(self).last_used)]
                    && old(self).device_owned().contains(id)
                    && final(self).device_owned() == old(self).device_owned().remove(id)
                    && final(self).driver_owned() == old(self).driver_owned().insert(id)
                    && final(self).desc@ == old(self).desc@
                    && final(self).avail@ == old(self).avail@
                    && final(self).avail_idx == old(self).avail_idx
                    && final(self).last_used == (old(self).last_used + 1) % 65536,
            },
// END SPEC
    {
        proof {
            lemma_safety(*self);
        }
        if used_idx == self.last_used {
            return Ok(None);
        }
        let (id, n) = used[(self.last_used % QSZ) as usize];
        // WHY: the device is adversarial. The range test comes first, so dev_owned[id] is read
        // in bounds; the ownership test is what rules out a double free.
        if id >= QSZ || !self.dev_owned[id as usize] {
            return Err(Errno::EIO);
        }
        proof {
            lemma_push(self.free@, id);
            // WHY: num_free <= QSZ, so num_free + 1 cannot overflow.
            lemma_distinct_len(self.free@);
        }
        self.free.push(id);
        self.num_free = self.num_free + 1;
        self.dev_owned.set(id as usize, false);
        self.last_used = self.last_used.wrapping_add(1);
        proof {
            lemma_safety(*self);
        }
        Ok(Some((id, n)))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. inv needs four roles (shapes, a distinct list of valid ids, the xor, the count),
    and each one is found by a failure: an out-of-bounds set, a lemma whose requires is not met,
    an unwrap of a possibly empty pop (R5). The milestones are library calls (R1, R2), a witness
    inside an assert forall (R3, W1) and an =~= for the union (R4). The operations then call
    them on self.free@ or *self, and test the device's id before using it (R7, W3).
H2. inv: the three lengths are QSZ; free@.no_duplicates(); every free entry is < QSZ; for every
    i < QSZ, free@.contains(i) exactly when !dev_owned[i]; num_free == free.len().
    lemma_distinct_len: s.unique_seq_to_set(), then lemma_len_subset with
    Set::<u16>::range(0, QSZ). lemma_pop/lemma_push: an assert forall over the direction into the
    new list, choosing the index in s. lemma_safety: lemma_distinct_len(q.free@) and the =~=.
    add_buf: lemma_safety(*self); test num_free; lemma_pop; pop, set, set, set, wrapping_add;
    lemma_safety(*self). get_used: lemma_safety(*self); Ok(None) test; read; range then
    ownership test; lemma_push and lemma_distinct_len; push, + 1, set, wrapping_add;
    lemma_safety(*self).
H3. inv: &&& self.desc.len() == QSZ  &&& self.avail.len() == QSZ  &&& self.dev_owned.len() == QSZ
         &&& self.free@.no_duplicates()
         &&& forall|k: int| 0 <= k < self.free.len() ==> #[trigger] self.free@[k] < QSZ
         &&& forall|i: u16| i < QSZ ==> (self.free@.contains(i) <==> !#[trigger] self.dev_owned@[i as int])
         &&& self.num_free == self.free.len()
    lemma_pop: assert forall|x: u16| s.contains(x) && x != s.last()
                   implies #[trigger] s.drop_last().contains(x) by {
                 let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
                 assert(s.drop_last()[k] == x); }
    lemma_push: the same over y with s.push(x)[k], then assert(s.push(x)[s.len() as int] == x);
    lemma_safety: lemma_distinct_len(q.free@);
                  assert(q.driver_owned() + q.device_owned() =~= Set::<u16>::range(0, QSZ));
    new, after the loop: assert forall|i: u16| i < QSZ implies r.free@.contains(i) by {
                             assert(r.free@[i as int] == i); }
    get_used: if id >= QSZ || !self.dev_owned[id as usize] { return Err(Errno::EIO); }
              proof { lemma_push(self.free@, id); lemma_distinct_len(self.free@); }
*/
