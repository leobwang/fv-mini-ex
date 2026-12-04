// M257 | Consuming an adversarial avail ring | 10-15 min | u16 wrapping_sub and wrapping_add, Ghost counter tracked by a u16 index, % slot indexing, exists witness at an early return, Result with a pair payload
// GOAL
//   The device side of a virtio split virtqueue: the queue layout with three separate arrays, a
//   descriptor table, an avail ring (guest to device) and a used ring (device to guest). This is
//   Linux's vhost_get_avail_idx and the head check of vhost_get_vq_desc. The guest driver writes
//   descriptor indices ("heads") into the avail ring, ring: QSZ = 8 u16 entries, and then raises
//   avail_idx, a free-running u16 index that wraps at 2^16. The device has consumed l entries
//   in all: a ghost count that never wraps, of which it keeps the u16 last_avail == l % 65536.
//   The guest is adversarial, so avail_idx and every ring entry are arbitrary. pending(avail_idx, last_avail) = (avail_idx - last_avail)
//   mod 2^16 is how many new entries the guest claims; the k-th of them (k from 0) sits at
//   ring_slot(l, k) = (l + k) % QSZ, and it is a valid head when it is < QSZ. consume returns
//   Err(Errno::EINVAL) exactly when pending > QSZ (Linux: "Invalid available index change") or
//   some new entry is not a valid head (Linux: "Guest says index … is available"). Otherwise it
//   returns Ok((heads, new_last)): the pending heads in order, and the index after them,
//   new_last == (l + pending) % 65536. Named subset: split ring only (no packed ring, the
//   single-array layout), no EVENT_IDX (the feature that asks for a notification only at a
//   chosen index) and no IN_ORDER (the feature that lets the device use descriptors in ring
//   order). Linux takes one head per call, so it has used the heads before a bad one; this
//   model checks the whole batch and takes all of it or nothing. Errno is the topic's enum
//   (EINVAL = 22). Exec arithmetic must not overflow u16.
//
// GUIDE
//   Entries R1–R6 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · consume
  1. Count the new entries with n = avail_idx.wrapping_sub(last_avail), and reject n > QSZ
     with Err(Errno::EINVAL).                                                                  R1
  2. let mut heads: Vec<u16> = Vec::new(); and a running u16 index idx, starting at
     last_avail. Then one loop: for i in 0..n.                                                 R2
  3. Invariants. Inside the loop the requires and step 1 are forgotten, so restate them:
       ring.len() == QSZ                      so the ring read is in bounds
       n == pending(avail_idx, last_avail)    so the early return knows i < pending
       idx is the u16 the device would hold after i more entries: the never-wrapping count
         l + i, reduced mod 2^16 (R4's invariant on this problem's names; H3 has it)           R4
       heads.len() == i                       where the next push lands
       every head taken so far is the ring entry at its slot and is valid:
         forall|k: int| 0 <= k < i ==> heads[k] == ring[ring_slot(l, k)] && heads[k] < QSZ
  4. In the body: h = ring[(idx % QSZ) as usize], the entry at ring_slot(l, i).                R3
     If h >= QSZ: assert the bad entry at k = i, the witness of the ensures' exists, and
     return Err(Errno::EINVAL).                                                                R5
     Otherwise push h and step idx with wrapping_add.                                          R2
  5. After the loop return Ok((heads, idx)): the ensures' Ok arm.                              R6
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). With `avail_idx - last_avail`
  in step 1: "possible arithmetic underflow/overflow" on it. With the non-wrapping test
  `avail_idx < last_avail || avail_idx - last_avail > QSZ`: "postcondition not satisfied" at
  that return (it rejects a legal batch after avail_idx wraps). Without the restated
  `ring.len() == QSZ`: "precondition not satisfied" at the ring read, pointing into
  std_specs/vec.rs. Without `n == pending(…)`: "postcondition not satisfied" at the return
  inside the loop. Without the R4 invariant: "invariant not satisfied at end of loop body" on
  the forall, "assertion failed" on the witness, and "postcondition not satisfied" at the
  final Ok. Without `heads.len() == i`: "invariant not satisfied at end of loop body" on the
  forall, and "postcondition not satisfied" at the final Ok. Without the forall invariant:
  "postcondition not satisfied" at the final Ok. Without the witness assert:
  "postcondition not satisfied" at the return inside the loop. With `idx + 1` for the step:
  "possible arithmetic underflow/overflow" on it.
*/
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

// How many new entries the guest claims: avail_idx - last_avail mod 2^16.
pub open spec fn pending(avail_idx: u16, last_avail: u16) -> int {
    (avail_idx - last_avail) % 65536
}

// The ring slot of the k-th new entry, after l entries consumed in all.
pub open spec fn ring_slot(l: nat, k: int) -> int {
    (l + k) % (QSZ as int)
}

fn consume(ring: &Vec<u16>, avail_idx: u16, last_avail: u16, Ghost(l): Ghost<nat>)
    -> (r: Result<(Vec<u16>, u16), Errno>)
    requires
        ring.len() == QSZ,
        last_avail == l % 65536,
    ensures
        match r {
            Ok((heads, new_last)) => pending(avail_idx, last_avail) <= QSZ
                && heads.len() == pending(avail_idx, last_avail)
                && (forall|k: int| 0 <= k < heads.len() ==> heads[k] == ring[ring_slot(l, k)] && heads[k] < QSZ)
                && new_last == (l + heads.len()) % 65536,
            Err(e) => e == Errno::EINVAL
                && (pending(avail_idx, last_avail) > QSZ
                    || exists|k: int| 0 <= k < pending(avail_idx, last_avail) && ring[ring_slot(l, k)] >= QSZ),
        },
// END SPEC
{
    // WHY: wrapping_sub, not `-`: after avail_idx wraps past 0 it is below last_avail
    let n = avail_idx.wrapping_sub(last_avail);
    if n > QSZ {
        return Err(Errno::EINVAL);
    }
    let mut heads: Vec<u16> = Vec::new();
    let mut idx: u16 = last_avail;
    for i in 0..n
        invariant
            ring.len() == QSZ,
            n == pending(avail_idx, last_avail),  // WHY: the return in the loop needs i < pending
            idx == (l + i) % 65536,
            heads.len() == i,
            forall|k: int| 0 <= k < i ==> heads[k] == ring[ring_slot(l, k)] && heads[k] < QSZ,
    {
        let h = ring[(idx % QSZ) as usize];
        if h >= QSZ {
            // WHY: the read was ring[idx % QSZ]; the exists needs the term ring_slot(l, i)
            assert(ring[ring_slot(l, i as int)] >= QSZ);
            return Err(Errno::EINVAL);
        }
        heads.push(h);
        idx = idx.wrapping_add(1);
    }
    Ok((heads, idx))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is the frame: count with wrapping_sub and reject a large count (R1), walk a running u16
    index that tracks the ghost count (R2, R4), and return a Result with a pair (R6). Inside the
    loop, read the ring at idx % QSZ (R3), push each good head, and stop at the first bad entry
    with its witness asserted (R5).
H2. Invariants: restate ring.len() == QSZ and n == pending(…); link idx to l + i (R2, R4);
    heads.len() == i plus "every head so far is ring[ring_slot(l, k)] and < QSZ". In the bad
    branch, assert the exists body at k = i before returning.
H3. let n = avail_idx.wrapping_sub(last_avail); if n > QSZ { return Err(Errno::EINVAL); }
    invariant ring.len() == QSZ, n == pending(avail_idx, last_avail),
        idx == (l + i) % 65536, heads.len() == i,
        forall|k: int| 0 <= k < i ==> heads[k] == ring[ring_slot(l, k)] && heads[k] < QSZ,
    bad branch: assert(ring[ring_slot(l, i as int)] >= QSZ); return Err(Errno::EINVAL);
*/
