// M261 | KVM memslot insertion and gfn -> hva | 15-20 min | overflow-safe validation of an untrusted product, two scans in a frozen error order, table predicate restated for element bounds, &mut Vec push that keeps a pairwise predicate, linear search with an exists result
// GOAL
//   KVM's ioctl KVM_SET_USER_MEMORY_REGION (__kvm_set_memory_region, virt/kvm/kvm_main.c) adds a
//   memslot to a virtual machine: a gfn (guest frame number, a guest physical address / 4096) range
//   [base_gfn, base_gfn + npages) is backed by the hva (host virtual address) range
//   [uaddr, uaddr + npages * 4096) in the user memory of the VMM, the host process that runs the
//   guest. Model (single CPU, 4096-byte pages): slots is the VM's memslot table, with at most
//   MAX_SLOTS = 32 entries, and the caller has checked there is room. The VMM is untrusted, so the
//   fields of new may be any u64. slot_ok(new) is the per-slot check, over int: npages > 0, uaddr
//   a multiple of 4096, uaddr + npages * 4096 <= TASK_SIZE = 0x7fff_ffff_f000 (access_ok on the
//   host range), and base_gfn + npages <= GFN_LIMIT = 2^52 (the guest physical range fits in u64).
//   wf(slots) is the table invariant: every slot passes slot_ok, and no two slots overlap, either
//   in guest frames (gfn_overlap) or in host addresses (hva_overlap). set_err gives the error in
//   this order: !slot_ok(new) is EINVAL (22); else new's frames overlap a slot's is EEXIST (17);
//   else new's host range overlaps a slot's is EPERM (1). set_memslot returns that error and
//   leaves the table unchanged, or else appends new and returns Ok; wf holds after, either way.
//   gfn_to_hva(slots, gfn) returns Some(hva(s, gfn)) = Some(uaddr + (gfn - base_gfn) * 4096) for
//   the slot s that contains gfn, or None when no slot does. The frozen, proved lemma no_alias
//   shows what wf buys: two different guest frames never reach the same host address, so a guest
//   cannot see the same memory twice. A named subset of KVM: no slot ids, flags, address spaces,
//   moves or deletion (npages == 0 deletes a slot in KVM; here it is EINVAL); no
//   KVM_MEM_MAX_NR_PAGES = 2^31 - 1 cap on npages (here only TASK_SIZE bounds it); GFN_LIMIT is
//   inclusive (KVM's wraparound test on guest_phys_addr + memory_size also rejects
//   base_gfn + npages == 2^52); and the EPERM rule is a frozen isolation policy, not KVM behaviour
//   (KVM lets two slots share host memory). Exec arithmetic must not overflow u64.
//   Banned: the loop_isolation attribute, which lets a loop see the facts before it: restating
//   them in each scan is the lesson.
// BANNED: loop_isolation
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · set_memslot
  1. EINVAL first: one `if` whose test holds exactly when !slot_ok(new), with no exec overflow,
     then return Err(Errno::EINVAL). Test npages == 0, then uaddr % 4096 != 0, then the host
     range: bound npages by TASK_SIZE / 4096 before multiplying, and compare uaddr with
     TASK_SIZE - npages * 4096; then the guest range, base_gfn > GFN_LIMIT - npages. That
     subtraction needs no npages > GFN_LIMIT guard: the TASK_SIZE / 4096 test already gave
     npages <= 2^35 < GFN_LIMIT. Join them with `||`: each test is guarded by the ones before. R1
  2. EEXIST next: for i in 0..slots.len(), let s = slots[i], and return Err(Errno::EEXIST) when
     gfn_overlap(s, new) holds (its two comparisons in exec code). Invariants:
       wf(slots@)            restated from `requires`: bounds on the slot read                R2
       slot_ok(new)          restated from step 1: bounds on new's sums                       R2
       forall|k: int| 0 <= k < i ==> !gfn_overlap(slots[k], new)    no overlap so far
     slots is a &mut parameter, but these scans do not change it: no `slots@ == old(slots)@`.
  3. EPERM last: the same scan with hva_overlap, returning Err(Errno::EPERM). Invariants: the
     two restated facts of step 2; step 2's result, "no slot at all overlaps new's frames",
     which this loop forgets (its formula: H3); and "no slot scanned so far overlaps new's host
     range".                                                                                   R3
  4. slots.push(new) and return Ok(()). wf(final(slots)@) needs no step: new passed slot_ok,
     and the two scans showed it overlaps no old slot in either sense.                        R4
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). With `new.uaddr + new.npages
  * 4096 > TASK_SIZE` in place of both host-range tests: "possible arithmetic underflow/overflow"
  on `new.npages * 4096` and on the `+` (keep the TASK_SIZE / 4096 test in front, and only the
  `+` fails). Without the TASK_SIZE / 4096 test: the same message on
  `new.npages * 4096` and on `TASK_SIZE - new.npages * 4096`. With `new.base_gfn + new.npages >
  GFN_LIMIT` as the guest-range test: the same message on that `+`. Without the npages == 0
  test: "invariant not satisfied before loop" on step 2's slot_ok(new). Without step 2's
  wf(slots@): "possible arithmetic underflow/overflow" on `s.base_gfn + s.npages`, and
  "postcondition not satisfied" on the wf clause at `return Err(Errno::EEXIST)`. Without step 2's slot_ok(new): the overflow message on
  `new.base_gfn + new.npages`, and "postcondition not satisfied" on the `r matches Err(e)` clause
  at the EEXIST return. Without step 2's forall: "invariant not satisfied before loop" on step
  3's restated result. Without that restated result: "postcondition not satisfied" on the
  `r matches Err(e)` clause at `return Err(Errno::EPERM)` (tree `e is EEXIST ✘`). Without step
  3's last invariant: "postcondition not satisfied" on the `r is Ok` clause and on the wf clause,
  both at Ok(()).
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096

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

pub const MAX_SLOTS: usize = 32;

pub const GFN_LIMIT: u64 = 0x10_0000_0000_0000;  // 2^52: frame numbers of 64-bit guest addresses

// Guest frames [base_gfn, base_gfn + npages) are backed by host addresses
// [uaddr, uaddr + npages * 4096) of the VMM.
#[derive(Clone, Copy)]
pub struct Slot {
    pub base_gfn: u64,
    pub npages: u64,
    pub uaddr: u64,
}

// The per-slot checks; failing one is EINVAL.
pub open spec fn slot_ok(s: Slot) -> bool {
    &&& s.npages > 0
    &&& s.uaddr % 4096 == 0
    &&& s.uaddr + s.npages * 4096 <= TASK_SIZE
    &&& s.base_gfn + s.npages <= GFN_LIMIT
}

pub open spec fn gfn_overlap(a: Slot, b: Slot) -> bool {
    a.base_gfn < b.base_gfn + b.npages && b.base_gfn < a.base_gfn + a.npages
}

pub open spec fn hva_overlap(a: Slot, b: Slot) -> bool {
    a.uaddr < b.uaddr + b.npages * 4096 && b.uaddr < a.uaddr + a.npages * 4096
}

// The memslot table invariant.
pub open spec fn wf(s: Seq<Slot>) -> bool {
    &&& s.len() <= MAX_SLOTS
    &&& forall|i: int| 0 <= i < s.len() ==> slot_ok(s[i])
    &&& forall|i: int, j: int|
        0 <= i < j < s.len() ==> !gfn_overlap(s[i], s[j]) && !hva_overlap(s[i], s[j])
}

pub open spec fn contains(s: Slot, gfn: int) -> bool {
    s.base_gfn <= gfn < s.base_gfn + s.npages
}

// The host address of guest frame gfn in slot s.
pub open spec fn hva(s: Slot, gfn: int) -> int {
    s.uaddr + (gfn - s.base_gfn) * 4096
}

// The error inserting new must report, or None when it succeeds.
pub open spec fn set_err(s: Seq<Slot>, new: Slot) -> Option<Errno> {
    if !slot_ok(new) {
        Some(Errno::EINVAL)
    } else if exists|i: int| 0 <= i < s.len() && gfn_overlap(s[i], new) {
        Some(Errno::EEXIST)
    } else if exists|i: int| 0 <= i < s.len() && hva_overlap(s[i], new) {
        Some(Errno::EPERM)
    } else {
        None
    }
}

// Isolation (frozen and proved): under wf, two different guest frames have different hvas.
pub proof fn no_alias(s: Seq<Slot>, i: int, j: int, g1: int, g2: int)
    requires
        wf(s),
        0 <= i < s.len(),
        0 <= j < s.len(),
        contains(s[i], g1),
        contains(s[j], g2),
        g1 != g2,
    ensures
        hva(s[i], g1) != hva(s[j], g2),
{
    if i < j {
        assert(!hva_overlap(s[i], s[j]));
    } else if j < i {
        assert(!hva_overlap(s[j], s[i]));
    }
}

fn set_memslot(slots: &mut Vec<Slot>, new: Slot) -> (r: Result<(), Errno>)
    requires
        wf(old(slots)@),
        old(slots).len() < MAX_SLOTS,
    ensures
        r matches Err(e) ==> set_err(old(slots)@, new) == Some(e),
        r is Ok ==> set_err(old(slots)@, new) is None,
        r is Err ==> final(slots)@ == old(slots)@,
        r is Ok ==> final(slots)@ == old(slots)@.push(new),
        wf(final(slots)@),
// END SPEC
{
    // WHY: `npages * 4096` is an overflow goal of its own: bound npages before multiplying.
    // WHY: npages <= TASK_SIZE / 4096 < GFN_LIMIT, so `GFN_LIMIT - npages` is already safe.
    if new.npages == 0 || new.uaddr % 4096 != 0 || new.npages > TASK_SIZE / 4096
        || new.uaddr > TASK_SIZE - new.npages * 4096
        || new.base_gfn > GFN_LIMIT - new.npages {
        return Err(Errno::EINVAL);
    }
    for i in 0..slots.len()
        invariant
            wf(slots@),
            slot_ok(new),
            forall|k: int| 0 <= k < i ==> !gfn_overlap(slots[k], new),
    {
        let s = slots[i];
        if s.base_gfn < new.base_gfn + new.npages && new.base_gfn < s.base_gfn + s.npages {
            return Err(Errno::EEXIST);
        }
    }
    for i in 0..slots.len()
        invariant
            wf(slots@),
            slot_ok(new),
            // WHY: the first scan's result; an EPERM return must rule out EEXIST
            forall|k: int| 0 <= k < slots.len() ==> !gfn_overlap(slots[k], new),
            forall|k: int| 0 <= k < i ==> !hva_overlap(slots[k], new),
    {
        let s = slots[i];
        if s.uaddr < new.uaddr + new.npages * 4096 && new.uaddr < s.uaddr + s.npages * 4096 {
            return Err(Errno::EPERM);
        }
    }
    slots.push(new);
    Ok(())
}

/* SKELETON · gfn_to_hva
  1. One loop: for i in 0..slots.len(). Invariants: wf(slots@), restated from `requires` (R2),
     and "no slot scanned so far contains gfn" (M253 R4's not-found shape; its formula: H3).    W1
  2. In the body: let s = slots[i]. Test s.base_gfn <= gfn first and gfn - s.base_gfn < s.npages
     on the right of `&&`, where the subtraction is safe. If both hold, return
     Some(s.uaddr + (gfn - s.base_gfn) * 4096): the restated wf gives slot_ok(slots[i]), so the
     sum stays below TASK_SIZE. The Some clause's `exists` needs no step: the read of slots[i]
     supplies its witness.                                                                     W1
  3. After the loop no slot contains gfn: return None.
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without the restated wf:
  "possible arithmetic underflow/overflow" on `s.uaddr + (gfn - s.base_gfn) * 4096` and on
  `(gfn - s.base_gfn) * 4096`. Without the not-found invariant: "postcondition not satisfied" on
  the `r is None` clause at None. With the two tests of step 2 swapped: "possible arithmetic
  underflow/overflow" on `gfn - s.base_gfn`.
*/
// BEGIN SPEC
fn gfn_to_hva(slots: &Vec<Slot>, gfn: u64) -> (r: Option<u64>)
    requires
        wf(slots@),
    ensures
        r matches Some(h) ==> exists|i: int|
            0 <= i < slots.len() && contains(slots[i], gfn as int) && h == hva(slots[i], gfn as int),
        r is None ==> forall|i: int| 0 <= i < slots.len() ==> !contains(slots[i], gfn as int),
// END SPEC
{
    for i in 0..slots.len()
        invariant
            wf(slots@),  // WHY: loop isolation drops the requires; it bounds every slot read
            forall|k: int| 0 <= k < i ==> !contains(slots[k], gfn as int),
    {
        let s = slots[i];
        if s.base_gfn <= gfn && gfn - s.base_gfn < s.npages {
            return Some(s.uaddr + (gfn - s.base_gfn) * 4096);
        }
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. set_memslot: one EINVAL test (R1), then two scans in set_err's order, EEXIST then EPERM
    (R3), then push (R4). gfn_to_hva is W1's lookup with memslots for bookings.
H2. Every scan restates wf(slots@) (R2); the set_memslot scans also restate slot_ok(new), so
    the sums on new cannot overflow. The EPERM scan also carries the EEXIST scan's result at
    k < slots.len() (R3). In the EINVAL test, `new.npages > TASK_SIZE / 4096` must come before
    `new.npages * 4096` (R1).
H3. if new.npages == 0 || new.uaddr % 4096 != 0 || new.npages > TASK_SIZE / 4096
        || new.uaddr > TASK_SIZE - new.npages * 4096
        || new.base_gfn > GFN_LIMIT - new.npages { return Err(Errno::EINVAL); }
    (npages <= TASK_SIZE / 4096 < GFN_LIMIT, so GFN_LIMIT - npages needs no guard of its own.)
    EPERM scan: invariant wf(slots@), slot_ok(new),
        forall|k: int| 0 <= k < slots.len() ==> !gfn_overlap(slots[k], new),
        forall|k: int| 0 <= k < i ==> !hva_overlap(slots[k], new),
    gfn_to_hva: invariant wf(slots@), forall|k: int| 0 <= k < i ==> !contains(slots[k], gfn as int),
*/
