// M258 | virtio descriptor chain validation | 15-20 min | recursive spec over an index function, bounded loop with loop detection, overflow-safe range check, phase flag with an exists invariant, an assert that names a quantified term
// GOAL
//   Linux's vhost_get_vq_desc (drivers/vhost/vhost.c) walks the descriptor chain that a guest
//   wrote into a virtqueue's descriptor table. Model (virtio 1.x split virtqueue, named subset:
//   flags VIRTQ_DESC_F_NEXT = 1 and VIRTQ_DESC_F_WRITE = 2 only; no INDIRECT, no EVENT_IDX, no
//   packed ring): the table desc has QSZ = 8 entries Desc { addr, len, flags, next }, and head is
//   the table index where the chain starts. The guest is adversarial: head and every field are
//   arbitrary. Guest memory is [0, GMEM), GMEM = 2^30.
//   walk(desc, head, j) is the table index of the j-th descriptor of the chain (walk 0 is head,
//   walk j+1 is the next field of descriptor walk j), and nth_desc(desc, head, j) is that
//   descriptor. A descriptor with WRITE set is device-writable (the device fills it), one without
//   is device-readable. chain_ok(desc, head, k) holds when the chain has exactly k descriptors (the
//   first k - 1 have NEXT, the k-th does not), 1 <= k <= QSZ, every index visited is < QSZ, every
//   buffer [addr, addr + len) lies in [0, GMEM) (over int), and no device-readable descriptor
//   follows a device-writable one (Linux: "Descriptor has out after in"). validate_chain returns
//   Some(k) with chain_ok(desc, head, k), or None when no k works: a bad index, a buffer outside
//   guest memory, a readable after a writable, or no end within QSZ descriptors (a looping chain,
//   Linux's "Loop detected"). A subset of Linux: one flat guest memory instead of memory-region
//   translation, and the chain length instead of filled iovecs, with None for -EINVAL/-EFAULT.
//   Stricter than Linux in one place: Linux's order check counts the iovecs filled so far for
//   writable descriptors, so a zero-length writable descriptor adds none and a readable one may
//   still follow it; here every descriptor with WRITE set, even with len 0, counts as writable.
//   Exec arithmetic must not overflow u64.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · validate_chain
  1. Two variables: idx: u16 = head, the table index of the current descriptor, and
     seen_write = false. One loop: for i in 0..QSZ. It runs at most QSZ times: a chain that
     has not ended after QSZ descriptors loops (loop detection by counting).                  R7
  2. Invariants. Inside the loop the `requires` is not known, so restate it (M037 R3):
       desc.len() == QSZ                         restated from `requires`
       idx == walk(desc@, head, i as nat)        idx follows the chain                        R1
       the valid prefix: each of the first i descriptors of the walk has a table index
         < QSZ, a buffer in guest memory, and NEXT set (one forall over j < i)                R7
       no device-readable after a device-writable so far: chain_ok's order clause
         with k replaced by i                                                                 R6
       seen_write records whether some descriptor so far was device-writable (an exists)      R5
  3. In the body, return None at the first failed check, in this order:
       idx >= QSZ                                (before the table read)
       read d = &desc[idx as usize], then assert that *d is the i-th descriptor of the
         walk, so that chain_ok's quantifiers fire at i                                       R4
       the buffer is outside guest memory, tested so that no addition can overflow           R3
       seen_write, and d is not device-writable (write the WRITE test as is_write does)      R2
     If d has no NEXT (written as has_next does), return Some(i + 1). Otherwise update
     seen_write and set idx = d.next.                                                         R1
  4. After the loop all QSZ descriptors had NEXT: the chain loops. Return None.               R7
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`).
  Without the step 3 assert: "postcondition not satisfied" on the None clause at the
    guest-memory return, and "invariant not satisfied at end of loop body" on the seen_write
    invariant.
  Without step 2's idx == walk(..): "assertion failed" on the step 3 assert, and
    "postcondition not satisfied" on the None clause at the idx >= QSZ return.
  With `d.addr + d.len as u64 > GMEM` alone: "possible arithmetic underflow/overflow" on it.
  Without step 3's idx >= QSZ test: "precondition not satisfied" on the table read, and
    "postcondition not satisfied" on the Some clause at `return Some(i + 1)`.
  Without step 2's restated length: "precondition not satisfied" on the table read.
  Without the valid prefix: "postcondition not satisfied" on the Some clause at
    `return Some(i + 1)`, and on the None clause at the idx >= QSZ return and at the end of
    the function body.
  Without the order invariant: "postcondition not satisfied" on the Some clause at
    `return Some(i + 1)`.
  Without the seen_write invariant: "postcondition not satisfied" on the Some clause at
    `return Some(i + 1)` and on the None clause at the order return.
  With `d.flags & VIRTQ_DESC_F_WRITE == VIRTQ_DESC_F_WRITE` as the WRITE test: "postcondition
    not satisfied" on the None clause at the order return, and "invariant not satisfied at end
    of loop body" on the seen_write invariant.
  With `d.flags % 2 == 0` as the no-NEXT test: "postcondition not satisfied" on the Some clause
    at `return Some(i + 1)`, and "invariant not satisfied at end of loop body" on the valid
    prefix.
  With `Some(QSZ)` after the loop: "postcondition not satisfied" on the Some clause there.
*/
// BEGIN SPEC
pub const QSZ: u16 = 8;

pub const GMEM: u64 = 0x4000_0000;  // guest memory is [0, GMEM): 1 GiB

pub const VIRTQ_DESC_F_NEXT: u16 = 1;

pub const VIRTQ_DESC_F_WRITE: u16 = 2;

pub struct Desc {
    pub addr: u64,
    pub len: u32,
    pub flags: u16,
    pub next: u16,
}

pub open spec fn has_next(d: Desc) -> bool {
    d.flags & VIRTQ_DESC_F_NEXT != 0
}

// device-writable: the device writes into this buffer
pub open spec fn is_write(d: Desc) -> bool {
    d.flags & VIRTQ_DESC_F_WRITE != 0
}

pub open spec fn in_gmem(d: Desc) -> bool {
    d.addr + d.len <= GMEM
}

// the table index of the j-th descriptor of the chain that starts at head
pub open spec fn walk(desc: Seq<Desc>, head: u16, j: nat) -> u16
    decreases j,
{
    if j == 0 {
        head
    } else {
        desc[walk(desc, head, (j - 1) as nat) as int].next
    }
}

pub open spec fn nth_desc(desc: Seq<Desc>, head: u16, j: nat) -> Desc {
    desc[walk(desc, head, j) as int]
}

pub open spec fn chain_ok(desc: Seq<Desc>, head: u16, k: nat) -> bool {
    &&& 1 <= k <= QSZ
    &&& forall|j: nat| j < k ==> walk(desc, head, j) < QSZ
    &&& forall|j: nat| j < k ==> in_gmem(#[trigger] nth_desc(desc, head, j))
    &&& forall|j: nat| j + 1 < k ==> has_next(#[trigger] nth_desc(desc, head, j))
    &&& !has_next(nth_desc(desc, head, (k - 1) as nat))
    &&& forall|j1: nat, j2: nat|
        j1 < j2 < k && is_write(#[trigger] nth_desc(desc, head, j1))
            ==> is_write(#[trigger] nth_desc(desc, head, j2))
}

fn validate_chain(desc: &Vec<Desc>, head: u16) -> (r: Option<u16>)
    requires
        desc.len() == QSZ,
    ensures
        r matches Some(k) ==> chain_ok(desc@, head, k as nat),
        r is None ==> forall|k: nat| !chain_ok(desc@, head, k),
// END SPEC
{
    let mut idx: u16 = head;
    let mut seen_write = false;
    for i in 0..QSZ
        invariant
            desc.len() == QSZ,
            idx == walk(desc@, head, i as nat),
            forall|j: nat| j < i ==> walk(desc@, head, j) < QSZ
                && in_gmem(nth_desc(desc@, head, j)) && has_next(nth_desc(desc@, head, j)),
            forall|j1: nat, j2: nat| j1 < j2 < i && is_write(nth_desc(desc@, head, j1))
                ==> is_write(nth_desc(desc@, head, j2)),
            seen_write <==> exists|j: nat| j < i && is_write(nth_desc(desc@, head, j)),
    {
        if idx >= QSZ {
            return None;
        }
        let d = &desc[idx as usize];
        // WHY: the exec read mentions desc@[idx], not nth_desc(.., i): without this line the
        // quantifiers of chain_ok never fire at i, so the None below cannot be proved
        assert(*d == nth_desc(desc@, head, i as nat));
        if d.addr > GMEM || d.addr + d.len as u64 > GMEM {
            return None;
        }
        let w = d.flags & VIRTQ_DESC_F_WRITE != 0;
        if seen_write && !w {
            return None;
        }
        if d.flags & VIRTQ_DESC_F_NEXT == 0 {
            return Some(i + 1);
        }
        seen_write = seen_write || w;
        idx = d.next;
    }
    None  // WHY: QSZ descriptors, all with NEXT: the chain loops (vhost's "Loop detected")
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Walk the chain with idx and a counter that stops at QSZ (R1, R7), checking each descriptor
    before going on. The order rule needs a flag that remembers a writable one (R5, R6).
H2. Invariants: the restated length, idx == walk(.., i) (R1), the valid prefix (R7), chain_ok's
    order clause for the first i (R6), and seen_write <==> "some j < i is writable" (R5). Right
    after the table read, assert that d is nth_desc(.., i) so chain_ok's foralls fire at i (R4).
    Check the range without adding first (R3), and test flags exactly as the spec does (R2).
H3. invariant desc.len() == QSZ, idx == walk(desc@, head, i as nat),
        forall|j: nat| j < i ==> walk(desc@, head, j) < QSZ
            && in_gmem(nth_desc(desc@, head, j)) && has_next(nth_desc(desc@, head, j)),
        forall|j1: nat, j2: nat| j1 < j2 < i && is_write(nth_desc(desc@, head, j1))
            ==> is_write(nth_desc(desc@, head, j2)),
        seen_write <==> exists|j: nat| j < i && is_write(nth_desc(desc@, head, j)),
    body: if idx >= QSZ { return None; }  let d = &desc[idx as usize];
        assert(*d == nth_desc(desc@, head, i as nat));
        if d.addr > GMEM || d.addr + d.len as u64 > GMEM { return None; }
*/
