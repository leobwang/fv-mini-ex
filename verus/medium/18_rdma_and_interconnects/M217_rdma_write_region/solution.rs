// M217 | One-sided WRITE stays in its region | 10-15 min | overflow-safe bounds check, enum result with is and <==>, u64 as usize, Vec::set copy loop, frame invariants with old, sequence equality entry by entry
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); here one RDMA WRITE arriving at the responder. Host memory is mem: Vec<u8>,
//   byte addresses from 0. A memory region mr is the byte range [mr.base, mr.base + mr.len) ([a, b)
//   means bytes a to b - 1), with its remote key mr.rkey and mr.remote_write, the
//   IBV_ACCESS_REMOTE_WRITE permission. The packet carries rkey, a start address addr and a
//   nonempty payload (zero-length writes are left out: IBA C9-88 skips the key and address checks
//   for them). rdma_write returns Ok exactly when rkey == mr.rkey, mr.remote_write holds, and
//   [addr, addr + payload.len()) lies inside the region. Then mem is the old mem with those bytes
//   replaced by payload. Otherwise it returns RemoteAccessError (the NAK) and mem is unchanged.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · rdma_write
  1. Check before you write. Let n = payload.len() as u64. Return RemoteAccessError at once if
     the key differs, the permission is off, or [addr, addr + n) is not inside the region. Write
     the range test so no exec + or - can overflow: addr < mr.base first, then n > mr.len, then
     compare addr - mr.base with mr.len - n.                                               R1 R2
  2. Now addr + n <= mr.base + mr.len <= mem.len(), so a = addr as usize is exact.            R3
  3. Copy loop: for i in 0..payload.len(), mem.set(a + i, payload[i]).                         R4
  4. Invariants (the `requires` and the check are not known inside the loop):
       a + payload.len() <= mem.len()          restated: a + i is a valid index              R7
       mem.len() == old(mem).len()             set keeps the length, but the loop forgets it  R5
       the frame: every byte below a, and every byte from a + i on, is its old(mem) value     R6
       the copied part: forall|k: int| 0 <= k < i ==> mem[a + k] == …                         R7
  5. After the loop return Ok. The Ok postcondition is an equation between sequences: the
     verifier compares them entry by entry, so the four invariants are enough (as in W1).
  Checkpoints. Range test written as addr + n > mr.base + mr.len: "possible arithmetic
  underflow/overflow" on addr + n. Without the restated bound: "precondition not satisfied"
  on mem.set and "possible arithmetic underflow/overflow" on a + i. Without the length invariant,
  the frame, or the copied-part invariant: "postcondition not satisfied" on the Ok clause.
*/
// BEGIN SPEC
struct Mr {
    base: u64,
    len: u64,
    rkey: u32,
    remote_write: bool,
}

enum Status {
    Ok,
    RemoteAccessError,
}

fn rdma_write(mem: &mut Vec<u8>, mr: &Mr, rkey: u32, addr: u64, payload: &Vec<u8>) -> (st: Status)
    requires
        mr.base + mr.len <= old(mem).len(),
        payload.len() > 0,
    ensures
        st is Ok <==> (rkey == mr.rkey && mr.remote_write && mr.base <= addr
            && addr + payload.len() <= mr.base + mr.len),
        st is Ok ==> final(mem)@ == old(mem)@.subrange(0, addr as int) + payload@
            + old(mem)@.subrange(addr + payload.len(), old(mem).len() as int),
        st is RemoteAccessError ==> final(mem)@ == old(mem)@,
// END SPEC
{
    let n = payload.len() as u64;
    // WHY: addr + n could overflow u64; each test below is safe given the ones before it.
    if rkey != mr.rkey || !mr.remote_write || addr < mr.base || n > mr.len
        || addr - mr.base > mr.len - n {
        return Status::RemoteAccessError;
    }
    let a = addr as usize;
    for i in 0..payload.len()
        invariant
            a + payload.len() <= mem.len(),
            mem.len() == old(mem).len(),
            forall|k: int| 0 <= k < a || a + i <= k < mem.len() ==> mem[k] == old(mem)[k],
            forall|k: int| 0 <= k < i ==> mem[a + k] == payload[k],
    {
        mem.set(a + i, payload[i]);
    }
    Status::Ok
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Check first, write second: test the key, the permission and the range without overflow
    (R1, as in W2) and return the error before touching mem (R2). Then copy payload byte by byte
    with set (R4), at a = addr as usize (R3).
H2. The copy loop needs four invariants: the restated bound a + payload.len() <= mem.len() (R7),
    the length (R5), the frame on both sides of the written part (R6, two-sided as in W1), and
    the copied part with a shifted index (R7). The concatenation then follows entry by entry (W1).
H3. if rkey != mr.rkey || !mr.remote_write || addr < mr.base || n > mr.len
        || addr - mr.base > mr.len - n { return Status::RemoteAccessError; }
    invariant a + payload.len() <= mem.len(), mem.len() == old(mem).len(),
        forall|k: int| 0 <= k < a || a + i <= k < mem.len() ==> mem[k] == old(mem)[k],
        forall|k: int| 0 <= k < i ==> mem[a + k] == payload[k],
*/
