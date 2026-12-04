// M250 | copy_from_user with faults | 10-15 min | Option from an exec getter, early return in a for loop, overflow-safe range check, restated range bound, tuple result
// GOAL
//   Linux's copy_from_user(um, src, n) copies the n user bytes at [src, src + n) into the kernel
//   and returns (out, left), where left is how many bytes were NOT copied. Model (single CPU, so
//   user memory does not change during the call): user memory um is two Vecs, bytes and mapped,
//   and USER_LEN = 65536. um.byte(a) is Some(b) when address a holds the mapped byte b, and None
//   when reading a faults (a outside [0, USER_LEN), past the end of bytes or mapped, or unmapped).
//   The frozen get_user_u8(um, a) reads one byte; a fault has no side effect. access_ok(src, n)
//   means src + n <= TASK_SIZE = 0x7fff_ffff_f000 (x86-64 TASK_SIZE_MAX). If !access_ok: copy
//   nothing, left == n. Otherwise copy up to the first fault and stop exactly there: out[k] is the
//   byte at src + k, out.len() == n - left, and left > 0 means the byte at src + (n - left)
//   faults. This model is stricter than Linux, which may stop short of the first fault and
//   zero-fills the uncopied tail of the kernel buffer. Exec arithmetic must not overflow u64.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · copy_from_user
  1. Reject a bad range first and return (Vec::new(), n). Test src + n <= TASK_SIZE without
     computing src + n in exec code: compare n with TASK_SIZE, then src with TASK_SIZE - n.     R1
  2. let mut out: Vec<u8> = Vec::new(); then one loop: for i in 0..n (assumed basics).
  3. Invariants. Inside the loop the passed check of step 1 is not known, so restate it (R3):
       src + n <= TASK_SIZE         so `src + i` cannot overflow, and access_ok(src, n) holds  R3
       out.len() == i               where the next push lands
       every byte copied so far is the user byte at its address:
         forall|k: int| 0 <= k < i ==> um.byte(src + k) == Some(out[k])                       R5
  4. In the body: match get_user_u8(um, src + i) (R2). Some(b): push b. None: return the pair
     (out, n - i) at once; the fault clause holds there because that read returned None.      R4
  5. After the loop every byte was copied: return the pair (out, 0).                          R6
  Checkpoints (try each on a copy: `tools/check-file <copy>`). Without the restated bound:
  "possible arithmetic underflow/overflow" on `src + i`, and "postcondition not satisfied" on
  the `!access_ok(src, n)` clause at the early return. Without step 1: "invariant not satisfied
  before loop" on the restated bound. With `src + n > TASK_SIZE` as the test: "possible
  arithmetic underflow/overflow" on `src + n`. Without `out.len() == i`: "invariant not satisfied
  at end of loop body" on the forall, and "postcondition not satisfied" on the length clause and
  on the copied-bytes clause. Without the R5 invariant: "postcondition not satisfied" on the
  copied-bytes clause.
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;

pub const USER_LEN: u64 = 65536;

pub struct UserMem {
    pub bytes: Vec<u8>,
    pub mapped: Vec<bool>,
}

impl UserMem {
    // Some(b): address a holds the mapped byte b. None: reading a faults.
    pub open spec fn byte(&self, a: int) -> Option<u8> {
        if 0 <= a < USER_LEN && a < self.bytes.len() && a < self.mapped.len() && self.mapped[a] {
            Some(self.bytes[a])
        } else {
            None
        }
    }
}

pub fn get_user_u8(um: &UserMem, a: u64) -> (r: Option<u8>)
    ensures
        r == um.byte(a as int),
{
    if a < USER_LEN && (a as usize) < um.bytes.len() && (a as usize) < um.mapped.len()
        && um.mapped[a as usize] {
        Some(um.bytes[a as usize])
    } else {
        None
    }
}

pub open spec fn access_ok(addr: u64, len: u64) -> bool {
    addr + len <= TASK_SIZE
}

fn copy_from_user(um: &UserMem, src: u64, n: u64) -> (r: (Vec<u8>, u64))
    ensures
        !access_ok(src, n) ==> r.0.len() == 0 && r.1 == n,
        access_ok(src, n) ==> r.1 <= n && r.0.len() == n - r.1,
        access_ok(src, n) ==> forall|k: int| 0 <= k < r.0.len() ==> um.byte(src + k) == Some(r.0[k]),
        access_ok(src, n) && r.1 > 0 ==> um.byte(src + (n - r.1)) == None,
// END SPEC
{
    if n > TASK_SIZE || src > TASK_SIZE - n {
        return (Vec::new(), n);
    }
    let mut out: Vec<u8> = Vec::new();
    for i in 0..n
        invariant
            src + n <= TASK_SIZE,  // WHY: the loop forgets the check above; `src + i` needs it
            out.len() == i,
            forall|k: int| 0 <= k < i ==> um.byte(src + k) == Some(out[k]),
    {
        match get_user_u8(um, src + i) {
            Some(b) => out.push(b),
            None => return (out, n - i),
        }
    }
    (out, 0)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Check the range first (R1), then read byte by byte and stop at the first None: W1's early
    return, plus R5's pushes of the values read.
H2. Restate the passed range check in the invariant (R3), keep out.len() == i and "each copied
    byte is Some(out[k]) at src + k" (R5); in the None arm return (out, n - i) (R4, R6).
H3. if n > TASK_SIZE || src > TASK_SIZE - n { return (Vec::new(), n); }
    invariant src + n <= TASK_SIZE, out.len() == i,
        forall|k: int| 0 <= k < i ==> um.byte(src + k) == Some(out[k]),
*/
