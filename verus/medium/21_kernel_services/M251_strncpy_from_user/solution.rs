// M251 | strncpy_from_user | 15-20 min | three-way Result outcome, literal pattern arm, address bound from successful reads, #[trigger] on a user-byte term, exists witness at a fault
// GOAL
//   Linux's strncpy_from_user(dst, src, count) copies a NUL-terminated string (NUL = the byte 0)
//   from user memory: it reads the bytes at src, src + 1, ... and stops at the first NUL, after
//   count bytes, or at the first read that faults. Model: the topic's user memory (M250: um.byte(a)
//   is Some(b) for a readable byte b and None for a fault; every address at or past USER_LEN =
//   65536 faults) and its Errno (E144; EFAULT = 14, "bad address"). Ok(s) gives Linux's length:
//   s holds the bytes before the NUL (s[k] is the user byte at src + k, never 0), s.len() <= count,
//   and s.len() < count means the byte at src + s.len() is the NUL. Err(e) means e == EFAULT, some
//   offset k < count faults, and every byte before it is readable and not 0. src and count are
//   arbitrary u64s; exec arithmetic must not overflow. A subset of Linux: dst is not written, and
//   no access_ok test is needed, because addresses at or past TASK_SIZE are also past USER_LEN,
//   so they fault in the model anyway.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · strncpy_from_user
  1. No range check first: let mut out: Vec<u8> = Vec::new(); then one loop: for i in 0..count
     (M250's loop). A bad src shows up as a fault at the first read.
  2. Invariants:
       a bound on src + i, so that `src + i` cannot overflow. There is no requires and no check
         before the loop, so at i == 0 nothing is known about src; but every read that
         succeeded was at an address below USER_LEN. State it so that it holds at i == 0.     R2
       out.len() == i               where the next push lands
       every byte copied so far is the user byte at its address and is not 0: a forall over
         the offsets below i, the copied byte written as the ensures writes it, and its trigger
         chosen so that the EFAULT exit, whose inner forall asks about um.byte(src + j), can
         use it. Verus's own choice is out[k]                                                  R3
  3. In the body: match get_user_u8(um, src + i) with three arms, the literal one first.
       Some(0): the NUL. Return Ok(out) at once; the s.len() < count clause holds there.      R1
       Some(b): b is not 0 here, because the arm above took 0. Push b.                        R1
       None: return Err(Errno::EFAULT). The witness k = i is found by itself (the getter
         mentions um.byte(src + i)); every byte below i comes from the R3 invariant.          R4
  4. After the loop all count bytes were copied and none was a NUL: return Ok(out).
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without the bound of
  step 2: "possible arithmetic underflow/overflow" on `src + i`. With `src + i <= USER_LEN` as
  the bound: "invariant not satisfied before loop" on it. With no #[trigger] mark (Verus's own
  trigger out[k]): "postcondition not satisfied" on the ensures' match, at the None exit
  only. Without `&& out[k] != 0`: "postcondition not satisfied" on the ensures' match at
  all three exits. Without out.len() == i: "invariant not satisfied at end of loop body" on the
  forall, and "postcondition not satisfied" on the ensures' match at the two Ok exits. With the
  Some(b) arm above Some(0): the warning "unreachable pattern" on Some(0), and "invariant not
  satisfied at end of loop body" on the forall.
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096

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

fn strncpy_from_user(um: &UserMem, src: u64, count: u64) -> (r: Result<Vec<u8>, Errno>)
    ensures
        match r {
            Ok(s) => s.len() <= count
                && (forall|k: int| 0 <= k < s.len() ==> um.byte(src + k) == Some(s[k]) && s[k] != 0)
                && (s.len() < count ==> um.byte(src + s.len()) == Some(0u8)),
            Err(e) => e == Errno::EFAULT && exists|k: int| 0 <= k < count
                && #[trigger] um.byte(src + k) is None
                && forall|j: int| 0 <= j < k ==> #[trigger] um.byte(src + j) is Some
                    && um.byte(src + j) != Some(0u8),
        },
// END SPEC
{
    let mut out: Vec<u8> = Vec::new();
    for i in 0..count
        invariant
            // WHY: no check before the loop bounds src; each successful read was below USER_LEN.
            i == 0 || src + i <= USER_LEN,
            out.len() == i,
            // WHY: trigger on the user byte; the EFAULT clause asks about um.byte(src + j).
            forall|k: int| 0 <= k < i ==> #[trigger] um.byte(src + k) == Some(out[k]) && out[k] != 0,
    {
        match get_user_u8(um, src + i) {
            Some(0) => return Ok(out),
            Some(b) => out.push(b),
            None => return Err(Errno::EFAULT),
        }
    }
    Ok(out)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read byte by byte as in M250 and stop at the first NUL or the first fault: three exits, two
    of them inside the loop (W1). Match the NUL with a literal arm before the general one (R1).
H2. The overflow bound comes from the reads that succeeded, not from a check: "i is 0, or src + i
    is at most USER_LEN" (R2). The copied-bytes invariant is R3's forall with R1's "not 0" added;
    mark um.byte(src + k) as its trigger, so that the EFAULT exit's inner forall, which asks about
    um.byte(src + j), can use it (R3). The exists of the EFAULT clause then finds its witness i by
    itself (R4).
H3. invariant
        i == 0 || src + i <= USER_LEN,
        out.len() == i,
        forall|k: int| 0 <= k < i ==> #[trigger] um.byte(src + k) == Some(out[k]) && out[k] != 0,
*/
