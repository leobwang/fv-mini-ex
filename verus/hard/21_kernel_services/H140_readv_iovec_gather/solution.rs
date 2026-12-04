// H140 | readv/writev iovec import and gather | 45-90 min | overflow-safe running sum over untrusted lengths, error precedence through a flag, recursive Seq spec over a Vec of pairs, induction proof fns, flattened-index lemma, nested loops with restated invariants, early exit from an inner loop, Result, milestones
// GOAL
//   readv(fd, iov, iovcnt) and writev take an iovec: an array of segments (base, len), each a user
//   buffer of len bytes at address base. Linux first imports it (import_iovec), then moves the
//   data segment after segment. Here the data moves out of user memory, writev's direction
//   (readv's would write user memory): gather(um, iov) copies the iovec's bytes into one kernel
//   Vec. Model (single CPU, so user memory does not change during the call): UserMem, um.byte(a),
//   get_user_u8, USER_LEN = 65536, TASK_SIZE and access_ok(addr, len) (addr + len <= TASK_SIZE)
//   are the topic's user memory (M250): um.byte(a) is Some(b) when address a holds the mapped
//   byte b and None when reading it faults. Errno is the topic's error enum (E144).
//   total(iov) is the sum of the segment lengths, as an int. flat_addrs(iov) lists every address
//   the iovec names, in order: base, base + 1, ..., base + len - 1 of the first segment, then
//   those of the second, and so on, so flat_addrs(iov)[k] is the address of the k-th byte to
//   copy. iov_error(iov) is the import's verdict, reached before any byte is read: EINVAL when
//   there are more than UIO_MAXIOV = 1024 segments or total(iov) > MAX_RW_COUNT = 0x7fff_f000,
//   otherwise EFAULT when some segment fails access_ok, otherwise None.
//   Err(e) means e is that verdict, or the verdict is None and e == EFAULT because the very first
//   byte faults. Ok(out) means the verdict is None, out[k] is the user byte at flat_addrs(iov)[k],
//   and the copy stopped exactly at the first fault: out.len() < total(iov) means the byte at
//   flat_addrs(iov)[out.len()] faults, and out is empty only when total(iov) == 0. iov holds
//   arbitrary u64 pairs (no requires), and exec arithmetic must not overflow u64.
//   Subset of Linux: Linux gives EINVAL for too many segments or a length that is negative as an
//   ssize_t, and silently truncates a total past MAX_RW_COUNT; the model rejects any total past
//   MAX_RW_COUNT with EINVAL (which covers the negative lengths), and EINVAL wins over EFAULT.
//   Like M250 it is stricter than Linux, which may stop short of the first fault.
//   The milestones are optional.
//
// GUIDE
//   Entries R1–R8 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · gather
  1. Validate before reading any byte: call the check_iov milestone, and on Some(e) return Err(e).
     check_iov first tests the segment count (iov.len() is a usize: cast it to u64); only the code
     after its loop uses that fact, and it still knows it. Then one pass over the segments keeps a running u64 total, tested against
     MAX_RW_COUNT before each addition (an untrusted len can overflow the sum), and a flag set
     when a segment fails access_ok. Do not return EFAULT at that segment: a later one can still
     push the total past MAX_RW_COUNT, and EINVAL wins. Test a segment with M250's inline form
     `len > TASK_SIZE || base > TASK_SIZE - len`, never `base + len > TASK_SIZE`.      R5, R6, R7
  2. let mut out: Vec<u8> = Vec::new(); then an outer loop for i in 0..iov.len(). Invariants,
     by role:
       the validation passed: the loop does not see step 1's check
       out holds as many bytes as the first i segments name
       every byte copied so far is the user byte at its flat address (the ensures' own form)
  3. Body: let (base, len) = iov[i]; then an inner loop for j in 0..len. The inner loop sees only
     its own invariants, so restate the outer roles it needs, and add:                     R8, W1
       i is a segment index, and (base, len) is segment i
       out holds the first i segments' bytes plus j more
  4. Inner body: first call the lemma_flat_index milestone at (i, j): byte j of segment i is the
     flat address at index out.len(). Then match get_user_u8(um, base + j). Some(b): push b.
     None: the copy stops at this byte. Return Err(EFAULT) if out is empty, else Ok(out).
     `base + j` cannot overflow because segment i passed access_ok. That fact comes from the
     restated `iov_error(iov@) is None`: None means no segment fails access_ok, a forall over
     segments triggered on iov@[i].0, and it gives segment i's access_ok only once a term
     iov@[i].0 is in the context. The lemma's ensures supply one: call it before the read (or
     restate base + len <= TASK_SIZE in the inner invariant).                              R4, R7
  5. After the inner loop, call the lemma_flat_push milestone at i, so out's length counts the
     first i + 1 segments. After the outer loop, one =~= assert turns the first iov.len()
     segments into iov@; then return Ok(out).                                              R1, R7
  6. The milestones. lemma_flat_push unfolds both spec fns one segment (R1). lemma_flat_len is
     an induction with one recursive call (R2). lemma_flat_prefix is an induction upward on m
     that also calls lemma_flat_push (R3); no transitivity step for is_prefix_of is needed.
     lemma_flat_index calls lemma_flat_push, lemma_flat_len on the first i segments and
     lemma_flat_prefix, then asserts the address fact on the first i + 1 segments: that index
     term is what is_prefix_of carries over to the whole iovec (R4). check_iov is step 1; it calls lemma_flat_push on every
     pass and lemma_flat_prefix at its EINVAL return inside the loop (R5, R6, R7).            R1–R7
  Checkpoints, each a change to the solution (try them on a copy: `./check -v --scratch <copy>`).
  In gather. Without step 1: "invariant not satisfied before loop" on the outer validation
  invariant. Without that invariant: "invariant not satisfied before loop" on the inner loop's
  copy of it. Without the inner copy: "possible arithmetic underflow/overflow" on `base + j`
  (segment i's access_ok comes from it), and "postcondition not satisfied" at the inner
  `return Ok(out)` (Verus then reports nothing more in that loop). Without i < iov.len(), or
  without "(base, len) is segment i": "precondition not satisfied" at the lemma_flat_index call,
  and the overflow on `base + j`. Without the lemma_flat_index call: "invariant not satisfied at
  end of loop body" on the inner forall, and the overflow on `base + j`. With the call after the
  read: the overflow on `base + j` only. Without the inner length invariant:
  "invariant not satisfied at end of loop body" on the outer length invariant and on the inner
  forall, and "postcondition not satisfied" at both fault returns. Without the lemma_flat_push
  call: "invariant not satisfied at end of loop body" on the outer length invariant. Without
  the out-is-empty test: "postcondition not satisfied" at `return Ok(out)` in the inner loop
  (✘ spec_vec_len(out) > 0). Without the final =~= assert: "postcondition not satisfied" at the
  last Ok(out).
  In check_iov. Without the invariant tot <= MAX_RW_COUNT: "possible arithmetic
  underflow/overflow" on `MAX_RW_COUNT - tot` (✘ 0 <= MAX_RW_COUNT() - tot), and "postcondition
  not satisfied" at the end of the body. With `tot + len > MAX_RW_COUNT` as the test, or
  `base + len > TASK_SIZE`: "possible arithmetic underflow/overflow" on that sum. With
  `return Some(Errno::EFAULT)` in place of the flag: "postcondition not satisfied" at that
  return. Without the lemma_flat_prefix call: "postcondition not satisfied" at the EINVAL return
  in the loop (✘ iov_error(old(iov).view()).0 is EINVAL). Without the segment-count test:
  "postcondition not satisfied" at the last line. With `iov.len() > UIO_MAXIOV`: "mismatched types".
  In lemma_flat_index. Without the assert: "postcondition not satisfied" on the address clause
  (✘ flat_addrs(old(s)).index(total(old(s).subrange(0, old(i))) + old(j)) == old(s).index(old(i)).0 + old(j)).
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

pub const UIO_MAXIOV: u64 = 1024;

pub const MAX_RW_COUNT: u64 = 0x7fff_f000;  // INT_MAX rounded down to a 4096-byte page

// The total length of an iovec: the sum of its segment lengths, as an int (no overflow).
pub open spec fn total(iov: Seq<(u64, u64)>) -> int
    decreases iov.len(),
{
    if iov.len() == 0 { 0 } else { total(iov.drop_last()) + iov.last().1 }
}

// The addresses of segment (base, len): base, base + 1, ..., base + len - 1.
pub open spec fn seg_addrs(seg: (u64, u64)) -> Seq<int> {
    Seq::new(seg.1 as nat, |k: int| seg.0 + k)
}

// Every address the iovec names, segment after segment, in order.
pub open spec fn flat_addrs(iov: Seq<(u64, u64)>) -> Seq<int>
    decreases iov.len(),
{
    if iov.len() == 0 { Seq::empty() } else { flat_addrs(iov.drop_last()) + seg_addrs(iov.last()) }
}

// The error import_iovec reports, in the model's order: EINVAL before EFAULT.
pub open spec fn iov_error(iov: Seq<(u64, u64)>) -> Option<Errno> {
    if iov.len() > UIO_MAXIOV || total(iov) > MAX_RW_COUNT {
        Some(Errno::EINVAL)
    } else if exists|i: int| 0 <= i < iov.len() && !access_ok(#[trigger] iov[i].0, iov[i].1) {
        Some(Errno::EFAULT)
    } else {
        None
    }
}

fn gather(um: &UserMem, iov: &Vec<(u64, u64)>) -> (r: Result<Vec<u8>, Errno>)
    ensures
        match r {
            Err(e) => iov_error(iov@) == Some(e) || (iov_error(iov@) is None && e == Errno::EFAULT
                && total(iov@) > 0 && um.byte(flat_addrs(iov@)[0]) is None),
            Ok(out) => {
                &&& iov_error(iov@) is None
                &&& out.len() <= total(iov@)
                &&& forall|k: int| 0 <= k < out.len() ==> um.byte(flat_addrs(iov@)[k]) == Some(out[k])
                &&& out.len() < total(iov@) ==> um.byte(flat_addrs(iov@)[out.len() as int]) is None
                &&& total(iov@) > 0 ==> out.len() > 0
            },
        },
// END SPEC
{
    match check_iov(iov) {
        Some(e) => { return Err(e); },
        None => {},
    }
    let mut out: Vec<u8> = Vec::new();
    for i in 0..iov.len()
        invariant
            iov_error(iov@) is None,
            out.len() == total(iov@.subrange(0, i as int)),
            forall|k: int| 0 <= k < out.len() ==> um.byte(flat_addrs(iov@)[k]) == Some(out[k]),
    {
        let (base, len) = iov[i];
        for j in 0..len
            invariant
                iov_error(iov@) is None,  // WHY: an inner loop forgets the outer invariants too
                i < iov.len(),
                (base, len) == iov@[i as int],
                out.len() == total(iov@.subrange(0, i as int)) + j,
                forall|k: int| 0 <= k < out.len() ==> um.byte(flat_addrs(iov@)[k]) == Some(out[k]),
        {
            proof { lemma_flat_index(iov@, i as int, j as int); }  // WHY: before the read: its ensures also make `base + j` safe
            match get_user_u8(um, base + j) {
                Some(b) => out.push(b),
                None => {
                    if out.len() == 0 {
                        return Err(Errno::EFAULT);  // WHY: Ok(empty) is wrong when total > 0
                    }
                    return Ok(out);
                },
            }
        }
        proof { lemma_flat_push(iov@, i as int); }
    }
    assert(iov@.subrange(0, iov.len() as int) =~= iov@);
    Ok(out)
}

// MILESTONE (optional: change or delete)
// Unfold total and flat_addrs one segment: the first i + 1 segments are the first i, then segment i.
proof fn lemma_flat_push(s: Seq<(u64, u64)>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        total(s.subrange(0, i + 1)) == total(s.subrange(0, i)) + s[i].1,
        flat_addrs(s.subrange(0, i + 1)) == flat_addrs(s.subrange(0, i)) + seg_addrs(s[i]),
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
}

// MILESTONE (optional: change or delete)
// flat_addrs names one address per byte of the total.
proof fn lemma_flat_len(s: Seq<(u64, u64)>)
    ensures
        flat_addrs(s).len() == total(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_flat_len(s.drop_last());
    }
}

// MILESTONE (optional: change or delete)
// The first m segments' total and addresses are a prefix of the whole iovec's.
proof fn lemma_flat_prefix(s: Seq<(u64, u64)>, m: int)
    requires
        0 <= m <= s.len(),
    ensures
        total(s.subrange(0, m)) <= total(s),
        flat_addrs(s.subrange(0, m)).is_prefix_of(flat_addrs(s)),
    decreases s.len() - m,
{
    if m < s.len() {
        lemma_flat_prefix(s, m + 1);
        lemma_flat_push(s, m);
    } else {
        assert(s.subrange(0, m) =~= s);
    }
}

// MILESTONE (optional: change or delete)
// Byte j of segment i sits at flat index total(first i segments) + j.
proof fn lemma_flat_index(s: Seq<(u64, u64)>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s[i].1,
    ensures
        total(s.subrange(0, i)) + j < total(s),
        flat_addrs(s)[total(s.subrange(0, i)) + j] == s[i].0 + j,
{
    lemma_flat_push(s, i);
    lemma_flat_len(s.subrange(0, i));
    lemma_flat_prefix(s, i + 1);
    assert(flat_addrs(s.subrange(0, i + 1))[total(s.subrange(0, i)) + j] == s[i].0 + j);
}

// MILESTONE (optional: change or delete)
// The import's checks, before any byte is read: exactly iov_error.
fn check_iov(iov: &Vec<(u64, u64)>) -> (r: Option<Errno>)
    ensures
        r == iov_error(iov@),
{
    if iov.len() as u64 > UIO_MAXIOV {
        return Some(Errno::EINVAL);
    }
    let mut tot: u64 = 0;
    let mut bad = false;
    for i in 0..iov.len()
        invariant
            tot == total(iov@.subrange(0, i as int)),
            tot <= MAX_RW_COUNT,
            bad == exists|j: int| 0 <= j < i && !access_ok(#[trigger] iov@[j].0, iov@[j].1),
    {
        let (base, len) = iov[i];
        proof { lemma_flat_push(iov@, i as int); }
        if len > MAX_RW_COUNT - tot {  // WHY: `tot + len` could overflow for an untrusted len
            proof { lemma_flat_prefix(iov@, i + 1); }
            return Some(Errno::EINVAL);
        }
        tot = tot + len;
        if len > TASK_SIZE || base > TASK_SIZE - len {
            bad = true;  // WHY: no early EFAULT; a later segment may still make it EINVAL
        }
    }
    assert(iov@.subrange(0, iov.len() as int) =~= iov@);
    if bad { Some(Errno::EFAULT) } else { None }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two passes: check_iov validates (a capped running sum, R5, and a flag for EFAULT, R6), then
    nested loops copy, segment by segment and byte by byte (R8, W1). The milestones connect the
    loop counters (i, j) to the flat index out.len(): unfold one segment (R1), induction (R2, R3),
    and the index lemma (R4), each called where it is needed (R7).
H2. check_iov's invariant: tot is the total of the first i segments, tot <= MAX_RW_COUNT, and
    bad says whether some earlier segment fails access_ok. The outer copy loop: the verdict is
    None, out.len() is the total of the first i segments, and the ensures' forall over out.
    The inner loop restates those and adds i < iov.len(), (base, len) == iov@[i] and
    out.len() == (total of the first i) + j; call lemma_flat_index before the read.
    lemma_flat_push: one =~= on s.subrange(0, i + 1).drop_last(). lemma_flat_len: recurse on
    s.drop_last(). lemma_flat_prefix: recurse at m + 1; its base case is s.subrange(0, m) =~= s.
H3. check_iov: `if iov.len() as u64 > UIO_MAXIOV { return Some(Errno::EINVAL); }` then
      for i in 0..iov.len() invariant tot == total(iov@.subrange(0, i as int)), tot <= MAX_RW_COUNT,
          bad == exists|j: int| 0 <= j < i && !access_ok(#[trigger] iov@[j].0, iov@[j].1),
      body: `let (base, len) = iov[i]; proof { lemma_flat_push(iov@, i as int); }
      if len > MAX_RW_COUNT - tot { proof { lemma_flat_prefix(iov@, i + 1); } return Some(Errno::EINVAL); }
      tot = tot + len; if len > TASK_SIZE || base > TASK_SIZE - len { bad = true; }`
      after it: `assert(iov@.subrange(0, iov.len() as int) =~= iov@);`
    gather's outer invariant: iov_error(iov@) is None, out.len() == total(iov@.subrange(0, i as int)),
      forall|k: int| 0 <= k < out.len() ==> um.byte(flat_addrs(iov@)[k]) == Some(out[k]),
    the inner loop's extra invariants: i < iov.len(), (base, len) == iov@[i as int],
      out.len() == total(iov@.subrange(0, i as int)) + j,
    inner body: `proof { lemma_flat_index(iov@, i as int, j as int); }` before
      `match get_user_u8(um, base + j)`; after the inner loop `proof { lemma_flat_push(iov@, i as int); }`.
    lemma_flat_index: call lemma_flat_push(s, i), lemma_flat_len(s.subrange(0, i)) and
      lemma_flat_prefix(s, i + 1), then
      assert(flat_addrs(s.subrange(0, i + 1))[total(s.subrange(0, i)) + j] == s[i].0 + j);
*/
