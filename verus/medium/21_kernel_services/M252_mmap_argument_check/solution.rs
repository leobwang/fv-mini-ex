// M252 | mmap argument validation | 10-15 min | Result with a frozen error order, Option<Errno> precedence spec fn, named flag constants, by (bit_vector) linking a mask round-up to an int ceiling and a mask test, overflow-safe round-up and range check
// GOAL
//   Linux's mmap(addr, len, prot, flags) maps len bytes at or near the address addr; do_mmap
//   first checks the arguments. Implement those checks. prot holds access bits: PROT_READ 1,
//   PROT_WRITE 2, PROT_EXEC 4. flags holds a map type in its low 4 bits (flags & MAP_TYPE,
//   MAP_TYPE = 0xf), which the model accepts only as MAP_SHARED (1) or MAP_PRIVATE (2), and the
//   bit MAP_FIXED (0x10): map exactly at addr. Pages are 4096 bytes, and page_align(len) is len
//   rounded up to whole pages, over int. mmap_errno gives the first error, in this order:
//   len == 0 (EINVAL); a prot bit other than the three (EINVAL); a bad map type (EINVAL);
//   page_align(len) does not fit in u64 (ENOMEM); with MAP_FIXED, addr not a multiple of 4096
//   (EINVAL), or addr + page_align(len) above TASK_SIZE = 0x7fff_ffff_f000, the top of user
//   space (ENOMEM). Return Err(e) for the first error e, and otherwise Ok((addr, alen)) with
//   alen == page_align(len) and alen & 4095 == 0: whole pages in the mask form kernel code
//   tests (offset_in_page). Without MAP_FIXED, addr is only a hint: the model returns it
//   unchanged. This is a named subset of do_mmap's checks in a simplified order. Linux tests
//   the MAP_FIXED range before the alignment and the map type last. It also accepts
//   MAP_SHARED_VALIDATE (3), ignores unknown prot bits (mprotect rejects them), rejects
//   len > TASK_SIZE with ENOMEM even without MAP_FIXED (in get_unmapped_area), picks a free
//   range for a hint, and checks the offset, the file and the map count. Exec arithmetic must
//   not overflow u64.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · mmap_check
  1. One early return per branch of mmap_errno, in its order: if the test holds, return
     Err(that errno). Each return proves only the Err arm, so every test before it must
     already have passed.                                                                   R1
  2. Write the prot and map-type tests with the spec's named constants. The ordinary solver
     treats `&`, `|` and `!` as unknown functions, so only the same text matches.           R2
  3. The ENOMEM round-up test: page_align(len) > u64::MAX holds exactly when len is above
     the largest multiple of 4096 that fits in u64. Compare len with that literal; the
     verifier links it to the int test by itself, and after it len + 4095 cannot overflow.  R4
  4. alen as Linux's PAGE_ALIGN computes it: let up = len + 4095; alen is up with its low 12
     bits cleared (& !4095u64). The ensures states alen in two forms, page_align's `/` and `*`
     and the mask test alen & 4095 == 0. One bit-vector assert states both, with a
     `requires` tying alen to its exec expression. Computing alen with `/` instead still
     needs the assert, for the mask form.                                                   R3
  5. Under MAP_FIXED: the alignment test, then addr + alen <= TASK_SIZE tested without
     computing addr + alen (M250's range check). Return Ok((addr, alen)).                   W1
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`).
  Without the assert of step 4: "postcondition not satisfied" on the ensures' match at two
    exits, `Ok((addr, alen))` and the MAP_FIXED ENOMEM return.
  With only its `/` half: the same, on `alen & 4095 == 0`, at `Ok((addr, alen))`.
  With the assert but without its `requires`: "bitvector assertion not satisfied".
  Without step 3: "possible arithmetic underflow/overflow" on `len + 4095`.
  With `addr + alen > TASK_SIZE` as the range test: "possible arithmetic underflow/overflow" on
    `addr + alen`.
  With step 3's test moved before the map-type test: "postcondition not satisfied" on the
    ensures' match at that ENOMEM return.
  With `prot & !7 != 0` as the prot test: the same at four exits, the prot return, both ENOMEM
    returns and `Ok((addr, alen))`. The output shows the first two, then the note "not all
    errors may have been reported".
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

pub const PROT_READ: u32 = 0x1;
pub const PROT_WRITE: u32 = 0x2;
pub const PROT_EXEC: u32 = 0x4;

pub const MAP_SHARED: u32 = 0x01;
pub const MAP_PRIVATE: u32 = 0x02;
pub const MAP_TYPE: u32 = 0x0f;
pub const MAP_FIXED: u32 = 0x10;

// len rounded up to whole 4096-byte pages, over int (it cannot overflow here).
pub open spec fn page_align(len: u64) -> int {
    ((len + 4095) / 4096) * 4096
}

// The first error, in the order the checks are made. None: the arguments are accepted.
pub open spec fn mmap_errno(addr: u64, len: u64, prot: u32, flags: u32) -> Option<Errno> {
    if len == 0 {
        Some(Errno::EINVAL)
    } else if prot & !(PROT_READ | PROT_WRITE | PROT_EXEC) != 0 {
        Some(Errno::EINVAL)
    } else if flags & MAP_TYPE != MAP_SHARED && flags & MAP_TYPE != MAP_PRIVATE {
        Some(Errno::EINVAL)
    } else if page_align(len) > u64::MAX {
        Some(Errno::ENOMEM)
    } else if flags & MAP_FIXED != 0 && addr % 4096 != 0 {
        Some(Errno::EINVAL)
    } else if flags & MAP_FIXED != 0 && addr + page_align(len) > TASK_SIZE {
        Some(Errno::ENOMEM)
    } else {
        None
    }
}

fn mmap_check(addr: u64, len: u64, prot: u32, flags: u32) -> (r: Result<(u64, u64), Errno>)
    ensures
        match r {
            Err(e) => mmap_errno(addr, len, prot, flags) == Some(e),
            Ok((a, alen)) => mmap_errno(addr, len, prot, flags) is None && a == addr
                && alen == page_align(len) && alen & 4095 == 0
                && (flags & MAP_FIXED != 0 ==> a + alen <= TASK_SIZE),
        },
// END SPEC
{
    if len == 0 {
        return Err(Errno::EINVAL);
    }
    // WHY: the same text as the spec; `prot & !7` would be a different term to the solver
    if prot & !(PROT_READ | PROT_WRITE | PROT_EXEC) != 0 {
        return Err(Errno::EINVAL);
    }
    if flags & MAP_TYPE != MAP_SHARED && flags & MAP_TYPE != MAP_PRIVATE {
        return Err(Errno::EINVAL);
    }
    // WHY: 2^64 - 4096 is the largest multiple of 4096 in u64; above it the round-up overflows
    if len > 0xFFFF_FFFF_FFFF_F000 {
        return Err(Errno::ENOMEM);
    }
    let up = len + 4095;
    let alen = up & !4095u64;  // Linux's PAGE_ALIGN
    // WHY: the ordinary solver knows nothing about `&`; the bit-vector solver sees only `requires`
    assert(alen == up / 4096 * 4096 && alen & 4095 == 0) by (bit_vector)
        requires
            alen == up & !4095u64,
    ;
    if flags & MAP_FIXED != 0 {
        if addr % 4096 != 0 {
            return Err(Errno::EINVAL);
        }
        if alen > TASK_SIZE || addr > TASK_SIZE - alen {
            return Err(Errno::ENOMEM);
        }
    }
    Ok((addr, alen))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Six `if … { return Err(…); }` lines in mmap_errno's order (R1), then compute alen and
    return Ok. W1 is the same shape on shelves.
H2. Copy the prot and map-type tests from the spec text (R2). Guard the round-up with
    len > 0xFFFF_FFFF_FFFF_F000 (R4), then link the mask to both forms of the result with one
    bit-vector assert (R3). The MAP_FIXED range test is M250's `n > T || src > T - n` with alen
    for n.
H3. if len > 0xFFFF_FFFF_FFFF_F000 { return Err(Errno::ENOMEM); }
    let up = len + 4095;
    let alen = up & !4095u64;
    assert(alen == up / 4096 * 4096 && alen & 4095 == 0) by (bit_vector)
        requires alen == up & !4095u64;
    if flags & MAP_FIXED != 0 {
        if addr % 4096 != 0 { return Err(Errno::EINVAL); }
        if alen > TASK_SIZE || addr > TASK_SIZE - alen { return Err(Errno::ENOMEM); }
    }
*/
