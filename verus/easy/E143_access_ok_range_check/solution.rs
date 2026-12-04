// E143 | access_ok without wraparound | 1-2 min | user-pointer range check, TASK_SIZE const, overflow-safe comparison, && guards a subtraction, bool <==> ensures
// GOAL
//   Before a system call touches user memory, Linux checks the pointer with access_ok(addr, len):
//   the user range [addr, addr + len) must lie in user space [0, TASK_SIZE), where TASK_SIZE =
//   0x0000_7fff_ffff_f000 is x86-64's TASK_SIZE_MAX (2^47 - 4096). Return true exactly when
//   addr + len <= TASK_SIZE as integers (an empty range at addr = TASK_SIZE passes). The user
//   picks addr and len, so the code has no precondition and must not overflow for any u64 pair:
//   in C, addr + len wraps past 2^64 and a huge len passes the check. The copy problems of this
//   topic reuse TASK_SIZE and this check.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · access_ok
  1. TASK_SIZE is a `const`, so the code may test against it and the ensures may name it.      R1
  2. Do not compute addr + len: that exec `+` overflows. Move len to the other side and compare
     addr with TASK_SIZE - len, which means the same as an integer inequality.                  R2
  3. TASK_SIZE - len underflows when len > TASK_SIZE, and nothing rules that out. Test
     len <= TASK_SIZE first and join the two tests with &&: the subtraction is then evaluated,
     and checked, only when the first test holds.                                               R4
  4. The result is that && itself. It must be right in both directions of the <==>: a test
     that is too strict (`<` for `<=`) rejects ranges that fit.                                 R3
  Checkpoints. Writing `addr + len <= TASK_SIZE`: "possible arithmetic underflow/overflow" on
  addr + len. Without the `len <= TASK_SIZE` test, or with it after the subtraction: the same
  error, on TASK_SIZE - len. With `addr.wrapping_add(len) <= TASK_SIZE`, or `<` instead of
  `<=`: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096

fn access_ok(addr: u64, len: u64) -> (r: bool)
    ensures
        r <==> addr as int + len as int <= TASK_SIZE as int,
// END SPEC
{
    len <= TASK_SIZE && addr <= TASK_SIZE - len
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ensures adds as integers; the code adds as u64. Which exec arithmetic can you avoid (R2)?
H2. Rearrange addr + len <= TASK_SIZE into a comparison of addr with TASK_SIZE - len (R2), and
    guard that subtraction with a test on len, joined by && (R4).
H3. len <= TASK_SIZE && addr <= TASK_SIZE - len
*/
