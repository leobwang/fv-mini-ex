// M260 | ELF PT_LOAD header checks | 15-20 min | overflow-safe sums before a page round-up, pairwise order from adjacent checks, previous-value invariant with a first-pass case, Copy struct read from a Vec, flag bits
// GOAL
//   Linux's load_elf_binary (fs/binfmt_elf.c) checks each PT_LOAD header's sizes against TASK_SIZE
//   right after it maps that segment, so a bad later header fails with earlier segments already
//   mapped. This model validates every header before any is mapped. Model (ELF64, named subset:
//   PT_LOAD headers only, with the fields p_offset, p_vaddr, p_filesz, p_memsz and p_flags;
//   PF_X = 1, PF_W = 2, PF_R = 4): a segment copies the file bytes [p_offset, p_offset + p_filesz)
//   to the user addresses [p_vaddr, p_vaddr + p_filesz) and zero-fills the rest of
//   [p_vaddr, p_vaddr + p_memsz) (bss). The file is adversarial: every field is arbitrary. file_len
//   is the file's length in bytes, TASK_SIZE = 0x7fff_ffff_f000 is the top of user space (x86-64
//   TASK_SIZE_MAX with 4-level paging), and pages are 4096 bytes. seg_ok(p, file_len) holds when,
//   over int: 0 < p_memsz, p_filesz <= p_memsz, the file range fits
//   (p_offset + p_filesz <= file_len), the memory range fits in user space
//   (p_vaddr + p_memsz <= TASK_SIZE), p_vaddr and p_offset have the same offset in their page (so
//   the file can be mapped page by page), and the segment is not both writable and executable
//   (W^X). page_start(p) is p_vaddr rounded down to a page and page_end(p) is p_vaddr + p_memsz
//   rounded up. valid(ph, file_len) holds when every segment is seg_ok and the segments are
//   ascending and do not share a page: page_end(ph[i]) <= page_start(ph[j]) for every i < j.
//   validate_phdrs returns true exactly when valid holds. Stricter than Linux, which tests
//   p_filesz <= p_memsz and the TASK_SIZE bound the same way, but does not check the file range (a
//   mapping past the end of the file faults when touched), leaves the page congruence to mmap,
//   accepts an empty segment, does not reject W+X, and does not check that segments are ascending
//   and disjoint (the ELF spec requires ascending p_vaddr). Exec arithmetic must not overflow u64.
//
// GUIDE
//   Entries R1–R6 (one per construct) and worked combination W1. R2–R5 and W1 are experiments
//   (toggle the step, see the error it fixes); R1 and R6 are probes (uncomment, see what is known).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · validate_phdrs
  1. let mut prev_end: u64 = 0, the page-rounded end of the segment checked last. One loop:
     for i in 0..ph.len(), reading the header once with let p = ph[i];                        R1
  2. Invariants (what an earlier pass checked is forgotten unless stated, M037 R3):
       every segment so far is good:
         forall|k: int| 0 <= k < i ==> seg_ok(ph@[k], file_len)
       valid's order clause for the first i segments (b < i in place of b < ph.len()):
         forall|a: int, b: int| 0 <= a < b < i ==> page_end(ph@[a]) <= page_start(ph@[b])    R2
       prev_end is page_end of the segment checked last, and 0 before the first pass:
         one invariant, with a case for i == 0                                                R3
  3. In the body, return false at the first clause of seg_ok that fails, one test per clause.
     Test both sums without adding (M250 R1): p_filesz > file_len, then
     p_offset > file_len - p_filesz; p_memsz > TASK_SIZE, then p_vaddr > TASK_SIZE - p_memsz.
     Write the W^X test as seg_ok writes it, or bridge your own form with a bit_vector
     assert.                                                                                  R4
  4. Return false when the segment's page start is below prev_end (comparing p_vaddr itself
     also works: prev_end is a multiple of 4096). Otherwise set prev_end to the rounded end,
     (p_vaddr + p_memsz + 4095) / 4096 * 4096, which fits only after the TASK_SIZE test.  R5, R6
  5. After the loop return true: the invariants at i = ph.len() are valid.
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without the TASK_SIZE test,
  or with the round-up computed before it: two "possible arithmetic underflow/overflow" errors
  on the round-up line. With `p.p_offset + p.p_filesz > file_len` as the test: "possible
  arithmetic underflow/overflow" on it; without the p_filesz > file_len test before the
  subtraction: the same on `file_len - p.p_filesz`. Without the prev_end invariant:
  "postcondition not satisfied" at the `return false` of the prev_end test, and "invariant not
  satisfied at end of loop body" on the order invariant. With only the i > 0 case of it:
  "postcondition not satisfied" at that `return false`. With prev_end set to the unrounded
  p.p_vaddr + p.p_memsz: "invariant not satisfied at end of loop body" on the prev_end
  invariant. Without the order invariant, or without the seg_ok invariant: "postcondition not
  satisfied" at the final `true`. Without the p_memsz == 0 test (or the congruence test, or the
  W^X test): "invariant not satisfied at end of loop body" on the seg_ok invariant. With
  `p.p_flags & 3 == 3` as the W^X test and no bridge: "postcondition not satisfied" at its
  `return false`, and "invariant not satisfied at end of loop body" on the seg_ok invariant.
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096

pub const PF_X: u32 = 1;

pub const PF_W: u32 = 2;

pub const PF_R: u32 = 4;

#[derive(Clone, Copy)]
pub struct Phdr {
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_flags: u32,
}

pub open spec fn round_down(x: int) -> int {
    x / 4096 * 4096
}

pub open spec fn round_up(x: int) -> int {
    (x + 4095) / 4096 * 4096
}

pub open spec fn page_start(p: Phdr) -> int {
    round_down(p.p_vaddr as int)
}

pub open spec fn page_end(p: Phdr) -> int {
    round_up(p.p_vaddr + p.p_memsz)
}

pub open spec fn seg_ok(p: Phdr, file_len: u64) -> bool {
    &&& 0 < p.p_memsz
    &&& p.p_filesz <= p.p_memsz
    &&& p.p_offset + p.p_filesz <= file_len
    &&& p.p_vaddr + p.p_memsz <= TASK_SIZE
    &&& p.p_vaddr % 4096 == p.p_offset % 4096
    &&& !(p.p_flags & PF_W != 0 && p.p_flags & PF_X != 0)
}

pub open spec fn valid(ph: Seq<Phdr>, file_len: u64) -> bool {
    &&& forall|i: int| 0 <= i < ph.len() ==> seg_ok(#[trigger] ph[i], file_len)
    &&& forall|i: int, j: int|
        0 <= i < j < ph.len() ==> page_end(#[trigger] ph[i]) <= page_start(#[trigger] ph[j])
}

fn validate_phdrs(ph: &Vec<Phdr>, file_len: u64) -> (ok: bool)
    ensures
        ok <==> valid(ph@, file_len),
// END SPEC
{
    let mut prev_end: u64 = 0;
    for i in 0..ph.len()
        invariant
            forall|k: int| 0 <= k < i ==> seg_ok(#[trigger] ph@[k], file_len),
            forall|a: int, b: int|
                0 <= a < b < i ==> page_end(#[trigger] ph@[a]) <= page_start(#[trigger] ph@[b]),
            // WHY: the i == 0 case is part of it: with only `i > 0 ==> …`, prev_end is unknown in
            // the first pass, and `start < prev_end` cannot be shown impossible there
            prev_end == if i == 0 { 0 } else { page_end(ph@[i - 1]) },
    {
        let p = ph[i];
        if p.p_memsz == 0 || p.p_filesz > p.p_memsz {
            return false;
        }
        if p.p_filesz > file_len || p.p_offset > file_len - p.p_filesz {
            return false;
        }
        // WHY: this test comes before the round-up, which would overflow for a huge p_memsz
        if p.p_memsz > TASK_SIZE || p.p_vaddr > TASK_SIZE - p.p_memsz {
            return false;
        }
        if p.p_vaddr % 4096 != p.p_offset % 4096 {
            return false;
        }
        if p.p_flags & PF_W != 0 && p.p_flags & PF_X != 0 {
            return false;
        }
        let start = p.p_vaddr / 4096 * 4096;
        if start < prev_end {
            return false;
        }
        prev_end = (p.p_vaddr + p.p_memsz + 4095) / 4096 * 4096;
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass that checks each segment on its own (seg_ok), then against the one before it,
    remembered in prev_end (R3). The verifier chains the adjacent checks into all pairs (R2).
H2. Invariants: seg_ok for the first i, valid's order clause for the first i (R2), and what
    prev_end is, including before the first pass (R3). Test each sum without adding (M250 R1),
    and round up only after the TASK_SIZE test (R5). Read the header once, let p = ph[i] (R1).
H3. invariant forall|k: int| 0 <= k < i ==> seg_ok(ph@[k], file_len),
        forall|a: int, b: int| 0 <= a < b < i ==> page_end(ph@[a]) <= page_start(ph@[b]),
        prev_end == if i == 0 { 0 } else { page_end(ph@[i - 1]) },
    body: if p.p_memsz > TASK_SIZE || p.p_vaddr > TASK_SIZE - p.p_memsz { return false; }
        … if p.p_vaddr / 4096 * 4096 < prev_end { return false; }
        prev_end = (p.p_vaddr + p.p_memsz + 4095) / 4096 * 4096;
*/
