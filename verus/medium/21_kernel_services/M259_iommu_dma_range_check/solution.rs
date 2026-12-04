// M259 | IOMMU: DMA reaches only mapped pages | 15-20 min | page number and offset by / and %, bound test before an index, ghost call counter on &mut Ghost<nat>, loop over pages with a per-byte invariant, witness byte for a reject
// GOAL
//   An IOMMU translates the addresses a device uses for DMA (IOVAs) through a table the kernel
//   fills, and blocks every access the table does not allow. Model (named subset: one
//   single-level table instead of the hardware's multi-level page tables; permission bits
//   IOMMU_READ = 1 and IOMMU_WRITE = 2 only, as in include/linux/iommu.h): PAGE = 4096, and table
//   has NPAGES = 16 entries, one per IOVA page, so only IOVAs below NPAGES * PAGE = 65536 can be
//   mapped. Entry p is Some((frame, perms)) when IOVA page p is mapped to physical frame `frame`
//   with permission bits perms, and None when it is unmapped. well_formed(table): 16 entries,
//   every frame < NFRAMES = 32. perm_ok(perms, write): perms has the bit the access needs
//   (IOMMU_WRITE when the device writes memory, IOMMU_READ when it reads). translate_spec(table,
//   a, write) is Some(frame * PAGE + a % PAGE) when 0 <= a, byte a's page p = a / PAGE is
//   < NPAGES, entry p is Some((frame, perms)) and perm_ok(perms, write); otherwise None (a DMA
//   fault). translate is Linux's iommu_iova_to_phys, stricter: it also checks the permission, and
//   it returns None where Linux returns 0. dma_ok(table, iova, len, write) is the check the IOMMU
//   makes on one DMA request of len bytes at [iova, iova + len): true iff len > 0 (a zero-length
//   request is rejected, a frozen policy) and every byte translates. The spec is per byte; the
//   code checks per page. The ghost counter `calls` counts table lookups: each translate adds
//   exactly 1, and dma_ok may add at most NPAGES (one lookup per page, never one per byte).
//   dma_ok reads the table only through translate and never writes calls itself. The device is
//   adversarial: iova, len and write are arbitrary. Exec arithmetic must not overflow.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · translate
  1. Count the lookup first: `*calls = Ghost(calls@ + 1);`, so that every exit, the early
     None included, has added exactly one.                                                    R3
  2. The page number and the offset: page = iova / PAGE (exec `/` by a constant, no overflow).  R1
  3. Return None when page >= NPAGES, before reading table[page as usize]: nothing else bounds
     the page number of an arbitrary iova.                                                     R1
  4. match table[page as usize]: None => None; Some((frame, perms)) => test the permission in
     perm_ok's own form, need = IOMMU_WRITE or IOMMU_READ and `perms & need == need`, then
     Some(frame * PAGE + iova % PAGE). The sum cannot overflow: well_formed bounds
     frame < NFRAMES, and the verifier uses that fact at the entry you just read.               R2
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 1: "postcondition
  not satisfied" on the counter clause, at both exits (the early `return None` and the end of
  the body). Without step 3: "precondition not satisfied" pointing into std_specs/vec.rs, on
  table[page as usize], with the note "value may be out of range of the target type" on
  `page as usize`, and "possible arithmetic underflow/overflow" on `frame * PAGE` (well_formed
  bounds only entries below NPAGES). With Linux's test `perms & need != 0`: "postcondition not
  satisfied" on the match clause (the ordinary solver does not know `&`, so `!= 0` and
  `== need` are unrelated to it). With `(frame << 12) | (iova & 0xfff)` for the address:
  "postcondition not satisfied" on the match clause (the ordinary solver does not know `<<` or
  `|`).
*/
// BEGIN SPEC
pub const PAGE: u64 = 4096;

pub const NPAGES: u64 = 16;

pub const NFRAMES: u64 = 32;

pub const IOMMU_READ: u8 = 1;

pub const IOMMU_WRITE: u8 = 2;

pub open spec fn perm_ok(perms: u8, write: bool) -> bool {
    if write {
        perms & IOMMU_WRITE == IOMMU_WRITE
    } else {
        perms & IOMMU_READ == IOMMU_READ
    }
}

pub open spec fn well_formed(table: Seq<Option<(u64, u8)>>) -> bool {
    &&& table.len() == NPAGES
    &&& forall|p: int| 0 <= p < NPAGES && (#[trigger] table[p]) is Some ==> (table[p]->0).0 < NFRAMES
}

// Some(pa): byte a translates to physical address pa. None: a DMA to byte a faults.
pub open spec fn translate_spec(table: Seq<Option<(u64, u8)>>, a: int, write: bool) -> Option<int> {
    let p = a / (PAGE as int);
    if 0 <= a && p < NPAGES && p < table.len() {
        match table[p] {
            Some((frame, perms)) => if perm_ok(perms, write) {
                Some(frame * PAGE + a % (PAGE as int))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

// calls: the number of table lookups so far (ghost: it exists only for the proof).
fn translate(table: &Vec<Option<(u64, u8)>>, iova: u64, write: bool, calls: &mut Ghost<nat>) -> (r: Option<u64>)
    requires
        well_formed(table@),
    ensures
        final(calls)@ == old(calls)@ + 1,
        match r {
            Some(pa) => translate_spec(table@, iova as int, write) == Some(pa as int),
            None => translate_spec(table@, iova as int, write) is None,
        },
// END SPEC
{
    // WHY: the ensures counts every call, so the tick comes before the first return.
    *calls = Ghost(calls@ + 1);
    let page = iova / PAGE;
    // WHY: an arbitrary iova has a page number up to 2^52; only this test bounds the index.
    if page >= NPAGES { return None; }
    match table[page as usize] {
        Some((frame, perms)) => {
            let need: u8 = if write { IOMMU_WRITE } else { IOMMU_READ };
            // WHY: perm_ok's own form; Linux's `perms & need != 0` is unrelated to it for the
            // ordinary solver, which does not know `&`.
            if perms & need == need { Some(frame * PAGE + iova % PAGE) } else { None }
        },
        None => None,
    }
}

/* SKELETON · dma_ok
  1. len == 0: return false (the policy). It also makes `iova + len - 1` safe in step 3.       R6
  2. Reject a range that leaves [0, end), end = NPAGES * PAGE, without computing iova + len
     (M250 R1: compare len with end, then iova with end - len). Returning false proves "not
     every byte translates", so first exhibit one byte of the range that does not: the larger
     of iova and end. Assert that it does not translate.                                      R4
  3. The pages the range touches: from iova / PAGE to last = (iova + len - 1) / PAGE.          R6
     One loop: for p in iova / PAGE..last + 1.
  4. Invariants. Inside the loop nothing from before it is known (loop isolation, M250 R3), so
     restate: well_formed(table@) (translate's requires), the range bound iova + len <= end
     (so p * PAGE cannot overflow), and last's definition. The counter: one lookup per page
     checked so far, calls@ == old(calls)@ + (p - iova / PAGE).                                R3
     Then the main one:
       every byte of the range below page p translates                                        R5
     (a forall over byte addresses a, not over pages, with the trigger of the ensures).
  5. In the body: call translate(table, p * PAGE, write, calls). When it is None, return false,
     after exhibiting the first byte of the range on page p: the larger of iova and p * PAGE,
     as a `let ghost` int. Assert that it does not translate.                                  R4
  6. After the loop, every page up to last was checked: return true.                          R5
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 1: "possible
  arithmetic underflow/overflow" on `iova + len - 1`, and "postcondition not satisfied" at the
  final `true`. Without the step 2 assert: "postcondition not satisfied" at that `return false`.
  With `iova + len > end` as the test: "possible arithmetic underflow/overflow" on `iova + len`.
  With last = (iova + len) / PAGE (in the let and the invariant): "postcondition not satisfied"
  twice at the `return false` in the loop, on the counter clause and on the `r <==>` clause.
  Without the restated well_formed: "precondition not satisfied" on the translate call.
  Without the restated range bound: "possible arithmetic underflow/overflow" on `p * PAGE`, and
  "postcondition not satisfied" on the counter clause at the `return false` in the loop.
  Without last's definition: that overflow, and "postcondition not satisfied" on the `r <==>`
  clause at the `return false` in the loop. Without the counter invariant: "postcondition not
  satisfied" on the counter clause, at the loop's `return false` and at the final `true`.
  Without the R5 invariant: "postcondition not satisfied" at the final `true`. Without the
  step 5 assert, or with p * PAGE alone as the byte: "postcondition not satisfied" at the
  `return false` in the loop. With iova alone as the byte: "assertion failed" on the assert.
  With one translate per byte (a loop over iova..iova + len): "postcondition not satisfied" on
  the counter clause, at the loop's `return false` and at the final `true`.
*/
// BEGIN SPEC
fn dma_ok(table: &Vec<Option<(u64, u8)>>, iova: u64, len: u64, write: bool, calls: &mut Ghost<nat>) -> (r: bool)
    requires
        well_formed(table@),
    ensures
        final(calls)@ <= old(calls)@ + NPAGES,
        r <==> len > 0 && forall|a: int| iova <= a < iova + len
            ==> (#[trigger] translate_spec(table@, a, write)) is Some,
// END SPEC
{
    if len == 0 { return false; }
    let end: u64 = NPAGES * PAGE;
    if len > end || iova > end - len {
        // WHY: returning false proves a `!forall`; the verifier does not search for the byte.
        assert(translate_spec(table@, if iova > end { iova as int } else { end as int }, write) is None);
        return false;
    }
    let last = (iova + len - 1) / PAGE;
    for p in iova / PAGE..last + 1
        invariant
            well_formed(table@),
            iova + len <= NPAGES * PAGE,
            last == (iova + len - 1) / (PAGE as int),
            calls@ == old(calls)@ + (p - iova / PAGE),
            forall|a: int| iova <= a < p * PAGE ==> (#[trigger] translate_spec(table@, a, write)) is Some,
    {
        if translate(table, p * PAGE, write, calls).is_none() {
            // WHY: p * PAGE lies below iova on the first page; iova lies on an earlier page
            // for every later p. The larger of the two is in the range and on page p.
            let ghost w: int = if iova > p * PAGE { iova as int } else { p * PAGE };
            assert(translate_spec(table@, w, write) is None);
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. translate is R3 + R1 + R2 (W1 in guide.rs, the room timetable). dma_ok checks one page per
    pass (R5), counts one lookup per pass (R3) and, at every `return false`, names a byte of the
    range that does not translate (R4).
H2. translate: tick calls, return None when page >= NPAGES, match table[page as usize], and in
    the Some arm test perms & need == need, then return Some(frame * PAGE + iova % PAGE).
    dma_ok: return false for len == 0 (R6); reject len > end || iova > end - len, naming the
    byte "the larger of iova and end" (R4); then for p in iova / PAGE..last + 1 with
    last = (iova + len - 1) / PAGE (R6), invariant "all bytes from iova up to page p's start
    translate" (R5); at a None from translate(table, p * PAGE, write, calls), the byte is the
    larger of iova and p * PAGE (R4).
H3. translate starts with `*calls = Ghost(calls@ + 1);`.
    dma_ok's loop: invariant well_formed(table@), iova + len <= NPAGES * PAGE,
        last == (iova + len - 1) / (PAGE as int),
        calls@ == old(calls)@ + (p - iova / PAGE),
        forall|a: int| iova <= a < p * PAGE ==> (#[trigger] translate_spec(table@, a, write)) is Some,
    at the None: let ghost w: int = if iova > p * PAGE { iova as int } else { p * PAGE };
        assert(translate_spec(table@, w, write) is None); return false;
*/
