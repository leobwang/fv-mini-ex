// E139 | A misaligned warp request touches a fifth sector | 2-3 min | GPU global-memory sectors, exists goal with an explicit witness, proof by cases, lemma call, division by a literal
// GOAL
//   Model: CUDA C++ Best Practices Guide, "Coalesced Access to Global Memory", reduced to one rule:
//   a warp's request is served in 32-byte sectors, and byte address x lies in sector(x) = x / 32
//   (no L1/L2 caching, no 128-byte segment rule). A warp is 32 threads (lanes); lane l reads e
//   bytes at base + l * e, so together the lanes read the byte interval [base, base + 32 * e).
//   touches(base, e, s) says some byte of that interval lies in sector s. Prove
//   lemma_sector_touched: every sector s from base / 32 to (base + 32 * e - 1) / 32 is touched
//   (for base >= 0 and 1 <= e <= 16 bytes per lane). Then prove lemma_misaligned_fifth: with 4-byte
//   lanes (e = 4, 128 bytes in all) and base % 128 == 4, one word past a 128-byte boundary, the
//   request touches sector(base) + 4, a fifth sector, where an aligned request touches four.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemmas below have a SKELETON each: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_sector_touched
  1. The goal touches(base, e, s) is an exists: the verifier proves it only once you name a byte
     x of the interval with sector(x) == s, by asserting that fact about x.                    R1
  2. One byte does not work for every s. The first byte of sector s is 32 * s; it is inside the
     interval unless it lies before base, and then base itself is in sector s. So split on
     whether 32 * s <= base, and give each branch its own witness: x = max(base, 32 * s).       R2
  3. Nothing else: the range facts (base <= x < base + 32 * e) and sector(x) == s follow from the
     requires by themselves, because / 32 is division by a literal.
  Checkpoints. With an empty body, or with either branch's assert missing: "postcondition not
  satisfied" on touches(base, e, s).
*/
// BEGIN SPEC
// MODELS: CUDA C++ Best Practices Guide, Coalesced Access to Global Memory: 32-byte sectors.
spec fn sector(x: int) -> int {
    x / 32
}

// MODELS: CUDA C++ Best Practices Guide, Coalesced Access to Global Memory: a warp of 32 threads,
// thread l reading the e bytes at base + l * e, covers [base, base + 32 * e).
spec fn touches(base: int, e: int, s: int) -> bool {
    exists|x: int| base <= x < base + 32 * e && #[trigger] sector(x) == s
}

proof fn lemma_sector_touched(base: int, e: int, s: int)
    requires
        0 <= base,
        1 <= e <= 16,
        base / 32 <= s <= (base + 32 * e - 1) / 32,
    ensures
        touches(base, e, s),
// END SPEC
{
    if 32 * s <= base {
        assert(sector(base) == s);
    } else {
        assert(sector(32 * s) == s);
    }
}

/* SKELETON · lemma_misaligned_fifth
  1. Reuse the first lemma: call it with e = 4 and s = sector(base) + 4. Its ensures is this
     lemma's goal. Its requires become goals here; the last one,
     base / 32 + 4 <= (base + 127) / 32, holds because base % 128 == 4 puts base 4 bytes into
     a sector and base + 127 four sectors further on, 3 bytes into it.                        R3
  Checkpoints. With an empty body: "postcondition not satisfied" on
  touches(base, 4, sector(base) + 4).
*/
// BEGIN SPEC
proof fn lemma_misaligned_fifth(base: int)
    requires
        0 <= base,
        base % 128 == 4,
    ensures
        touches(base, 4, sector(base) + 4),
// END SPEC
{
    lemma_sector_touched(base, 4, sector(base) + 4);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An exists goal needs a witness (R1). Which byte of sector s is surely inside the interval?
    It depends on where sector s starts compared with base (R2).
H2. Split on 32 * s <= base (R2). In one branch base is in sector s, in the other 32 * s is the
    witness. The second lemma is one call of the first (R3).
H3. if 32 * s <= base { assert(sector(base) == s); } else { assert(sector(32 * s) == s); }
    and in lemma_misaligned_fifth: lemma_sector_touched(base, 4, sector(base) + 4);
*/
