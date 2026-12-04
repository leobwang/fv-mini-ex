// M152 | Usable frames from the E820 map | 15-20 min | nested loops, flag <==> exists invariant, exists witness assert, interval containment vs overlap, forall requires restated, overflow bound on f * 4096
// GOAL
//   At boot the firmware gives the kernel the E820 memory map: entries {addr, size, kind}, each
//   the byte range [addr, addr + size). E820 subset: kind 1 is usable RAM, every other kind is
//   reserved. Entries may overlap and come in any order, and addr + size <= 2^52. Frame f is the
//   4 KiB range [f*4096, f*4096 + 4096). Return out with one bool per frame f < nframes
//   (nframes <= 2^40): out[f] is true exactly when usable(map, f), that is, some single kind-1
//   entry covers the whole frame (ram_covers) and no reserved entry shares a byte with it
//   (reserved_overlaps). So a frame cut by an entry's edge is not usable, and reserved wins.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · usable_frames
  An outer loop over the frames, pushing out[f], and inside it an inner loop over the map.
  1. Outer loop: for f in 0..nframes. Invariants: both `requires`, restated (inside a loop
     they are not known), and the entries pushed so far: out.len() == f and every out[g],
     g < f, equals usable(map@, g).                                                     R1 R2 R6
  2. The frame's bytes: lo = f * 4096 and hi = lo + 4096. No overflow, as f < 2^40.           R1
  3. Two flags, both false, then the inner loop: for j in 0..map.len().
       good: some kind-1 entry among the first j covers frame f
       bad:  some reserved entry among the first j overlaps frame f
     Inner invariants: the bound on the entries again (R2), what lo and hi are (R5), and each
     flag <==> an `exists` over the first j entries, in the spec fns' own words (R4).     R2 R4 R5
  4. Body: let e = &map[j]; end = e.addr + e.size. If e is kind 1 and lo..hi lies inside
     addr..end, set good; if e is reserved, size > 0 and the two ranges share a byte, set bad.
     Just before setting a flag, assert the spec fn (ram_covers or reserved_overlaps) at j:
     j is the `exists`'s witness, and the verifier does not find it by itself.              R3
     The two tests are independent: either order works.
  5. After the inner loop push good && !bad. "bad is false" is the negation of bad's `exists`,
     and the verifier turns it into usable's `forall` by itself.
  Checkpoints. Without a witness assert: "invariant not satisfied at end of loop body" on that
  flag's invariant. Without `lo == f * 4096` in the inner invariant: "assertion failed" on both
  witness asserts. Without `hi == lo + 4096` there: "invariant not satisfied at end of loop body"
  on good's invariant and "assertion failed" on `assert(ram_covers(map@, j as int, f as nat));`.
  Without the size > 0 test: "assertion failed" on
  `assert(reserved_overlaps(map@, j as int, f as nat));`. Without the entry bound in the inner
  invariant: "possible arithmetic underflow/overflow" on `e.addr + e.size`; without it in the
  outer one: "invariant not satisfied before loop" on the inner copy. Without the nframes bound:
  "possible arithmetic underflow/overflow" on `f * 4096` (and on `lo + 4096`).
*/
// BEGIN SPEC
// One E820 entry: the bytes [addr, addr + size), of type kind (1 = usable RAM).
pub struct E820Entry {
    pub addr: u64,
    pub size: u64,
    pub kind: u32,
}

// Entry i is usable RAM and covers frame f whole: addr <= f*4096 and f*4096 + 4096 <= addr + size.
spec fn ram_covers(map: Seq<E820Entry>, i: int, f: nat) -> bool {
    &&& map[i].kind == 1
    &&& map[i].addr <= f * 4096
    &&& f * 4096 + 4096 <= map[i].addr + map[i].size
}

// Entry i is reserved and shares at least one byte with frame f (two half-open ranges meet).
spec fn reserved_overlaps(map: Seq<E820Entry>, i: int, f: nat) -> bool {
    &&& map[i].kind != 1
    &&& map[i].size > 0
    &&& map[i].addr < f * 4096 + 4096
    &&& f * 4096 < map[i].addr + map[i].size
}

spec fn usable(map: Seq<E820Entry>, f: nat) -> bool {
    &&& exists|i: int| 0 <= i < map.len() && ram_covers(map, i, f)
    &&& forall|i: int| 0 <= i < map.len() ==> !reserved_overlaps(map, i, f)
}

fn usable_frames(map: &Vec<E820Entry>, nframes: u64) -> (out: Vec<bool>)
    requires
        nframes <= 0x100_0000_0000,
        forall|i: int| #![trigger map[i]] 0 <= i < map.len() ==> map[i].addr + map[i].size <= 0x10_0000_0000_0000,
    ensures
        out.len() == nframes,
        forall|f: int| 0 <= f < nframes ==> out[f] == usable(map@, f as nat),
// END SPEC
{
    let mut out: Vec<bool> = Vec::new();
    for f in 0..nframes
        invariant
            nframes <= 0x100_0000_0000,
            forall|i: int| #![trigger map[i]] 0 <= i < map.len() ==> map[i].addr + map[i].size <= 0x10_0000_0000_0000,
            out.len() == f,
            forall|g: int| 0 <= g < f ==> out[g] == usable(map@, g as nat),
    {
        let lo = f * 4096;
        let hi = lo + 4096;
        let mut good = false;
        let mut bad = false;
        for j in 0..map.len()
            invariant
                forall|i: int| #![trigger map[i]] 0 <= i < map.len() ==> map[i].addr + map[i].size <= 0x10_0000_0000_0000,
                // WHY: lo and hi were computed before this loop; inside it only the invariant is known.
                lo == f * 4096,
                hi == lo + 4096,
                good <==> exists|i: int| 0 <= i < j && ram_covers(map@, i, f as nat),
                bad <==> exists|i: int| 0 <= i < j && reserved_overlaps(map@, i, f as nat),
        {
            let e = &map[j];
            let end = e.addr + e.size;
            if e.kind == 1 && e.addr <= lo && hi <= end {
                // WHY: the exists's only trigger is ram_covers(..); this term is its witness.
                assert(ram_covers(map@, j as int, f as nat));
                good = true;
            }
            // WHY: size > 0, or an empty entry inside the frame would count as an overlap.
            if e.kind != 1 && e.size > 0 && e.addr < hi && lo < end {
                assert(reserved_overlaps(map@, j as int, f as nat));
                bad = true;
            }
        }
        out.push(good && !bad);
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W2's shape (a loop that pushes, a loop inside it) with W1's flag twice: good for ram_covers,
    bad for reserved_overlaps. Copy the spec fns' conditions into exec tests on e, lo, hi, end.
H2. Outer invariants: the two `requires` (R1, R2), out.len() == f and the out[g] forall (R6).
    Inner invariants: the entry bound (R2), lo == f * 4096 and hi == lo + 4096 (R5), and
    good <==> exists|i| 0 <= i < j && ram_covers(map@, i, f as nat), bad likewise (R4). Each
    flag is set right after the assert of its spec fn at j (R3).
H3. if e.kind == 1 && e.addr <= lo && hi <= end {
        assert(ram_covers(map@, j as int, f as nat));
        good = true;
    }
    if e.kind != 1 && e.size > 0 && e.addr < hi && lo < end { … reserved_overlaps … bad = true; }
*/
