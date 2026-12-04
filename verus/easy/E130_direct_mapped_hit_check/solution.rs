// E130 | Direct-mapped hit check | 1-3 min | direct-mapped cache, set index and tag, Vec index computed from an address, u64 to usize cast, spec fns in ensures
// GOAL
//   A direct-mapped cache with 64 sets of 64-byte lines. A byte address a (a u64) lies in line
//   a / 64; that line can live only in set set_of(a) = (a / 64) % 64, and the address bits above
//   the set index form its tag, tag_of(a) = a / 4096 (4096 = 64 sets * 64 bytes). Set s holds at
//   most one line: valid[s] says whether it holds one, and tags[s] is that line's tag. Return
//   whether a hits: set_of(a) is valid and its tag is tag_of(a). Compute it with / and %.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · is_hit
  1. The set index as a usize. Reduce first, then cast: (a / 64) % 64 is a u64 the verifier
     knows is below 64, so its cast to usize is exact (R2). Name it s.                       R2
  2. Read valid[s] and tags[s]. Each read needs s < len; the `requires` give the lengths and
     step 1 gives the bound (R1).                                                            R1
  3. Return valid[s] && tags[s] == a / 4096. The spec fns set_of and tag_of are plain
     formulas, so the verifier matches them with your expressions by itself.
  Checkpoints. Casting before reducing, (a / 64) as usize % 64: "postcondition not satisfied"
  on the ensures (the index is in range, but the verifier no longer knows it is set_of(a)).
  No reduction at all, (a / 64) as usize: also "precondition not satisfied" at each read.
*/
// BEGIN SPEC
spec fn set_of(a: u64) -> int { (a as int / 64) % 64 }  // the set that line a / 64 maps to
spec fn tag_of(a: u64) -> int { a as int / 4096 }  // the address bits above offset and set

fn is_hit(tags: &Vec<u64>, valid: &Vec<bool>, a: u64) -> (r: bool)
    requires
        tags.len() == 64,
        valid.len() == 64,
    ensures
        r == (valid[set_of(a)] && tags[set_of(a)] == tag_of(a)),
// END SPEC
{
    // WHY: reduce before the cast. usize may be 32 bits, so (a / 64) as usize alone is unknown.
    let s = ((a / 64) % 64) as usize;
    valid[s] && tags[s] == a / 4096
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two lines: compute the set index once as a usize, then return the hit test. The index is a
    narrowing cast (u64 to usize), so the value must be known small before the cast (R2).
H2. Reduce with % 64 on the u64, then cast; the reads valid[s] and tags[s] are then in bounds
    (R1). The tag is a / 4096, compared as a u64.
H3. let s = ((a / 64) % 64) as usize;
    valid[s] && tags[s] == a / 4096
*/
