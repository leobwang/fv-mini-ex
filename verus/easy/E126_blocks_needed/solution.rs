// E126 | KV blocks for a sequence | 1-2 min | ceiling division, exec + overflow, / and % by a literal
// GOAL
//   vLLM's paged KV cache stores the keys and values of a sequence in blocks of B = 16 tokens.
//   A sequence of len tokens occupies blocks(len) = (len + 15) / 16 blocks: len / 16 rounded up
//   (0 blocks for len = 0, 1 for len = 1..16, 2 for len = 17..32). Return blocks(len) for every
//   u64 len. There is no precondition, so the code must not overflow even at len = u64::MAX.
//
// GUIDE
//   Entries R1–R2 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · blocks_needed
  1. Count the full blocks: q = len / 16. A division by a literal cannot overflow, and the
     verifier knows len == 16 * q + len % 16 with 0 <= len % 16 < 16.                          R2
  2. Round up: the result is q when the remainder len % 16 is 0, and q + 1 otherwise. That
     `+ 1` cannot overflow, since q <= u64::MAX / 16. Do not add 15 to len first: len + 15
     overflows for the 15 largest values of len, and no precondition can rule them out.    R1 W1
  Checkpoints. Writing (len + 15) / 16: "possible arithmetic underflow/overflow" on len + 15.
  Without the round-up (returning q in both cases): "postcondition not satisfied" on
  r == blocks(len as int).
*/
// BEGIN SPEC
spec fn blocks(len: int) -> int {
    (len + 15) / 16
}

fn blocks_needed(len: u64) -> (r: u64)
    ensures
        r == blocks(len as int),
// END SPEC
{
    let q = len / 16;
    if len % 16 == 0 { q } else { q + 1 }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The formula in the spec adds 15 to len first, and in exec code len + 15 overflows near
    u64::MAX (R1). Compute the same number without adding anything to len.
H2. Rounding up is floor division plus one when there is a remainder. The verifier knows
    everything about / and % by the literal 16 (R2), so no proof text is needed (W1).
H3. let q = len / 16;
    if len % 16 == 0 { q } else { q + 1 }
*/
