// M288 | Seqlock: accepted reads are published, and why the even check matters | TIME | TAGS
// GOAL
//   …
//
// GUIDE
//   Entries R1–Rn: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs       run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · NAME
  1. …                                                                                        R1
  Checkpoints. Without the R1 step: "…" (measure on the solution; never guess).
*/
// BEGIN SPEC
fn NAME()
// END SPEC
{
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. …
H2. …
H3. …
*/
