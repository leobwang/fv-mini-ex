// E119 | Detect a torn page by sector stamps | 2-3 min | torn-write model, sector stamps, Ghost parameters, proof block case split, =~= extensionality
// GOAL
//   Model (torn-page detection by per-sector stamps; no checksums): a page is 4 sectors, each a
//   pair (stamp: u8, payload: u64). A page is stamped g when all 4 stamps equal g, and a write
//   over a page stamped g writes 4 sectors all stamped g + 1. One sector is written atomically,
//   but a crash in the middle of the page write leaves torn(old, new, mask): sector i holds
//   new[i] where mask[i] is true and old[i] where it is false, for any mask of 4 bools. On
//   restart the reader sees only the page p; old, new, mask and g are ghost (they describe the
//   crash, not data the reader has). Return r == uniform(p), "all 4 stamps equal", and prove
//   r <==> (p is the whole old page or the whole new page). g < 255, so g + 1 fits in a u8.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · is_whole
  1. Compute r in exec code by comparing the 4 stamps p[k].0 with one another, joined by &&.
     The reader cannot compare them with g: g is a Ghost parameter (R1), not a value the code
     can read. Every stamp needs a test (R2).
  2. When r is true, say which page p is, in a `proof { }` block, because the mask is ghost (R4).
     Split on mask[0]. Sector 0's stamp tells where every sector came from: if mask[0], it is
     g + 1, so all 4 stamps are g + 1, which no sector of old has, so every sector is new's.
     Assert that p@ equals new element by element (R3). Otherwise p@ equals old, the same way.
  3. When r is false the verifier needs nothing: a whole page has equal stamps.
  Checkpoints. Without step 2: "postcondition not satisfied" on the second ensures clause.
  With only one branch of step 2: the same error. Without the test on one stamp in step 1:
  "assertion failed" on both asserts of step 2 (r no longer proves all 4 stamps equal).
*/
// BEGIN SPEC
spec fn torn(old: Seq<(u8, u64)>, new: Seq<(u8, u64)>, mask: Seq<bool>) -> Seq<(u8, u64)> {
    Seq::new(4, |i: int| if mask[i] { new[i] } else { old[i] })
}

spec fn stamped(p: Seq<(u8, u64)>, g: int) -> bool {
    p.len() == 4 && forall|i: int| 0 <= i < 4 ==> #[trigger] p[i].0 == g
}

spec fn uniform(p: Seq<(u8, u64)>) -> bool {
    forall|i: int| 0 <= i < 4 ==> #[trigger] p[i].0 == p[0].0
}

fn is_whole(
    p: &Vec<(u8, u64)>,
    Ghost(old): Ghost<Seq<(u8, u64)>>,
    Ghost(new): Ghost<Seq<(u8, u64)>>,
    Ghost(mask): Ghost<Seq<bool>>,
    Ghost(g): Ghost<u8>,
) -> (r: bool)
    requires
        p.len() == 4,
        mask.len() == 4,
        g < 255,
        stamped(old, g as int),
        stamped(new, g + 1),
        p@ == torn(old, new, mask),
    ensures
        r == uniform(p@),
        r <==> (p@ == old || p@ == new),
// END SPEC
{
    let r = p[0].0 == p[1].0 && p[0].0 == p[2].0 && p[0].0 == p[3].0;
    proof {
        if r {
            // WHY: the == sits inside <==> in the ensures, so Verus does not compare the
            // sequences element by element there; =~= asks for that comparison here.
            if mask[0] {
                assert(p@ =~= new);
            } else {
                assert(p@ =~= old);
            }
        }
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The answer is three exec comparisons (R2). The work is the second ensures: Verus does not
    compare p@ with old or new element by element by itself there (R3).
H2. Compare p[0].0 with p[1].0, p[2].0 and p[3].0. Then, in `proof { }` (R4), when r is true,
    case-split on mask[0]: it decides which page sector 0, and so every sector, came from.
H3. let r = p[0].0 == p[1].0 && p[0].0 == p[2].0 && p[0].0 == p[3].0;
    proof { if r { if mask[0] { assert(p@ =~= new); } else { assert(p@ =~= old); } } }
*/
