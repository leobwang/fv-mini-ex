// E098 | Bump a PCell through its permission | 2-3 min | vstd::cell::pcell PCell and PointsTo, CellId link, read, write, Tracked &mut permission
// GOAL
//   c: &PCell<u64> is a cell (vstd::cell::pcell: always holds a value) that is only shared-borrowed.
//   Changing it needs its permission p: PointsTo<u64>, a ghost value passed as Tracked(p). Spec
//   code links the two by ids, p.id() == c.id() (both CellIds), and reads the contents as
//   *p.value() (value() returns &u64). old(p) and final(p) are the `&mut` permission at the start
//   and at the return. bump adds 1 to the value in the cell; the permission stays c's.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

/* SKELETON · bump
  1. Read the current value through the permission into a local (R1, R3). The first `requires`
     is the one goal that read adds.
  2. Write the local plus 1 back through the same permission (R2). The second `requires` keeps
     `+ 1` from overflowing (R3). After the write, both `ensures` are write's own facts.
  Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied" on
  `*final(p).value() == *old(p).value() + 1` only; the id clause still holds. Writing first and
  reading afterwards gives the same error: the write forgets the old value.
*/
// BEGIN SPEC
fn bump(c: &PCell<u64>, Tracked(p): Tracked<&mut PointsTo<u64>>)
    requires
        old(p).id() == c.id(),
        *old(p).value() < u64::MAX,
    ensures
        final(p).id() == c.id(),
        *final(p).value() == *old(p).value() + 1,
// END SPEC
{
    let v = c.read(Tracked(p));
    c.write(Tracked(p), v + 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The cell is only shared (&PCell), so every access goes through the permission: read with it
    (R1), write with it (R2).
H2. Read the old value into an exec local first (R3), then write that local plus 1. Both calls
    take the `&mut` permission as `Tracked(p)`; the guide's r3_double (R3) has the same shape.
H3. `let v = c.read(Tracked(p));`, then store `v + 1` with `c.write(Tracked(p), …)`.
*/
