// E142 | Iceberg refresh goes to the back | 2-3 min | &mut struct and old/final, Vec::remove(0) + push, three-way case split
// GOAL
//   An iceberg order shows only part of its size. Its leaves (shares still open; all quantities
//   are integer shares) are split into displayed (visible in the book, 0 < displayed <= peak)
//   and hidden (the reserve); peak is the display size. queue holds the order ids resting at one
//   price level, front first (time priority), and the iceberg's id is at the front. A fill of
//   q shares, 0 < q <= displayed, arrives:
//     q < displayed               displayed -= q; the order keeps its place.
//     q == displayed, hidden > 0  refresh: displayed = min(peak, hidden), taken from hidden. The
//                                 venue gives a refresh new time priority: the id moves to the back.
//     q == displayed, hidden == 0 the order is done (return true) and leaves the queue.
//   In every case leaves drop by exactly q, and id and peak never change.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · on_fill
  1. Split the three cases with if / else if / else on q < ice.displayed and ice.hidden > 0.
     Each branch is its own return: every ensures clause must hold at the end of each (R3).
  2. Partial fill: lower ice.displayed by q (R1). Do not touch the queue.
  3. Refresh: compute the refill min(peak, hidden) as an exec if, then set displayed to it and
     take it out of hidden (R1). Move the id to the back: remove(0), then push the id (R2, W1).
  4. Done: remove the id from the queue (R2) and set displayed to 0, so leaves drop by q (R3).
  Checkpoints. Without the push in the refresh branch (keeping priority on refresh is the bug
  the spec rules out): "postcondition not satisfied" on the refresh clause. Without
  `ice.displayed = 0;` in the done branch: "postcondition not satisfied" on the leaves clause
  `final(ice).displayed + final(ice).hidden == …`. Taking a full peak out of hidden
  (`ice.hidden - ice.peak`) instead of the refill: "possible arithmetic underflow/overflow".
*/
// BEGIN SPEC
struct Iceberg {
    id: u64,
    displayed: u64,
    hidden: u64,
    peak: u64,
}

spec fn min(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

fn on_fill(ice: &mut Iceberg, queue: &mut Vec<u64>, q: u64) -> (done: bool)
    requires
        0 < old(ice).displayed <= old(ice).peak,
        old(queue).len() > 0,
        old(queue)[0] == old(ice).id,
        0 < q <= old(ice).displayed,
    ensures
        final(ice).id == old(ice).id,
        final(ice).peak == old(ice).peak,
        final(ice).displayed + final(ice).hidden == old(ice).displayed + old(ice).hidden - q,
        q < old(ice).displayed ==> !done && final(ice).displayed == old(ice).displayed - q
            && final(queue)@ == old(queue)@,
        q == old(ice).displayed && old(ice).hidden > 0 ==> !done
            && final(ice).displayed == min(old(ice).peak as int, old(ice).hidden as int)
            && final(queue)@ == old(queue)@.subrange(1, old(queue).len() as int).push(old(ice).id),
        q == old(ice).displayed && old(ice).hidden == 0 ==> done
            && final(queue)@ == old(queue)@.subrange(1, old(queue).len() as int),
        !done ==> 0 < final(ice).displayed <= final(ice).peak,
// END SPEC
{
    if q < ice.displayed {
        ice.displayed = ice.displayed - q;
        false
    } else if ice.hidden > 0 {
        let refill = if ice.hidden < ice.peak { ice.hidden } else { ice.peak };
        ice.displayed = refill;
        ice.hidden = ice.hidden - refill;
        queue.remove(0);
        // WHY: the refreshed order goes to the back; keeping its place would fail the spec.
        queue.push(ice.id);
        false
    } else {
        // WHY: leaves must drop by q, so the displayed part is cleared too.
        ice.displayed = 0;
        queue.remove(0);
        true
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three cases, three branches (R3). Only two of them touch the queue, and both start by taking
    the id off the front (R2).
H2. Assign the fields each branch changes (R1); a field you leave alone keeps its old value, and
    the leaves clause must still hold (R3). The refresh branch is W1's "not finished" case: remove(0)
    then push the id.
H3. The refresh branch (the other two are one or two lines each):
        let refill = if ice.hidden < ice.peak { ice.hidden } else { ice.peak };
        ice.displayed = refill;
        ice.hidden = ice.hidden - refill;
        queue.remove(0);
        queue.push(ice.id);
        false
*/
