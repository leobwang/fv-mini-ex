// M177 | Deficit round robin turn | 15-20 min | ghost parameter, guarded loop condition, countdown conservation invariant, subrange from head
// GOAL
//   Serve one queue's turn of Deficit Round Robin (DRR, Shreedhar and Varghese, SIGCOMM 1995), the
//   fair packet scheduler behind Linux's sch_drr. q holds the lengths in bytes of the waiting
//   packets, each between 1 and maxp, and head is the index of the first unsent one. deficit is the
//   byte credit the queue kept from its last turn (below maxp), and quantum is the credit each turn
//   adds (at least maxp). maxp, the largest packet length, is a ghost parameter: it exists only for
//   the proof and is never read by the code. sum(s) is the total of the lengths in s. The turn
//   sends packets from head in order while the next one fits in the credit deficit + quantum, and
//   returns r = (r.0, r.1): r.0 is the index of the first packet not sent (q.len() if all were
//   sent), so q[head .. r.0] were sent, and r.1 is the credit left over. When the queue empties,
//   the credit resets to 0. Then r.1 < maxp, so the next turn's `requires` hold again. Subset: one
//   turn of one queue; the round-robin list of active queues and the packets' contents are out of
//   scope.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · serve_turn
  1. The credit for this turn: d: u32 = deficit + quantum. It cannot overflow, through the chain
     deficit < maxp <= quantum <= 0x7FFF_FFFF over the ghost maxp; nothing to add.            R1
  2. A position i: usize starting at head, and one loop that runs while there is a packet AND
     it fits in d. Both tests go in the `while` condition, the length test first, so q[i] is
     read only when i < q.len(). decreases q.len() - i.                                        R2
  3. Two invariants, each written as "fact to keep — why it is needed" (the clauses themselves
     are in H2 and H3):
       a. i lies between head and q.len() — the R3 step on q@.subrange(head, i + 1) needs
          head <= i, and r.0 = i must satisfy head <= r.0 <= q.len()                         R3
       b. the bytes sent so far (the sum of q from head to i) plus d equal deficit + quantum —
          conservation: a send only moves bytes from the credit to "sent"; it also gives
          the sum bound, since d >= 0                                                         R4
  4. In the body: unfold sum by one packet on the subrange that starts at head (R3), then
     d = d - q[i] (no underflow: the loop condition says q[i] <= d), then i = i + 1.           R3
  5. After the loop the negated condition is known: the queue is empty, or q[i] > d (R2). When
     it is empty, reset d to 0. r.1 < maxp then needs nothing more: the `requires` bound
     q[i] <= maxp is known again after the loop, because the loop does not change q.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the R3 assert:
  "invariant not satisfied at end of loop body" on the conservation invariant. Without the
  conservation invariant: "postcondition not satisfied" on the two sum clauses. Without the
  fit test `q[i] <= d` in the condition: "possible arithmetic underflow/overflow" on d - q[i].
  Without the reset: "postcondition not satisfied" on r.0 == q.len() ==> r.1 == 0 and on
  r.1 < maxp. These two checkpoints also print the note "function body check: not all errors
  may have been reported; rerun with a higher value for --multiple-errors". Without head <= i
  in the invariant: "assertion failed" on the R3 assert, "invariant not satisfied at end of
  loop body" on the conservation invariant, "postcondition not satisfied" on
  head <= r.0 <= q.len(), and the note "while loop: not all errors may have been reported;
  rerun with a higher value for --multiple-errors".
*/
// BEGIN SPEC
spec fn sum(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn serve_turn(q: &Vec<u32>, head: usize, deficit: u32, quantum: u32, Ghost(maxp): Ghost<int>) -> (r: (usize, u32))
    requires
        forall|k: int| 0 <= k < q.len() ==> 1 <= q[k] && q[k] <= maxp,
        deficit < maxp,
        maxp <= quantum <= 0x7FFF_FFFF,
        head <= q.len(),
    ensures
        head <= r.0 <= q.len(),
        sum(q@.subrange(head as int, r.0 as int)) <= deficit + quantum,
        r.0 < q.len() ==> sum(q@.subrange(head as int, r.0 as int)) + r.1 == deficit + quantum,
        r.0 < q.len() ==> r.1 < q[r.0 as int],
        r.0 == q.len() ==> r.1 == 0,
        r.1 < maxp,
// END SPEC
{
    // WHY: no overflow: deficit < maxp <= quantum <= 0x7FFF_FFFF, so the sum is below 2^32.
    let mut d: u32 = deficit + quantum;
    let mut i: usize = head;
    // WHY: the length test comes first, so q[i] is read only when i < q.len().
    while i < q.len() && q[i] <= d
        invariant
            head <= i <= q.len(),
            sum(q@.subrange(head as int, i as int)) + d == deficit + quantum,
        decreases q.len() - i,
    {
        // WHY: sum peels the last element; the subrange starts at head, not 0.
        assert(q@.subrange(head as int, i + 1).drop_last() =~= q@.subrange(head as int, i as int));
        d = d - q[i];
        i = i + 1;
    }
    // WHY: the empty-queue reset, the rule implementations most often drop.
    if i == q.len() {
        d = 0;
    }
    (i, d)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A credit d that starts at deficit + quantum (R1) and one loop whose condition holds the fit
    test (R2): R4 in the guide is that loop from index 0. Two additions: the scan starts at head
    (R3's subrange from lo), and the credit is reset when the queue runs out.
H2. Invariant: head <= i <= q.len() (R3), and conservation: the sum of q@ from head to i, plus d,
    is deficit + quantum (R4). In the body, unfold sum on q@.subrange(head, i + 1) with
    drop_last (R3). After the loop: if i == q.len() { d = 0; }.
H3. let mut d: u32 = deficit + quantum; let mut i: usize = head;
    while i < q.len() && q[i] <= d
        invariant head <= i <= q.len(), sum(q@.subrange(head as int, i as int)) + d == deficit + quantum,
        decreases q.len() - i,
    body: assert(q@.subrange(head as int, i + 1).drop_last() =~= q@.subrange(head as int, i as int));
        d = d - q[i]; i = i + 1;
    after the loop: if i == q.len() { d = 0; } (i, d)
*/
