// E124 | Order status transition | 2-3 min | datatype, match, datatype update, test lemmas, state machine, order lifecycle, FIX OrdStatus
// GOAL
//   One order's life as the exchange reports it: the FIX OrdStatus/CumQty subset (FIX is the
//   message protocol between brokers and exchanges). Ord(qty, cum, st): qty is the order size in
//   lots, cum the lots executed so far (FIX CumQty), st the status. PendingNew: sent, not yet
//   acknowledged. New: accepted, nothing filled. PartiallyFilled: some lots filled, some left.
//   Filled, Canceled, Rejected: terminal (the order is done). Working(st) means New or
//   PartiallyFilled. Events: Ack (the exchange accepts the order), Reject (it refuses it),
//   Fill(q) (q more lots executed), Cancel (a cancel is confirmed). Write Step(o, e), the order
//   after event e:
//     Ack gives New and Reject gives Rejected, both only from PendingNew;
//     Fill(q) on a working order with 0 < q <= qty - cum adds q to cum, and the status becomes
//       Filled exactly when the new cum is qty, else PartiallyFilled;
//     Cancel on a working order gives Canceled;
//     every other event (one the exchange would not send in that status, an overfill, a cancel
//       after Filled, "too late to cancel") leaves o unchanged.
//   The frozen lemmas below Step are the specification: concrete tests per event, Absorbing (a
//   terminal order ignores every event), NoOverfill (cum never passes qty), EveryOrder (each
//   allowed event, for every order size) and Ignored (each event that changes nothing). Their
//   proofs are frozen as {} and verify by themselves once Step is right.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Step
  1. The body is `match e` with one case per event; the Fill case names its lot count,
     `case Fill(q) =>`, and q is usable in that case only.                                    R1
  2. Every case starts with its no-op guard: if the event is not allowed in o's status (or,
     for a fill, q is 0 or more than the qty - cum lots left), the answer is o itself.
     The stub `o` is already right for every ignored event.                                   R3
  3. Then the change, as an update of o that names only the fields that change:
     Ack, Reject and Cancel set st; Fill sets cum and st in one update, and decides
     Filled or PartiallyFilled from the NEW cum.                                              R2
  4. Nothing to write in the lemmas: the tests compute Step at fixed orders, the other
     four try every status and event by themselves. Errors appear on them, never inside
     Step.                                                                                    R4
  Checkpoints. The stub o: five errors, "a postcondition could not be proved on this return
  path", at the {} of AckAndReject, Fills and Cancels (each lemma's first ensures) and twice at
  the {} of EveryOrder (Ack and Cancel). Cancel without its guard: the same error on Cancels'
  PendingNew line, on Absorbing and on Ignored. A fill guard without the qty - cum bound:
  Fills' overfill line (Fill(7)), NoOverfill and Ignored. Filled decided from the old cum:
  Fills' completing line (Fill(6)) and the last ensures of EveryOrder.
*/

// BEGIN SPEC
datatype Status = PendingNew | New | PartiallyFilled | Filled | Canceled | Rejected
datatype Ord = Ord(qty: nat, cum: nat, st: Status)
datatype Ev = Ack | Reject | Fill(q: nat) | Cancel

predicate Working(s: Status) { s == New || s == PartiallyFilled }
predicate Terminal(s: Status) { s == Filled || s == Canceled || s == Rejected }

function Step(o: Ord, e: Ev): Ord
// END SPEC
{
  match e
  case Ack => if o.st != PendingNew then o else o.(st := New)
  case Reject => if o.st != PendingNew then o else o.(st := Rejected)
  case Fill(q) =>
    if !Working(o.st) || q == 0 || q > o.qty - o.cum then o
    else o.(cum := o.cum + q, st := if o.cum + q == o.qty then Filled else PartiallyFilled)
  case Cancel => if !Working(o.st) then o else o.(st := Canceled)
}

// BEGIN SPEC
lemma AckAndReject()
  ensures Step(Ord(10, 0, PendingNew), Ack) == Ord(10, 0, New)
  ensures Step(Ord(10, 0, PendingNew), Reject) == Ord(10, 0, Rejected)
  ensures Step(Ord(10, 0, New), Ack) == Ord(10, 0, New)
  ensures Step(Ord(10, 0, New), Reject) == Ord(10, 0, New)
{}

lemma Fills()
  ensures Step(Ord(10, 0, New), Fill(4)) == Ord(10, 4, PartiallyFilled)
  ensures Step(Ord(10, 4, PartiallyFilled), Fill(6)) == Ord(10, 10, Filled)
  ensures Step(Ord(10, 0, New), Fill(10)) == Ord(10, 10, Filled)
  ensures Step(Ord(10, 4, PartiallyFilled), Fill(7)) == Ord(10, 4, PartiallyFilled)
  ensures Step(Ord(10, 0, New), Fill(0)) == Ord(10, 0, New)
  ensures Step(Ord(10, 0, PendingNew), Fill(3)) == Ord(10, 0, PendingNew)
{}

lemma Cancels()
  ensures Step(Ord(10, 0, New), Cancel) == Ord(10, 0, Canceled)
  ensures Step(Ord(10, 4, PartiallyFilled), Cancel) == Ord(10, 4, Canceled)
  ensures Step(Ord(10, 0, PendingNew), Cancel) == Ord(10, 0, PendingNew)
{}

lemma Absorbing(o: Ord, e: Ev)
  requires Terminal(o.st)
  ensures Step(o, e) == o
{}

lemma NoOverfill(o: Ord, e: Ev)
  requires o.cum <= o.qty
  ensures Step(o, e).qty == o.qty && o.cum <= Step(o, e).cum <= o.qty
{}

lemma EveryOrder(qty: nat, cum: nat, st: Status, q: nat)
  ensures st == PendingNew ==> Step(Ord(qty, cum, st), Ack) == Ord(qty, cum, New)
  ensures st == PendingNew ==> Step(Ord(qty, cum, st), Reject) == Ord(qty, cum, Rejected)
  ensures Working(st) ==> Step(Ord(qty, cum, st), Cancel) == Ord(qty, cum, Canceled)
  ensures Working(st) && q > 0 && cum + q < qty ==>
    Step(Ord(qty, cum, st), Fill(q)) == Ord(qty, cum + q, PartiallyFilled)
  ensures Working(st) && q > 0 && cum + q == qty ==>
    Step(Ord(qty, cum, st), Fill(q)) == Ord(qty, qty, Filled)
{}

lemma Ignored(o: Ord, q: nat)
  ensures o.st != PendingNew ==> Step(o, Ack) == o && Step(o, Reject) == o
  ensures !Working(o.st) ==> Step(o, Cancel) == o
  ensures !Working(o.st) || q == 0 || o.cum + q > o.qty ==> Step(o, Fill(q)) == o
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with `match e` and one case per event (R1). The stub o is already right for every
    ignored event, so each case is "o, unless the event is allowed here" (R3), as in W1.
H2. Each case: the no-op guard first, `if <not allowed> then o else`, then the change as an
    update of o (R2), e.g. `o.(st := New)`. Fill changes cum and st in one update, and the
    status test uses o.cum + q, not o.cum.
H3. case Fill(q) =>
      if !Working(o.st) || q == 0 || q > o.qty - o.cum then o
      else o.(cum := o.cum + q, st := if o.cum + q == o.qty then Filled else PartiallyFilled)
*/
