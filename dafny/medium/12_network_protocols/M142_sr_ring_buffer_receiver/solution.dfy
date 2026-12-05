// M142 | Selective-repeat receive ring | 15-20 min | datatype, ring buffer, modular index, while loop, loop invariant, loop measure, helper lemma
// GOAL
//   The receiver of selective repeat (SR, a reliable-delivery protocol) with window W = 4. The
//   sender numbers its packets 0, 1, 2, ...; packet k carries the payload input[k], where input is
//   the whole application stream (a ghost parameter: the proof may read it, the code may not).
//   The receiver state Rcv(rb, slots, out): rb is the next packet number to deliver, out is what
//   it has delivered so far, and slots is a ring of W entries (Option: None = empty,
//   Some(v) = holds payload v). The window is the numbers rb, ..., rb + W - 1, and packet j of the
//   window lives in slot j % W. Buffered(r, j): r has W slots, j is in the window, and slot
//   j % W is filled. Valid(r, input): r has W slots; rb <= |input|; out == input[..rb]; and
//   every buffered packet j is a real packet (j < |input|) whose slot holds input[j].
//   Channel model: none here, this is the data structure only (the whole protocol is H084). One
//   call of Receive is one arrival of packet k with payload v; any k < |input| may arrive, so
//   packets come out of order, twice, or never.
//   Implement Receive: if k is in the window, store v in slot k % W; then deliver the contiguous
//   run of buffered packets from rb, appending each to out. Ensures: the result is Valid; rb moved
//   forward by at most W; packet r'.rb is not buffered (the run was delivered in full); and
//   nothing is lost: every packet of the old window that was buffered, or is k, is now delivered
//   (j < r'.rb) or still buffered.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)

const W := 4

datatype Rcv = Rcv(rb: nat, slots: seq<Option<int>>, out: seq<int>)

ghost predicate Buffered(r: Rcv, j: int)
{
  |r.slots| == W && r.rb <= j < r.rb + W && r.slots[j % W].Some?
}

ghost predicate Valid(r: Rcv, input: seq<int>)
{
  && |r.slots| == W
  && r.rb <= |input|
  && r.out == input[..r.rb]
  && forall j :: Buffered(r, j) ==> j < |input| && r.slots[j % W].v == input[j]
}
// END SPEC

/* SKELETON · Receive
  1. Store. If k is in the window, put Some(v) in slot k % W. Any other k is a packet already
     delivered or one beyond the window: drop it. Writing slot k % W leaves every other packet
     of the window where it was.                                                             R3
  2. Deliver. A loop that runs while the slot of rb is filled; one pass is one delivery. Write
     the delivery as a function of the receiver, outside the spec. Its `requires`: there are W
     slots (without it the slot index is out of range) and the slot of rb is filled. Its body:
     append the slot's payload to out, empty the slot, add 1 to rb. Empty the slot: once rb
     moves on, that slot stands for packet rb + W.                                           W1
  3. Invariants, by role:
       the receiver stays well formed (the first postcondition, for the loop's current value);
       it lets the guard read the slot and the delivery meet its `requires`                  W1
       how far rb has come: between r.rb and r.rb + W                                        R2
       nothing is lost: the last postcondition, for the loop's current value                 R4
       why rb stops by r.rb + W: which packet numbers can still be buffered as rb moves; at
       rb = r.rb + W it must make the guard false. Its form is your choice.                  R2
  4. A measure. The guard is not a comparison, so Dafny guesses none. Pick a number that each
     delivery lowers and that stays at or above 0 (the how-far invariant gives one).         R1
  5. A helper lemma about one delivery: which packets are buffered after it, compared with
     before. Its body can stay empty (R3's fact is automatic in a small lemma). Call it in the
     loop body before the update.                                                            R4
  6. If the stop invariant of step 3 speaks of Buffered, the guard does not: it reads the slot.
     Mention Buffered at rb in the loop body, so that invariant is used there.               R5
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Empty body (the stub): 5
  errors "a postcondition could not be proved on this return path": two for Valid (related
  locations |r.slots| == W and r.rb <= |input|), one for each side of
  r.rb <= r'.rb <= r.rb + W, and one for !Buffered(r', r'.rb). Without the step 5 call:
  "Verification out of resource" on Receive. Without the step 6 assert, or without the stop
  invariant: "this invariant could not be proved to be maintained by the loop" on the how-far
  invariant. Without the measure: "cannot prove termination; try supplying a decreases clause
  for the loop" at the while. Without the window check of step 1: "this loop invariant could not
  be proved on entry" on the well-formed invariant, related location the forall line of Valid.
  A delivery that does not empty the slot: the helper lemma's postcondition could not be
  proved. Without the nothing-lost invariant: the last postcondition could not be proved.
*/

// BEGIN SPEC
method Receive(r: Rcv, k: nat, v: int, ghost input: seq<int>) returns (r': Rcv)
  requires Valid(r, input)
  requires k < |input| && v == input[k]
  ensures Valid(r', input)
  ensures r.rb <= r'.rb <= r.rb + W
  ensures !Buffered(r', r'.rb)
  ensures forall j :: r.rb <= j < r.rb + W && (Buffered(r, j) || j == k) ==> j < r'.rb || Buffered(r', j)
// END SPEC
{
  r' := r;
  if r.rb <= k < r.rb + W {
    r' := r'.(slots := r'.slots[k % W := Some(v)]);
  }
  while r'.slots[r'.rb % W].Some?
    invariant Valid(r', input)
    invariant r.rb <= r'.rb <= r.rb + W
    invariant forall j :: r.rb <= j < r.rb + W && (Buffered(r, j) || j == k) ==> j < r'.rb || Buffered(r', j)
    // WHY: the slot read at rb = r.rb + W is the one the first delivery emptied; only an
    // invariant carries that across passes, and it is what keeps rb <= r.rb + W.
    invariant forall j :: r.rb + W <= j ==> !Buffered(r', j)
    // WHY: the guard is not a comparison, so Dafny guesses no measure.
    decreases r.rb + W - r'.rb
  {
    // WHY: inline in the loop the same fact is not found; in its own lemma it is automatic.
    DeliverBuffered(r');
    // WHY: the guard mentions the slot, not Buffered; this puts the term Buffered(r', r'.rb) in,
    // so the invariant above is used at rb.
    assert Buffered(r', r'.rb);
    r' := Deliver(r');
  }
}

function Deliver(p: Rcv): Rcv
  requires |p.slots| == W && p.slots[p.rb % W].Some?
{
  // WHY: empty the slot before rb moves past it; afterwards it stands for packet p.rb + W.
  Rcv(p.rb + 1, p.slots[p.rb % W := None], p.out + [p.slots[p.rb % W].v])
}

lemma DeliverBuffered(p: Rcv)
  requires |p.slots| == W && p.slots[p.rb % W].Some?
  ensures forall j :: Buffered(Deliver(p), j) <==> Buffered(p, j) && j != p.rb
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two halves: store k when it is in the window, then a delivery loop over a function Deliver.
    The loop needs four invariants (SKELETON step 3), a measure (R1), a helper lemma about one
    delivery (R4) and one mention (R5). W1 is the same shape on a Tray: its invariant 1 plays the
    well-formed and stop roles, invariant 2 the nothing-lost role, CountFront the helper.
H2. Invariants: Valid(r', input); r.rb <= r'.rb <= r.rb + W; the last ensures with r' as is; and
    "no packet numbered r.rb + W or more is buffered in r'". Measure: r.rb + W - r'.rb (or
    |input| - r'.rb: Valid gives r'.rb <= |input|). Helper: after Deliver(p), packet j is
    buffered exactly when it was buffered in p and j != p.rb.
H3. function Deliver(p: Rcv): Rcv requires |p.slots| == W && p.slots[p.rb % W].Some?
      { Rcv(p.rb + 1, p.slots[p.rb % W := None], p.out + [p.slots[p.rb % W].v]) }
    lemma DeliverBuffered(p: Rcv) requires (the same)
      ensures forall j :: Buffered(Deliver(p), j) <==> Buffered(p, j) && j != p.rb
    invariant forall j :: r.rb + W <= j ==> !Buffered(r', j)
    Loop body: DeliverBuffered(r'); assert Buffered(r', r'.rb); r' := Deliver(r');
*/
