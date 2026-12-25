// H096 | Selective-repeat receiver with wraparound | 1-1.5 h | ghost absolute counter vs wrapping u32, Ghost struct fields, half-space unwrapping from an exists in requires, choose, ring slots by % 8, instantiating a forall by its trigger term, lemmas over before/after snapshots, loop with break and loop ensures, decreases on a ghost measure, milestones
// GOAL
//   The receiving half of selective-repeat ARQ (Automatic Repeat reQuest: the receiver keeps
//   out-of-order segments and the sender resends only the lost ones), as a TCP receiver
//   reassembles, over TCP's 32-bit sequence numbers: they wrap mod 2^32 = 0x1_0000_0000
//   (RFC 9293 §3.4) and compare only within half the space, 2^31 = 0x8000_0000 (RFC 1982
//   serial-number arithmetic, as in E120). One byte per segment. The sender's whole
//   stream is the ghost sequence sent; byte number a (a = 0, 1, 2, ...) travels with sequence
//   number a % 2^32. A receiver r: Rx holds
//     nxt      ghost: the absolute number of the next byte to deliver (bytes 0 .. nxt-1 are out)
//     rcv_nxt  what the code sees of nxt: rcv_nxt == nxt % 2^32
//     out      the delivered bytes: out@ == sent.take(nxt)
//     buf      8 slots: byte p of the window nxt .. nxt+7 waits in slot p % 8 (None: not here)
//   rx_inv says exactly this. The channel (from_sender): a segment (seq, byte) may be lost,
//   duplicated or reordered, never corrupted (byte == sent[a] for some a with a % 2^32 == seq)
//   and never more than 2^31 away from nxt. win_off(seq, rcv_nxt) = (seq - rcv_nxt) mod 2^32 is
//   the segment's place in the window when it is < 8. Implement on_segment: store an in-window
//   byte in its slot (drop anything else), then deliver the run of full slots from nxt on.
//   Ensures: rx_inv again, sent unchanged, nxt never goes back; nothing is lost (the new byte and
//   every byte that was waiting is delivered or still in its slot); the run is delivered in full
//   (slot nxt % 8 is empty afterwards).
//   Subset: window of W = 8 one-byte slots, no ACKs, no window advertisement, no FIN.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Rx {
    rcv_nxt: u32,
    buf: Vec<Option<u8>>,
    out: Vec<u8>,
    nxt: Ghost<nat>,
    sent: Ghost<Seq<u8>>,
}

spec fn rx_inv(r: Rx) -> bool {
    &&& r.buf.len() == 8
    &&& r.nxt@ <= r.sent@.len()
    &&& r.out@ == r.sent@.take(r.nxt@ as int)
    &&& r.rcv_nxt == r.nxt@ % 0x1_0000_0000
    &&& forall|j: int| 0 <= j < 8 && #[trigger] r.buf@[(r.nxt@ + j) % 8] is Some ==>
            r.nxt@ + j < r.sent@.len() && r.sent@[r.nxt@ + j] == r.buf@[(r.nxt@ + j) % 8]->0
}

spec fn from_sender(r: Rx, seq: u32, byte: u8) -> bool {
    exists|a: int| 0 <= a < r.sent@.len() && a % 0x1_0000_0000 == seq
        && r.nxt@ - 0x8000_0000 <= a < r.nxt@ + 0x8000_0000 && #[trigger] r.sent@[a] == byte
}

spec fn win_off(seq: u32, rn: u32) -> int {
    (seq - rn) % 0x1_0000_0000
}
// END SPEC

// SKELETON step 1: lemma_unwrap and lemma_store go here, above the milestones.
// 8 divides 2^32, so an absolute number and its 32-bit form have the same slot.
proof fn lemma_same_slot(a: int, seq: u32)
    requires
        a % 0x1_0000_0000 == seq,
    ensures
        seq as int % 8 == a % 8,
{
    let q = (a / 0x1_0000_0000) * 0x2000_0000;
    assert(a == seq + 8 * q);
}

// Two different positions less than 8 apart have different slots.
proof fn lemma_other_slot(p: int, q: int)
    requires
        p != q,
        -8 < p - q < 8,
    ensures
        p % 8 != q % 8,
{
}

// Adding 1 mod 2^32 to the 32-bit form of n gives the 32-bit form of n + 1.
proof fn lemma_next_seq(n: int)
    ensures
        (n % 0x1_0000_0000 + 1) % 0x1_0000_0000 == (n + 1) % 0x1_0000_0000,
{
    let q = n / 0x1_0000_0000;
    let s = n % 0x1_0000_0000;
    assert(n + 1 == q * 0x1_0000_0000 + (s + 1));
    if s + 1 == 0x1_0000_0000 {
        assert(n + 1 == (q + 1) * 0x1_0000_0000);
    }
}

// The first half of lemma_unwrap: a and nxt less than 2^31 apart, so their difference is win_off.
proof fn lemma_undo_mod(nxt: int, a: int, seq: u32, rn: u32)
    requires
        rn == nxt % 0x1_0000_0000,
        a % 0x1_0000_0000 == seq,
        nxt - 0x8000_0000 <= a < nxt + 0x8000_0000,
        win_off(seq, rn) < 8,
    ensures
        a == nxt + win_off(seq, rn),
{
    let k = a / 0x1_0000_0000 - nxt / 0x1_0000_0000;
    assert(a - nxt == k * 0x1_0000_0000 + (seq - rn));
    assert(win_off(seq, rn) == if seq >= rn { seq - rn } else { seq - rn + 0x1_0000_0000 });
}

// Unwrapping (R2): arithmetic only, so the lemma's context holds no quantifier.
proof fn lemma_unwrap(nxt: nat, a: int, seq: u32, rn: u32)
    requires
        rn == nxt % 0x1_0000_0000,
        a % 0x1_0000_0000 == seq,
        nxt - 0x8000_0000 <= a < nxt + 0x8000_0000,
        win_off(seq, rn) < 8,
    ensures
        a == nxt + win_off(seq, rn),
        seq as int % 8 == a % 8,
{
    // WHY: only for speed. With the half-space bound and literal moduli the verifier can do this
    // arithmetic by itself, but these two steps make it cheap.
    lemma_same_slot(a, seq);
    lemma_undo_mod(nxt as int, a, seq, rn);
}

// The store step, as a lemma about the receiver before (r0) and after (r1) the set (R4).
proof fn lemma_store(r0: Rx, r1: Rx, seq: u32, byte: u8)
    requires
        rx_inv(r0),
        from_sender(r0, seq, byte),
        win_off(seq, r0.rcv_nxt) < 8,
        r1.buf@ == r0.buf@.update(seq as int % 8, Some(byte)),
        r1.out@ == r0.out@,
        r1.nxt@ == r0.nxt@,
        r1.rcv_nxt == r0.rcv_nxt,
        r1.sent@ == r0.sent@,
    ensures
        rx_inv(r1),
        r1.buf@[(r0.nxt@ + win_off(seq, r0.rcv_nxt)) % 8] == Some(byte),
        forall|j: int| 0 <= j < 8 && #[trigger] r0.buf@[(r0.nxt@ + j) % 8] is Some ==>
            r1.buf@[(r0.nxt@ + j) % 8] == r0.buf@[(r0.nxt@ + j) % 8],
{
    // WHY: choose names the index hidden in from_sender's exists (R3); lemma_unwrap then pins
    // it to nxt + win_off and its slot to seq % 8. An empty body verifies too, but costs the
    // solver about 100 times more (measured on this function alone: 3-10 units against < 0.1).
    let a = choose|a: int| 0 <= a < r0.sent@.len() && a % 0x1_0000_0000 == seq
        && r0.nxt@ - 0x8000_0000 <= a < r0.nxt@ + 0x8000_0000 && #[trigger] r0.sent@[a] == byte;
    lemma_unwrap(r0.nxt@, a, seq, r0.rcv_nxt);
    let n = r0.nxt@ as int;
    let off = win_off(seq, r0.rcv_nxt);
    // WHY: only for speed: no other position of the window has the new byte's slot.
    assert forall|j: int| 0 <= j < 8 && j != off implies #[trigger] ((n + j) % 8) != (n + off) % 8 by {
        lemma_other_slot(n + j, n + off);
    }
}

// The window part of rx_inv after one delivery.
proof fn lemma_window_moves(n: int, b0: Seq<Option<u8>>, b1: Seq<Option<u8>>, sent: Seq<u8>)
    requires
        b0.len() == 8,
        b1 == b0.update(n % 8, None),
        0 <= n,
        forall|j: int| 0 <= j < 8 && #[trigger] b0[(n + j) % 8] is Some ==>
            n + j < sent.len() && sent[n + j] == b0[(n + j) % 8]->0,
    ensures
        forall|j: int| 0 <= j < 8 && #[trigger] b1[(n + 1 + j) % 8] is Some ==>
            n + 1 + j < sent.len() && sent[n + 1 + j] == b1[(n + 1 + j) % 8]->0,
{
    assert forall|j: int| 0 <= j < 8 && #[trigger] b1[(n + 1 + j) % 8] is Some implies
            n + 1 + j < sent.len() && sent[n + 1 + j] == b1[(n + 1 + j) % 8]->0 by {
        if j < 7 {
            lemma_other_slot(n + (j + 1), n);
            // WHY: b1's position j is b0's position j + 1; this term makes b0's forall fire there.
            assert(b0[(n + (j + 1)) % 8] is Some);
        } else {
            assert((n + 1 + j) % 8 == n % 8);
        }
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_deliver_one(r0: Rx, r1: Rx)
    requires
        rx_inv(r0),
        r0.buf@[r0.nxt@ as int % 8] is Some,
        r1.buf@ == r0.buf@.update(r0.nxt@ as int % 8, None),
        r1.out@ == r0.out@.push(r0.buf@[r0.nxt@ as int % 8]->0),
        r1.nxt@ == r0.nxt@ + 1,
        r1.rcv_nxt == (r0.rcv_nxt + 1) % 0x1_0000_0000,
        r1.sent@ == r0.sent@,
    ensures
        rx_inv(r1),
        forall|p: int| r0.nxt@ < p < r0.nxt@ + 8 ==> #[trigger] r1.buf@[p % 8] == r0.buf@[p % 8],
        r1.buf@[r0.nxt@ as int % 8] is None,
{
    let n = r0.nxt@ as int;
    // WHY: rx_inv(r0)'s forall fires only on its own term shape; `n % 8` alone is a different term.
    assert(r0.buf@[(n + 0int) % 8] is Some);
    assert(r1.out@ =~= r1.sent@.take(r1.nxt@ as int));
    // WHY: only for speed: the arithmetic mod 2^32 and mod 8, apart from the sequences.
    lemma_next_seq(n);
    assert forall|p: int| n < p < n + 8 implies #[trigger] r1.buf@[p % 8] == r0.buf@[p % 8] by {
        lemma_other_slot(p, n);
    }
    lemma_window_moves(n, r0.buf@, r1.buf@, r0.sent@);
}

// deliver's invariants after one delivery: r is the receiver when deliver was called, r0 and r1 the
// receiver before and after this delivery.
proof fn lemma_deliver_keeps(r: Rx, r0: Rx, r1: Rx)
    requires
        rx_inv(r0),
        r.nxt@ <= r0.nxt@ <= r.nxt@ + 8,
        forall|p: int| r0.nxt@ <= p < r.nxt@ + 8 ==> #[trigger] r0.buf@[p % 8] == r.buf@[p % 8],
        forall|p: int| r.nxt@ + 8 <= p < r0.nxt@ + 8 ==> #[trigger] r0.buf@[p % 8] is None,
        r0.buf@[r0.nxt@ as int % 8] is Some,
        r1.buf@ == r0.buf@.update(r0.nxt@ as int % 8, None),
        r1.out@ == r0.out@.push(r0.buf@[r0.nxt@ as int % 8]->0),
        r1.nxt@ == r0.nxt@ + 1,
        r1.rcv_nxt == (r0.rcv_nxt + 1) % 0x1_0000_0000,
        r1.sent@ == r0.sent@,
    ensures
        rx_inv(r1),
        r0.nxt@ < r.nxt@ + 8,
        forall|p: int| r1.nxt@ <= p < r.nxt@ + 8 ==> #[trigger] r1.buf@[p % 8] == r.buf@[p % 8],
        forall|p: int| r.nxt@ + 8 <= p < r1.nxt@ + 8 ==> #[trigger] r1.buf@[p % 8] is None,
{
    hide(rx_inv);
    let n = r0.nxt@ as int;
    lemma_deliver_one(r0, r1);
    // WHY: position n + 8 is the one that enters the window, and it uses the slot of position n.
    assert((n + 8) % 8 == n % 8);
    assert(n < r.nxt@ + 8) by {
        if n == r.nxt@ + 8 { assert(r0.buf@[n % 8] is None); }
    }
    assert forall|p: int| r1.nxt@ <= p < r.nxt@ + 8 implies #[trigger] r1.buf@[p % 8] == r.buf@[p % 8] by {
        assert(r1.buf@[p % 8] == r0.buf@[p % 8]);
    }
    assert forall|p: int| r.nxt@ + 8 <= p < r1.nxt@ + 8 implies #[trigger] r1.buf@[p % 8] is None by {
        if p < n + 8 { assert(r1.buf@[p % 8] == r0.buf@[p % 8]); }
    }
}

// MILESTONE (optional: change or delete)
fn deliver(r: &mut Rx)
    requires
        rx_inv(*old(r)),
    ensures
        rx_inv(*final(r)),
        final(r).sent@ == old(r).sent@,
        old(r).nxt@ <= final(r).nxt@,
        forall|p: int| final(r).nxt@ <= p < old(r).nxt@ + 8 ==> #[trigger] final(r).buf@[p % 8] == old(r).buf@[p % 8],
        final(r).buf@[final(r).nxt@ as int % 8] is None,
{
    loop
        invariant
            rx_inv(*r),
            old(r).nxt@ <= r.nxt@ <= old(r).nxt@ + 8,
            forall|p: int| r.nxt@ <= p < old(r).nxt@ + 8 ==> #[trigger] r.buf@[p % 8] == old(r).buf@[p % 8],
            // WHY: the slots this call cleared are empty, so the loop stops by nxt == old nxt + 8.
            forall|p: int| old(r).nxt@ + 8 <= p < r.nxt@ + 8 ==> #[trigger] r.buf@[p % 8] is None,
        ensures
            r.buf@[r.nxt@ as int % 8] is None,
        decreases old(r).nxt@ + 8 - r.nxt@,
    {
        // WHY: rcv_nxt % 8 == nxt % 8 because 8 divides 2^32.
        let s = (r.rcv_nxt % 8) as usize;
        proof { lemma_same_slot(r.nxt@ as int, r.rcv_nxt); }
        match r.buf[s] {
            None => break,
            Some(b) => {
                let ghost r0 = *r;
                r.out.push(b);
                r.buf.set(s, None);
                r.rcv_nxt = r.rcv_nxt.wrapping_add(1);
                r.nxt = Ghost(r.nxt@ + 1);
                proof { lemma_deliver_keeps(*old(r), r0, *r); }
            }
        }
    }
}

/* SKELETON · on_segment
  on_segment needs only deliver's contract, not its body, so it comes first, with two short
  lemmas of your own. Write them where the "SKELETON step 1" line is, above the milestones (see
  the last paragraph). Then the two milestones: lemma_deliver_one (one delivery, as a lemma about
  the receiver before it, r0, and after it, r1) and deliver (the delivery loop).
  1. on_segment. off = seq.wrapping_sub(rcv_nxt); if off < 8, set slot seq % 8 to Some(byte);
     then deliver(r). The verifier knows off == win_off(seq, rcv_nxt) by itself (vstd's
     wrapping_sub is the difference mod 2^32). Once the store step is proved, on_segment's
     ensures follow from deliver's.
     a. lemma_unwrap(nxt: nat, a: int, seq: u32, rn: u32): if rn is nxt mod 2^32, seq is a mod
        2^32, a lies within 2^31 of nxt (nxt - 2^31 <= a < nxt + 2^31) and win_off(seq, rn) < 8,
        then a == nxt + win_off(seq, rn) and seq % 8 == a % 8. Arithmetic only: the body can
        stay empty.                                                                         R2
     b. lemma_store(r0, r1, seq, byte): r1 is r0 with buf updated at seq % 8 and nothing else
        changed. It requires rx_inv(r0), from_sender(r0, seq, byte) and win_off(seq,
        r0.rcv_nxt) < 8; it ensures rx_inv(r1), the new byte in the slot of position
        nxt + win_off(...), and every full slot of r0's window unchanged. Body: name the index
        of from_sender's exists with choose, and call lemma_unwrap on it.               R3, R4
     c. In on_segment: a ghost snapshot of *r at the start, and lemma_store(snapshot, *r, seq,
        byte) right after the set.                                                          R4
     Why the lemmas? Not for correctness: an empty lemma_store body also verifies, and so can
     on_segment with no proof at all. They keep the proof cheap, so it stays far from the
     resource limit. Measured on each function alone: lemma_store with choose + lemma_unwrap
     takes under 0.1 units of solver work (tools/check-file allows 10), with an empty body 3 to
     10, and on_segment with no store proof from 3 to more than 30, depending on unrelated parts
     of the file. Without the lemma_store call, on_segment ran out of resources in 4 of the 8
     checkpoints below, though on_segment itself was unchanged.
  2. lemma_deliver_one. In r1 the head slot nxt % 8 is cleared, its byte is pushed on out, and
     nxt and rcv_nxt are one higher.
     a. The head byte is sent[nxt]. rx_inv(r0)'s forall fires only on a term of its own shape,
        r0.buf@[(r0.nxt@ + j) % 8]: mention it at j = 0.                                   R6
     b. out: compare r1's out with sent.take(nxt + 1) element by element.                  R5
     c. The new window: r1's position j is r0's position j + 1. Prove rx_inv(r1)'s forall with
        `assert forall … implies … by`, mentioning r0's slot at j + 1 inside.               R7
     The other two ensures (the 7 other slots unchanged, the cleared slot empty) need no step.
  3. deliver. A `loop` that reads buf[rcv_nxt % 8] and breaks on None (a `while` on
     is_some() works as well). The verifier knows rcv_nxt % 8 == nxt % 8 by itself (8
     divides 2^32). On Some(b): a ghost snapshot of *r, push b, clear the slot,
     rcv_nxt.wrapping_add(1), nxt one higher, then lemma_deliver_one on the snapshot and *r.
                                                                                R1, R4, W1
     Invariants, in words (W2 in guide.rs has the same four for its ring of 4 flags):
       rx_inv holds                                          the lemma's requires        R4
       nxt has moved up by at most 8 since entry             the decreases stays >= 0    W2
       positions nxt .. (entry nxt + 7) hold what they held at entry     an ensures      W2
       positions past entry nxt + 7 that the window now covers are empty
                                                             why the loop stops          W2
     (sent needs no invariant: the loop never assigns that field.)
     The loop's own `ensures`: the slot at nxt % 8 is empty, the fact at the break.         R8
     decreases: entry nxt + 8 - nxt.                                                       W2
  The solution also states the arithmetic mod 8 and mod 2^32, and one round of deliver, as small
  lemmas of its own, only for speed. If a function runs out of resources although no step is
  missing, do the same: for example, two different positions less than 8 apart have different
  slots. The checkpoints are for bodies with the steps above only.
  Checkpoints (try them on a copy with tools/check-file <copy>). With step 1 done and both
  milestones still empty: lemma_unwrap, lemma_store and on_segment verify, and only the
  milestones fail ("postcondition not satisfied" on lemma_deliver_one's rx_inv(r1) and on
  deliver's last ensures, slot nxt % 8 empty). In lemma_deliver_one, without the j = 0 assert:
  "assertion failed" on the out assert and "postcondition not satisfied" on rx_inv(r1), with
  the note "function body check: not all errors may have been reported; rerun with a higher
  value for --multiple-errors"; without the out assert: "postcondition not satisfied" on
  rx_inv(r1); without the j + 1 assert: "assertion failed" on the assert forall. In deliver,
  without the lemma call: "invariant not satisfied at end of loop body" on rx_inv(*r); without
  the empty-positions invariant: "decreases not satisfied at end of loop" and "invariant not
  satisfied at end of loop body" on the nxt bound, with the note "while loop: not all errors may
  have been reported; rerun with a higher value for --multiple-errors"; without the loop's
  ensures: "postcondition not satisfied" on the last ensures; without `nxt = Ghost(nxt@ + 1)`:
  "precondition not satisfied" at the lemma call.
  These hold with the solution's lemma_store or with an empty one, written above the
  milestones. Where the lemmas go matters: with them below, the j = 0 checkpoint also shows
  "Resource limit (rlimit) exceeded" on lemma_store, which takes under 0.1 units alone: a
  failing function can make the checks of the functions after it much costlier. If a function
  you did not touch runs out of resources, fix the failing one first.
*/
// BEGIN SPEC
fn on_segment(r: &mut Rx, seq: u32, byte: u8)
    requires
        rx_inv(*old(r)),
        from_sender(*old(r), seq, byte),
    ensures
        rx_inv(*final(r)),
        final(r).sent@ == old(r).sent@,
        final(r).nxt@ >= old(r).nxt@,
        win_off(seq, old(r).rcv_nxt) < 8 ==>
            old(r).nxt@ + win_off(seq, old(r).rcv_nxt) < final(r).nxt@
            || final(r).buf@[(old(r).nxt@ + win_off(seq, old(r).rcv_nxt)) % 8] == Some(byte),
        forall|j: int| 0 <= j < 8 && #[trigger] old(r).buf@[(old(r).nxt@ + j) % 8] is Some ==>
            old(r).nxt@ + j < final(r).nxt@
            || final(r).buf@[(old(r).nxt@ + j) % 8] == old(r).buf@[(old(r).nxt@ + j) % 8],
        final(r).buf@[final(r).nxt@ as int % 8] is None,
// END SPEC
{
    let ghost r_in = *r;
    let off = seq.wrapping_sub(r.rcv_nxt);
    if off < 8 {
        r.buf.set((seq % 8) as usize, Some(byte));
        proof { lemma_store(r_in, *r, seq, byte); }
    }
    deliver(r);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four pieces: the unwrapping arithmetic and the store step as two small lemmas, one delivery
    as a lemma about two snapshots (W1 is the same shape for a ring of 4 flags), and the
    delivery loop (W2). The absolute numbers are ghost; the code only ever sees rcv_nxt and seq,
    and slot p % 8 is the same for p and p % 2^32 because 8 divides 2^32.
H2. lemma_unwrap: empty body (R2). lemma_store: `let a = choose|a: int| …;` with from_sender's
    body (R3), then lemma_unwrap(r0.nxt@, a, seq, r0.rcv_nxt). lemma_deliver_one: assert the
    head slot at j = 0 (R6), `=~=` on out (R5), and an assert forall whose body asserts r0's
    slot at j + 1 (R7). deliver: loop + match, a snapshot and the lemma call (R4); invariants
    rx_inv, old nxt <= nxt <= old nxt + 8, the positions from nxt to the old window's end
    unchanged, the newly covered positions empty (W2); loop ensures: slot nxt % 8 is None (R8).
    on_segment: the set, a lemma_store call on a snapshot, and deliver.
H3. lemma_deliver_one, the step inside its assert forall over j, with n = r0.nxt@:
        assert(r0.buf@[(n + (j + 1)) % 8] is Some);
    It names slot j + 1 of the old window, which is slot j of the new one. Which case of j does
    this not cover, and why is that slot None after the delivery? For deliver's invariant, take a
    full window and deliver two bytes: which positions still hold their old slot, and which are
    newly covered?
*/
