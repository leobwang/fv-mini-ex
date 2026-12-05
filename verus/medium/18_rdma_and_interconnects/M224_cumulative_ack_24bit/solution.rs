// M224 | Cumulative ACK with 24-bit PSNs | 15-20 min | ghost nat mirror of a 24-bit counter, wrapping_sub, & mask by (bit_vector) with requires, witness assert for a forall on the left of ==>, Ghost field update, &mut self
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC (reliable connected) transport only (the verbs, the
//   operations software posts: RDMA, remote direct memory access, WRITE and READ, SEND, 8-byte
//   atomics); this problem is the requester's handling of one cumulative ACK (acknowledgement:
//   the responder's reply saying which packets arrived). Every packet carries a 24-bit PSN
//   (packet sequence number), and psn_add(p, k) is the PSN k packets after p, mod 2^24
//   (0x100_0000). The requester r: Req keeps two 24-bit registers in u32s: r.una, the
//   PSN of the oldest unacknowledged packet, and r.nxt, the PSN the next new packet will get.
//   Ghost mirrors r.una_g and r.nxt_g count the same packets without truncation (packet numbers
//   from 0). The frozen r.wf() says each register is its mirror mod 2^24 and that fewer than 2^23
//   packets are outstanding (una_g <= nxt_g < una_g + 2^23), so packets una_g + d for
//   0 <= d < nxt_g - una_g are in flight. An ACK with PSN a (a < 2^24) acknowledges every packet
//   up to and including the one whose PSN is a. on_ack keeps wf and nxt_g. If some in-flight
//   packet una_g + d has PSN a (psn_add(una_g, d) == a), una_g becomes una_g + d + 1 and on_ack
//   returns retired == d + 1, the number of packets it retires. If none has (a stale, duplicate or
//   bogus ACK), nothing changes and it returns 0.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn psn_add(p: int, k: int) -> int {
    (p + k) % 0x100_0000
}

struct Req {
    una: u32,
    nxt: u32,
    una_g: Ghost<nat>,
    nxt_g: Ghost<nat>,
}
// END SPEC

impl Req {
// BEGIN SPEC
    spec fn wf(self) -> bool {
        &&& self.una as int == self.una_g@ % 0x100_0000
        &&& self.nxt as int == self.nxt_g@ % 0x100_0000
        &&& self.una_g@ <= self.nxt_g@ < self.una_g@ + 0x80_0000
    }
// END SPEC

    /* SKELETON · on_ack
      1. Two 24-bit distances, computed as the NIC computes them: x = a.wrapping_sub(self.una)
         and y = self.nxt.wrapping_sub(self.una), each masked with & 0xFF_FFFF, into d and w.
         d is how many PSNs a lies past una, and w is how many packets are outstanding.     R1
      2. Tell the solver what each mask means: one bit_vector assert per masked local, with the
         mask passed in through its requires. After that, wf gives w == nxt_g - una_g by
         itself (fewer than 2^23 are outstanding), and d is a's distance past una_g mod 2^24.
                                                                                      R2 W1
      3. A stale, duplicate or bogus ACK: if d does not lie inside the window, return 0 before
         changing anything.
      4. Otherwise the ACK names the packet d after the oldest outstanding one. Say so in one
         assert about psn_add (the witness). The "nothing changes" ensures has a forall on the
         left of its ==>, and on this path the solver must refute that forall, which it does
         only at a term it is shown. That no other d' in the window has PSN a needs nothing:
         the solver proves it alone (W2's probe).                                       R4 W2
      5. Advance. The new una is a + 1 masked: mask into a local, bridge that local with a
         bit_vector assert (one cannot read self.una), then store it. Move una_g forward by
         d + 1 (the ghost sum is an int: cast it to nat). Return d + 1.                    R3
      Checkpoints. Without the assert for w: "postcondition not satisfied" on final(self).wf(),
      on the "for every d" ensures and on the "nothing changes" ensures. Without the assert for
      d: "assertion failed" on the witness and "Resource limit (rlimit) exceeded" (the solver
      searches for the missing fact and gives up). Without step 3 (always accept):
      "postcondition not satisfied" on final(self).wf() and on the "nothing changes" ensures.
      Without the witness: "postcondition not satisfied" on the "nothing changes" ensures.
      Without the bridge of the new una: "postcondition not satisfied" on final(self).wf().
      A "not all errors may have been reported" note beside these is harmless. The bridge
      written about self.una: "unsupported for bit-vector" (Verus stops before verifying). A
      bit_vector assert without its requires: "bitvector assertion not satisfied".
      Ghost(self.una_g@ + d + 1) without the cast: "mismatched types … expected `nat`, found
      `int`". Try each on a copy with tools/check-file <copy>.
    */
// BEGIN SPEC
    fn on_ack(&mut self, a: u32) -> (retired: u32)
        requires
            old(self).wf(),
            a < 0x100_0000,
        ensures
            final(self).wf(),
            final(self).nxt_g@ == old(self).nxt_g@,
            forall|d: int| 0 <= d < old(self).nxt_g@ - old(self).una_g@
                && psn_add(old(self).una_g@ as int, d) == a
                ==> final(self).una_g@ == old(self).una_g@ + d + 1 && retired == d + 1,
            (forall|d: int| 0 <= d < old(self).nxt_g@ - old(self).una_g@
                ==> psn_add(old(self).una_g@ as int, d) != a)
                ==> *final(self) == *old(self) && retired == 0,
// END SPEC
    {
        let x = a.wrapping_sub(self.una);
        let y = self.nxt.wrapping_sub(self.una);
        let d = x & 0xFF_FFFF;
        let w = y & 0xFF_FFFF;
        // WHY: a bit_vector assert sees only its own requires, so the mask is passed in.
        assert(d == x % 0x100_0000) by (bit_vector) requires d == x & 0xFF_FFFF;
        assert(w == y % 0x100_0000) by (bit_vector) requires w == y & 0xFF_FFFF;
        if d >= w {
            return 0;
        }
        // WHY: the witness; without it the "nothing changes" clause's forall is not refuted.
        assert(psn_add(self.una_g@ as int, d as int) == a);
        let b = a + 1;
        let nu = b & 0xFF_FFFF;
        // WHY: bit_vector cannot read a struct field, so bridge the local before storing it.
        assert(nu == b % 0x100_0000) by (bit_vector) requires nu == b & 0xFF_FFFF;
        self.una = nu;
        self.una_g = Ghost((self.una_g@ + d + 1) as nat);
        d + 1
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work in distances from una, as W1 and W2 do: how far a lies past una, and how many packets
    are outstanding. wrapping_sub and a mask compute both (R1), and a bit_vector assert per
    masked local tells the solver what they are (R2).
H2. Accept exactly when the ACK's distance is smaller than the window. On that path, assert the
    witness, the psn_add fact that makes the "nothing changes" clause's forall false (R4, as in
    W2). Then mask a + 1 into a local and bridge it before storing it (R3), and advance una_g.
H3. let x = a.wrapping_sub(self.una); let d = x & 0xFF_FFFF;
    assert(d == x % 0x100_0000) by (bit_vector) requires d == x & 0xFF_FFFF;
    (the same for y = self.nxt.wrapping_sub(self.una) and w)   if d >= w { return 0; }
    assert(psn_add(self.una_g@ as int, d as int) == a);
    self.una_g = Ghost((self.una_g@ + d + 1) as nat);
*/
