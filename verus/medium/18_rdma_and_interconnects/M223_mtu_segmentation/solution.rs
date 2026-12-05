// M223 | Segment a WRITE into MTU packets | 15-20 min | Vec of structs built by push, while loop with decreases, running-offset invariant, 24-bit PSN by mask and bit_vector, opcode as a spec fn of the final count
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); this problem is the requester (the sending end of the connection; the
//   responder is the receiving end) cutting one RDMA WRITE of len bytes (1 <= len <= 2^31) into
//   packets for the path MTU mtu, the largest payload one packet may carry (256, 512, 1024, 2048
//   or 4096 bytes). A Pkt names its payload as the byte range [off, off + plen) of the message
//   ([a, b) means bytes a to b - 1; the NIC, the network adapter, reads those bytes from memory
//   when it sends the packet, so none are copied here), its 24-bit packet sequence number psn,
//   and its opcode op: RDMA WRITE First, Middle, Last, or Only for a message that fits in one
//   packet. segment returns the packets in order: every packet but the last
//   carries exactly mtu bytes and the last 1 to mtu bytes; together they cover [0, len) with no
//   gap or overlap; packet k has psn psn_add(start_psn, k) = (start_psn + k) mod 2^24; and its
//   opcode is opcode(k, count) for count packets. Zero-length WRITEs are left out.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Opc {
    First,
    Middle,
    Last,
    Only,
}

struct Pkt {
    op: Opc,
    psn: u32,
    off: u32,
    plen: u32,
}

spec fn psn_add(p: int, k: int) -> int {
    (p + k) % 0x100_0000
}

spec fn opcode(k: int, count: int) -> Opc {
    if count == 1 {
        Opc::Only
    } else if k == 0 {
        Opc::First
    } else if k == count - 1 {
        Opc::Last
    } else {
        Opc::Middle
    }
}
// END SPEC

/* SKELETON · segment
  1. State: pkts = Vec::new(); off: u32 = 0, the bytes already covered; psn: u32 = start_psn,
     the PSN of the next packet.                                                              R1
  2. Loop while more than one MTU is left: while len - off > mtu, decreases len - off. A packet
     pushed in the loop is never the last one: push Pkt { op, psn, off, plen: mtu } with op
     First for the first packet and Middle after it, then off = off + mtu. Step the PSN with
     psn = (psn + 1) & 0xFF_FFFF, after a bit_vector assert that this mask is psn_add(psn, 1).  R1 R5
  3. Invariants (the `requires` are not known inside the loop):
       mtu > 0                                     restated, so the measure shrinks            R2
       off < len                                   the guard cannot underflow; a rest is left   R3
       psn == psn_add(start_psn as int, pkts.len() as int)    the next packet's PSN             W1
       where the next packet starts: the last packet pushed ends at off, and the first one
         starts at 0 (with an empty pkts, off is still 0). Work out these formulas.             R4
       every packet so far has plen == mtu, is contiguous with the next one, has its PSN, and
         has its opcode in the "not the last" form:
         forall|k: int| 0 <= k < pkts.len() ==> pkts[k].op == (if k == 0 { … } else { … })      R6
  4. After the loop len - off <= mtu (the negated guard). Push the last packet, with op Only
     if pkts is still empty and Last otherwise, and plen len - off. Return pkts.               R3 R6
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
    Without `mtu > 0`: "decreases not satisfied at end of loop" on the while.
    Without `off < len`: "possible arithmetic underflow/overflow" on len - off in the guard and
      "postcondition not satisfied" on 1 <= pkts[pkts.len() - 1].plen <= mtu. The note "not
      all errors may have been reported" beside them is harmless.
    Without the bit_vector assert: "invariant not satisfied at end of loop body" on the psn
      invariant.
    Without "the last packet pushed ends at off": "invariant not satisfied at end of loop body"
      on the contiguity invariant and "postcondition not satisfied" on the contiguity clause.
    Without the empty case (off == 0 while pkts is empty): "invariant not satisfied at end of
      loop body" on the first-packet invariant and "postcondition not satisfied" on
      pkts[0].off == 0.
    Opcode invariant written as pkts[k].op == opcode(k, pkts.len() as int): "invariant not
      satisfied at end of loop body" on it and "postcondition not satisfied" on the opcode
      clause.
*/
// BEGIN SPEC
fn segment(len: u32, mtu: u32, start_psn: u32) -> (pkts: Vec<Pkt>)
    requires
        1 <= len <= 0x8000_0000,
        mtu == 256 || mtu == 512 || mtu == 1024 || mtu == 2048 || mtu == 4096,
        start_psn < 0x100_0000,
    ensures
        pkts.len() > 0,
        pkts[0].off == 0,
        forall|k: int| 0 <= k < pkts.len() - 1 ==> pkts[k].plen == mtu,
        forall|k: int| 0 <= k < pkts.len() - 1 ==> pkts[k + 1].off == pkts[k].off + pkts[k].plen,
        1 <= pkts[pkts.len() - 1].plen <= mtu,
        pkts[pkts.len() - 1].off + pkts[pkts.len() - 1].plen == len,
        forall|k: int| 0 <= k < pkts.len() ==> pkts[k].psn == psn_add(start_psn as int, k),
        forall|k: int| 0 <= k < pkts.len() ==> pkts[k].op == opcode(k, pkts.len() as int),
// END SPEC
{
    let mut pkts: Vec<Pkt> = Vec::new();
    let mut off: u32 = 0;
    let mut psn: u32 = start_psn;
    // WHY: loop only while MORE than mtu bytes are left, so every packet pushed here is not
    // the last one and its opcode is known (First or Middle).
    while len - off > mtu
        invariant
            off < len,
            mtu > 0,
            psn == psn_add(start_psn as int, pkts.len() as int),
            pkts.len() == 0 ==> off == 0,
            pkts.len() > 0 ==> pkts[0].off == 0,
            // WHY: the pairwise link below cannot reach the next packet without this.
            pkts.len() > 0 ==> pkts[pkts.len() - 1].off + pkts[pkts.len() - 1].plen == off,
            forall|k: int| 0 <= k < pkts.len() ==> pkts[k].plen == mtu,
            forall|k: int| 0 <= k < pkts.len() - 1 ==> pkts[k + 1].off == pkts[k].off + pkts[k].plen,
            forall|k: int| 0 <= k < pkts.len() ==> pkts[k].psn == psn_add(start_psn as int, k),
            forall|k: int| 0 <= k < pkts.len() ==> pkts[k].op == (if k == 0 { Opc::First } else { Opc::Middle }),
        decreases len - off,
    {
        let op = if pkts.len() == 0 { Opc::First } else { Opc::Middle };
        pkts.push(Pkt { op, psn, off, plen: mtu });
        off = off + mtu;
        // WHY: `&` has no arithmetic meaning outside bit_vector; state it about the u32 sum.
        assert((add(psn, 1u32) & 0xFF_FFFF) as int == psn_add(psn as int, 1)) by (bit_vector);
        psn = (psn + 1) & 0xFF_FFFF;
    }
    let op = if pkts.len() == 0 { Opc::Only } else { Opc::Last };
    pkts.push(Pkt { op, psn, off, plen: len - off });
    pkts
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Cut full packets while more than mtu bytes are left (R3, as in W2), and cut the last packet
    after the loop: only there do you know it is the last one (R6). Carry off, the bytes
    covered, and psn, the next PSN (W1).
H2. Invariants: mtu > 0 (R2); off < len (R3); psn tied to pkts.len() (W1); where the next packet
    starts, as two facts plus the empty case (R4); and, for every packet so far, its plen, the
    link to the next one, its PSN and the "not the last" opcode (R6). Step the PSN with a
    bit_vector assert about add(psn, 1u32), not about the int psn + 1 (R5).
H3. invariant off < len, mtu > 0, psn == psn_add(start_psn as int, pkts.len() as int),
        pkts.len() == 0 ==> off == 0, pkts.len() > 0 ==> pkts[0].off == 0,
        pkts.len() > 0 ==> pkts[pkts.len() - 1].off + pkts[pkts.len() - 1].plen == off,
        forall|k: int| 0 <= k < pkts.len() ==> pkts[k].plen == mtu,  (and contiguity, PSN, op)
    body: assert((add(psn, 1u32) & 0xFF_FFFF) as int == psn_add(psn as int, 1)) by (bit_vector);
*/
