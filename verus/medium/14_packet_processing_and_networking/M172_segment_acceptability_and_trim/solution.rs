// M172 | Segment acceptability and trim | 10-15 min | wrapping_sub in two directions, wrapping_add, mod-2^32 forall postcondition with #[trigger], tuple result, case split per RFC table, min via if
// GOAL
//   RFC 9293 §3.10.7.4, the first check on an arriving TCP segment. Subset: sequence numbers
//   only (no RST/SYN/ACK/URG processing, no window scaling; SYN and FIN take no sequence space).
//   Sequence numbers are u32 values that wrap modulo 2^32 (0x1_0000_0000). The receiver expects
//   byte rcv_nxt next (RCV.NXT) and accepts wnd bytes from there (RCV.WND); the segment carries
//   len bytes (SEG.LEN) numbered seq, seq + 1, ... (SEG.SEQ is seq). in_wnd(rn, w, s): byte number
//   s lies in the window of w bytes starting at rn, (s - rn) mod 2^32 < w. acceptable(rn, w, s,
//   len) is the RFC's four-case table: a zero-length segment needs s == rn (zero window) or s in
//   the window; a segment with data is refused by a zero window, and otherwise needs its first
//   or its last byte in the window. Return (ok, skip, keep): ok is that test, and the bytes of the
//   segment that lie in the window are exactly bytes skip .. skip + keep - 1 (byte k is numbered
//   seq + k); the receiver trims the rest. wnd, len < 2^30 (0x4000_0000).
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · check_segment
  1. One offset around the circle: d, how far seq is ahead of rcv_nxt, mod 2^32 (a
     wrapping_sub). Byte k of the segment sits d + k past rcv_nxt (mod 2^32), and it is in the
     window when that offset is below wnd.                                                     R1
  2. ok: the cases of `acceptable`. The first byte's test is d < wnd. The last byte's offset is
     d plus len - 1, wrapping, and `len - 1` is safe only where len > 0 is known. Only a
     zero-length segment needs its own zero-window test (seq == rcv_nxt): with data, both byte
     tests are already false when wnd == 0.                                                    R2
  3. The trim, split on where the segment starts:
       d < wnd: it starts inside the window. Skip nothing; keep up to the window's end,
         wnd - d bytes, but never more than len.                                               R3
       otherwise: it may start BEFORE rcv_nxt (an old retransmission that overlaps new data).
         behind = how far rcv_nxt is ahead of seq, the wrapping_sub the other way round. When
         behind < len, skip those old bytes and keep the rest, but never more than wnd.
         Otherwise no byte is in the window.                                                   R1 R3 W1
  4. Return (ok, skip, keep). The postconditions follow with no assert: wnd, len < 2^30 keep
     every offset within one lap of the circle, so each case has a single wrap at most.       R4
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the second case of
  step 3 (keep nothing whenever d >= wnd): "postcondition not satisfied" on the forall clause.
  Without the cap at len in the first case: "postcondition not satisfied" on `r.1 + r.2 <= len`.
  Without the cap at wnd in the second: "postcondition not satisfied" on the forall clause.
  Without the test behind < len: "possible arithmetic underflow/overflow" on `len - behind`.
  The last byte's offset with a plain `+`: "possible arithmetic underflow/overflow". ok as
  keep > 0 for a segment with data: "postcondition not satisfied" on the r.0 clause.
*/
// BEGIN SPEC
spec fn in_wnd(rn: int, w: int, s: int) -> bool {
    (s - rn) % 0x1_0000_0000 < w
}

spec fn acceptable(rn: int, w: int, s: int, len: int) -> bool {
    if len == 0 {
        if w == 0 { s == rn } else { in_wnd(rn, w, s) }
    } else {
        if w == 0 { false } else { in_wnd(rn, w, s) || in_wnd(rn, w, s + len - 1) }
    }
}

fn check_segment(rcv_nxt: u32, wnd: u32, seq: u32, len: u32) -> (r: (bool, u32, u32))
    requires
        wnd < 0x4000_0000,
        len < 0x4000_0000,
    ensures
        r.0 == acceptable(rcv_nxt as int, wnd as int, seq as int, len as int),
        r.1 + r.2 <= len,
        forall|k: int| 0 <= k < len ==>
            (r.1 <= k < r.1 + r.2 <==> #[trigger] in_wnd(rcv_nxt as int, wnd as int, seq as int + k)),
// END SPEC
{
    let d = seq.wrapping_sub(rcv_nxt);
    let ok = if len == 0 {
        if wnd == 0 { seq == rcv_nxt } else { d < wnd }
    } else if wnd == 0 {
        false
    } else {
        // WHY: the last byte's offset wraps like the first one's; a plain `+` may overflow u32
        d < wnd || d.wrapping_add(len - 1) < wnd
    };
    if d < wnd {
        let room = wnd - d;
        (ok, 0, if len < room { len } else { room })
    } else {
        // WHY: d >= wnd may also mean "starts before rcv_nxt": measure the other way round
        let behind = rcv_nxt.wrapping_sub(seq);
        if behind < len {
            let rest = len - behind;
            (ok, behind, if rest < wnd { rest } else { wnd })
        } else {
            (ok, 0, 0)
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two distances around the circle, one in each direction (R1). ok copies the shape of
    `acceptable`, with a wrapping add for the last byte (R2). The trim is a case split on where
    the segment starts, each case capped by a minimum (R3); W1 is the "starts before" case on a
    16-bit clock.
H2. d = seq - rcv_nxt mod 2^32. Starts inside (d < wnd): skip 0, keep the smaller of len and
    wnd - d. Otherwise behind = rcv_nxt - seq mod 2^32: if behind < len, skip behind and keep the
    smaller of len - behind and wnd; else skip 0, keep 0. No assert is needed (R4).
H3. let d = seq.wrapping_sub(rcv_nxt);
    let ok = if len == 0 { if wnd == 0 { seq == rcv_nxt } else { d < wnd } }
             else if wnd == 0 { false } else { d < wnd || d.wrapping_add(len - 1) < wnd };
    if d < wnd { let room = wnd - d; (ok, 0, if len < room { len } else { room }) }
    else { let behind = rcv_nxt.wrapping_sub(seq);
           if behind < len { let rest = len - behind; (ok, behind, if rest < wnd { rest } else { wnd }) }
           else { (ok, 0, 0) } }
*/
