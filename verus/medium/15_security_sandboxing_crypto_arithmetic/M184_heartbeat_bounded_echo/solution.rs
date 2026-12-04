// M184 | Heartbeat echo that trusts no length field | 10-15 min | attacker length field vs record length, exact Some/None boundary, length test before subtraction, big-endian decode, copy loop with subrange invariant, Seq concatenation, Seq::new
// GOAL
//   RFC 6520 heartbeat, the subset behind Heartbleed (CVE-2014-0160). A record rec is
//   type (1 byte) | payload_length (2 bytes, big-endian) | payload | padding (at least 16 bytes).
//   plen(rec) = rec[1] * 256 + rec[2] is the sender's claimed payload length, which an attacker
//   controls. well_formed(rec) says rec is a request (type 1) and the claimed payload plus 16
//   padding bytes fit inside rec. Return Some(the response) exactly when rec is well formed:
//   response(rec) is type 2, the same two length bytes, the payload, then 16 zero bytes (real
//   padding is random; here it is frozen to zeros). Otherwise return None: the RFC discards a
//   request whose claimed length does not fit, and a record of type 2 is a response, which is
//   never answered. The RFC's cap of 16384 bytes on a heartbeat message is left out of this
//   subset. Heartbleed copied plen bytes without comparing plen to the record's real length.
//   The library copies extend_from_slice, append and vstd's slice_to_vec and the bulk fill
//   resize are banned: write the payload copy and the padding as loops.
// BANNED: extend_from_slice, append, slice_to_vec, resize
//
// GUIDE
//   Entries R1–R6 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · heartbeat_response
  1. Reject early, length first: return None if rec.len() < 19 or rec[0] != 1. With `||` the
     read rec[0] is checked knowing the length test failed, so it is in bounds.            R2
  2. Decode the claimed length n from rec[1] and rec[2] in usize with `* 256 +`. It is at
     most 0xFFFF, but nothing says it fits in rec.                                            R3
  3. The Heartbleed check: return None unless 3 header bytes, n payload bytes and 16 padding
     bytes fit in rec.len(). Subtract from rec.len() only after step 1's test. The bound must
     be exact: each `return None` proves !well_formed(rec@), the final Some proves it.        R1
  4. v: a new Vec with the response type 2 and the two length bytes pushed. Then copy loop
     `for i in 0..n` pushing rec[3 + i]. Invariants:
       the bound that keeps rec[3 + i] in range         restated (loop isolation)            R5
       v@ == the 3 header bytes + rec@.subrange(3, 3 + i)     what is pushed so far          R4
  5. Padding loop `for j in 0..16` pushing 0. Invariant: v@ == the 3 header bytes + all n
     payload bytes + Seq::new(j as nat, |k: int| 0u8), the earlier part restated in full.    R6
  6. Return Some(v): the padding invariant at j = 16 is the response. Nothing more to add.
  Checkpoints. Without the step 3 check (Heartbleed): "invariant not satisfied before loop" on
  the restated bound. Drop that invariant too: "precondition not met: index in bounds for this
  access" and "possible arithmetic underflow/overflow" on rec[3 + i], plus "postcondition not
  satisfied" on `r is Some <==> well_formed(rec@)`. With a bound that leaves no room for the
  padding (rec.len() - 3, and the invariant n + 3 <= rec.len()): "postcondition not satisfied"
  on `r is Some <==> well_formed(rec@)`. With rec[0] != 1 tested before the length:
  "precondition not met: index in bounds for this access". Without the restated bound: that
  index error and "possible arithmetic underflow/overflow" on rec[3 + i]. Without the copy
  invariant: "invariant not satisfied before loop" on the padding invariant. Without the
  padding invariant: "postcondition not satisfied" on
  `r is Some ==> r->Some_0@ == response(rec@)`.
*/
// BEGIN SPEC
spec fn plen(rec: Seq<u8>) -> int {
    rec[1] * 256 + rec[2]
}

spec fn well_formed(rec: Seq<u8>) -> bool {
    rec.len() >= 19 && rec[0] == 1 && 3 + plen(rec) + 16 <= rec.len()
}

spec fn response(rec: Seq<u8>) -> Seq<u8> {
    seq![2u8, rec[1], rec[2]] + rec.subrange(3, 3 + plen(rec)) + Seq::new(16, |i: int| 0u8)
}

fn heartbeat_response(rec: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r is Some <==> well_formed(rec@),
        r is Some ==> r->Some_0@ == response(rec@),
// END SPEC
{
    if rec.len() < 19 || rec[0] != 1 {
        return None;
    }
    let n = (rec[1] as usize) * 256 + (rec[2] as usize);
    // WHY: subtract only after rec.len() >= 19 is known; Heartbleed had no such check at all.
    if n > rec.len() - 19 {
        return None;
    }
    let mut v: Vec<u8> = Vec::new();
    v.push(2);
    v.push(rec[1]);
    v.push(rec[2]);
    for i in 0..n
        invariant
            n + 19 <= rec.len(),
            v@ == seq![2u8, rec@[1], rec@[2]] + rec@.subrange(3, 3 + i),
    {
        v.push(rec[3 + i]);
    }
    for j in 0..16
        invariant
            v@ == seq![2u8, rec@[1], rec@[2]] + rec@.subrange(3, 3 + n) + Seq::new(j as nat, |k: int| 0u8),
    {
        v.push(0);
    }
    Some(v)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is the plan for a one-byte length: test the length first (R2), check the claimed length
    against what the record holds (R1), then copy in a loop (R4, R5). Add the header bytes before
    the copy and W2's zero loop after it (R6).
H2. The check is n > rec.len() - 19 after rec.len() >= 19 is known (3 header + 16 padding bytes).
    n = (rec[1] as usize) * 256 + (rec[2] as usize) (R3) is at most 0xFFFF, so n + 19 cannot
    overflow either. The copy loop restates n + 19 <= rec.len() (R5); the padding loop's invariant
    repeats the whole header-and-payload part (R6).
H3. copy loop: invariant n + 19 <= rec.len(),
                         v@ == seq![2u8, rec@[1], rec@[2]] + rec@.subrange(3, 3 + i),
    padding loop: invariant
        v@ == seq![2u8, rec@[1], rec@[2]] + rec@.subrange(3, 3 + n) + Seq::new(j as nat, |k: int| 0u8),
*/
