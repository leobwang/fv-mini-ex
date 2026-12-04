// M185 | Canonical DER length | 10-20 min | frozen X.690 length encoding, attacker-controlled offset, overflow-safe bounds test, && guard order, Option of a tuple, completeness by assert forall, refuting a Seq equality by one entry
// GOAL
//   DER (the Distinguished Encoding Rules of X.690) writes the length n of a value in exactly one
//   way. The subset here: definite lengths n < 65536 only. der_len(n) is that encoding: the short
//   form [n] for n < 128, [0x81, n] for 128 <= n < 256, and [0x82, n / 256, n % 256] (big-endian)
//   for 256 <= n. So der_len(5) == [0x05], der_len(200) == [0x81, 0xC8] and
//   der_len(0x1234) == [0x82, 0x12, 0x34]. der_len_at(buf, off, n) says that the bytes of buf from
//   position off on start with der_len(n). buf and off come from an attacker: buf may end early
//   and off may lie past its end. Return Some((n, k)) only when n < 65536 and the k bytes at off
//   are exactly der_len(n), and None only when no n < 65536 has der_len_at(buf, off, n). So the
//   other BER spellings of a length (indefinite 0x80, non-minimal 0x81 0x05 or 0x82 0x00 0xC8)
//   are rejected, and so are first bytes 0x83 and up, which DER uses only for n >= 65536, outside
//   this subset. One value, one encoding: two parsers cannot disagree on what the bytes say
//   (Bitcoin's BIP66 made strict DER signatures a consensus rule for that reason), and a signature
//   cannot be re-encoded into a second valid byte string (less signature malleability).
//
// GUIDE
//   Entries R1–R5 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · parse_der_len
  1. off is attacker-controlled: wrap the whole parse in `if off < buf.len() { … }` and read
     the first byte b0 = buf[off] inside it. Nothing needs proving for off >= buf.len(): every
     der_len(n) has at least one byte, so none fits there.                                     R1
  2. Short form: if b0 < 0x80, return Some((b0 as usize, 1)). Both Some ensures verify by
     themselves: a 1-byte subrange is compared with der_len(b0) entry by entry.                R3
  3. The two long forms, each one `if` whose condition is a single `&&` chain:
       the first byte           b0 == 0x81  (or 0x82)
       room for the rest        a subtraction from buf.len(), never off + 2 or off + 3         R1
       the minimal form only    the test that rejects 0x81 0x05 (or 0x82 0x00 0xC8)
     in that order, so buf[off + 1] and buf[off + 2] are read only once the room test has
     passed (R2). Return Some((value, 2)) or Some((value, 3)), the value widened to usize.     R3
  4. Every rejection falls through to ONE `None` at the end. Just before it, prove the None
     ensures once, with an assert forall over every n < 65536 with implies (R5), whose body
     is one assert that names the entry der_len(n)[0] (R4). The verifier then splits
     der_len's cases and the path's tests itself.                                            R4, R5
  Checkpoints. Without the assert forall: "postcondition not satisfied" on the None ensures, at
  the final None. With an empty body in the assert forall: "assertion failed" on the assert
  forall. off + 2 <= buf.len() as the room test: "possible arithmetic underflow/overflow" on that
  test. buf[off + 1] tested before the room test: "precondition not met: index in bounds for
  this access". A long form without its minimality test: "postcondition not satisfied" on the
  subrange ensures, at that Some.
*/
// BEGIN SPEC
spec fn der_len(n: nat) -> Seq<u8> {
    if n < 128 {
        seq![n as u8]
    } else if n < 256 {
        seq![0x81u8, n as u8]
    } else {
        seq![0x82u8, (n / 256) as u8, (n % 256) as u8]
    }
}

spec fn der_len_at(buf: Seq<u8>, off: int, n: nat) -> bool {
    off + der_len(n).len() <= buf.len() && buf.subrange(off, off + der_len(n).len()) == der_len(n)
}

fn parse_der_len(buf: &[u8], off: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some((n, k)) ==> n < 65536,
        r matches Some((n, k)) ==> off + k <= buf.len() && buf@.subrange(off as int, off + k) == der_len(n as nat),
        r is None ==> forall|n: nat| n < 65536 ==> !der_len_at(buf@, off as int, n),
// END SPEC
{
    if off < buf.len() {
        let b0 = buf[off];
        if b0 < 0x80 {
            return Some((b0 as usize, 1));
        }
        // WHY: buf.len() - off cannot underflow here; off + 2 could overflow usize.
        if b0 == 0x81 && buf.len() - off >= 2 && buf[off + 1] >= 0x80 {
            return Some((buf[off + 1] as usize, 2));
        }
        if b0 == 0x82 && buf.len() - off >= 3 && buf[off + 1] != 0 {
            return Some((buf[off + 1] as usize * 256 + buf[off + 2] as usize, 3));
        }
    }
    // WHY: mentioning der_len(n)[0] links the subrange equality to the byte buf[off].
    assert forall|n: nat| n < 65536 implies !der_len_at(buf@, off as int, n) by {
        assert(der_len_at(buf@, off as int, n) ==> buf@[off as int] == der_len(n)[0]);
    }
    None
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Accept the three forms with early `return Some(…)` and let every rejection fall through to
    one None at the end (W1 is the same plan for the guide's escape code q). The Some side
    proves itself (R3); the work is the None side (R4, R5).
H2. Room tests are subtractions, made after off < buf.len() is known (R1), and come before the
    reads in the && chain (R2). Minimal forms: after 0x81 the byte must be >= 0x80, after 0x82
    the high byte must be nonzero. For None: assert forall over n < 65536 with implies (R5),
    and in its body one assert that mentions der_len(n)[0] (R4).
H3. Key lines: the two long-form tests, and the one line in the body of the assert forall.
        if b0 == 0x81 && buf.len() - off >= 2 && buf[off + 1] >= 0x80 { … }
        if b0 == 0x82 && buf.len() - off >= 3 && buf[off + 1] != 0 { … }
        assert(der_len_at(buf@, off as int, n) ==> buf@[off as int] == der_len(n)[0]);
*/
