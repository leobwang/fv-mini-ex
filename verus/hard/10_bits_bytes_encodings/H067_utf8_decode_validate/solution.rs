// H067 | UTF-8 decode with validation | 1-1.5 h | decoder soundness and completeness, lemma with a forall ensures, assert forall over a code point, prefix element facts, by (bit_vector) with requires, mask and shift assembly [R30]
// GOAL
//   UTF-8 (RFC 3629, shortest form only) writes a Unicode scalar value c in 1 to 4 bytes.
//   is_scalar(c): c <= 0x10FFFF and c is not a surrogate (0xD800..=0xDFFF). utf8(c) is the
//   encoding, frozen as in E108: 1 byte below 0x80, 2 below 0x800, 3 below 0x1_0000, else 4. The
//   lead byte is a prefix (none, 0xC0, 0xE0, 0xF0) plus the high bits of c; each continuation
//   byte is 0x80 plus the next 6 bits. Check value (given, proved): utf8(0x20AC) == [0xE2, 0x82,
//   0xAC], the euro sign.
//   utf8_decode(s) reads one character from the front of arbitrary bytes s. Sound: a result
//   Some((c, n)) means c is a scalar and the first n bytes of s are exactly utf8(c). Complete:
//   whenever s starts with utf8(c) for a scalar c, the result is Some((c, utf8(c).len())). Together
//   these force None on empty or truncated input, stray continuation bytes, the lead bytes 0xC0,
//   0xC1 and 0xF5..=0xFF, overlong forms (a value written with more bytes than it needs),
//   surrogates and values above 0x10FFFF.
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · utf8_decode
  1. The reverse bridges first: the milestones lemma_dec2, lemma_dec3 and lemma_dec4 below. Each
     takes the bytes of a k-byte form and the decoder's c, assembled with masks and shifts (the
     lead byte's payload bits, then 6 bits of each continuation byte, each shifted into place),
     and says: c is the spec's sum of digits, and when c lies in the k-byte range (always, for
     k = 2), c is a scalar and utf8(c) is exactly those bytes. Each body is ONE
     `assert(<goal>) by (bit_vector)` (R1). In lemma_dec2 and lemma_dec3 the goal is
     `c == <the sum>`, and the utf8 arm then follows by itself. In lemma_dec4 the goal is the sum
     AND the four digits utf8 reads, all joined with &&: `c / 262144 == b0 - 0xF0`,
     `(c / 4096) % 64 == b1 - 0x80`, `(c / 64) % 64 == b2 - 0x80`, `c % 64 == b3 - 0x80`. With the
     sum alone ./check reports the resource limit exceeded on lemma_dec4 (your rlimit is 10; in
     the finished file the lemma needs about 40). In spec
     code `-`, `+` and `*` are on int, while `&`, `|`, `<<` and `as u32` stay machine integers;
     the solver takes both in one assert. Its requires, one hypothesis per line (k + 1 lines:
     3, 4, 5), copied from the lemma's own requires:
       hypothesis                               why                                        entry
       the lead byte's band: 0xC2..=0xDF (2),    b0 & 0x1F == b0 - 0xC0 holds on 0xC0..=0xDF R1
         0xE0..=0xEF (3), 0xF0..=0xF4 (4)        (0x0F: 0xE0..=0xEF; 0x07: 0xF0..=0xF7); the
                                                 bounds 0xC2 and 0xF4 serve the ensures, not
                                                 the mask
       each continuation byte in 0x80..=0xBF     b & 0x3F == b - 0x80 exactly there          R1
       the definition of c                       what the `let` computed                     R1
  2. The completeness bridge: the milestone lemma_complete(s). Its ensures is a forall over every
     scalar c whose encoding starts s, and decodes_to(s, c) (given with it) says what the bytes
     then tell: s[0] fixes utf8(c).len(), the next bytes are continuation bytes, and c is the sum
     of their digits. Prove it with one `assert forall|c: u32| … implies decodes_to(s, c) by { … }`
     whose block states the prefix's bytes one by one: `#[trigger] s[i] == utf8(c)[i]` for every
     i < utf8(c).len() (without the #[trigger] it still verifies, plus a low-confidence trigger
     note). The rest is arithmetic the verifier does alone.                                  R2
  3. utf8_decode: call lemma_complete(s@) once, first thing, in a proof block. Its forall then
     covers the completeness clause at every return below, Some or None.                       R3
  4. Branch on b0 = s[0]. Below 0x80: Some((b0 as u32, 1)). 0x80..=0xC1 (a continuation byte, or
     a lead whose 2-byte forms are all overlong) and 0xF5..=0xFF (past U+10FFFF): None. Then
     0xC2..=0xDF, 0xE0..=0xEF, 0xF0..=0xF4 for 2, 3 and 4 bytes. In each: None when s is too
     short or a continuation byte is outside 0x80..=0xBF; assemble c with masks and shifts; call
     lemma_dec_k in a proof block (R4); reject by value (3 bytes: c < 0x800, the overlong forms,
     or a surrogate; 4 bytes: c < 0x1_0000 or c > 0x10FFFF); return Some((c, k)).         R4 W1
  Checkpoints. Try them on a copy with `tools/check-file <copy>`: plain ./check prints the last 25
  lines and only the message and location of each earlier error. Without the lemma_complete call:
  "postcondition not satisfied" on the forall (completeness) clause, at
  `return Some((b0 as u32, 1))` and at a `return None`. Without the lemma_dec2 call: "postcondition
  not satisfied" on both clauses, with ✘ `is_scalar(c)` and ✘ `n == utf8(c).len()`. Without the
  lemma_dec4 call the result depends on the decoder's shape: with early returns and the 4-byte case
  last, "postcondition not satisfied" on the soundness clause at `Some((c, 4))` and on the forall
  clause at the 4-byte value test's `return None`; with the three multi-byte cases as one if / else
  if / else, "Resource limit (rlimit) exceeded" on utf8_decode plus "postcondition not satisfied" on
  the forall clause. Without the 3-byte value test: "postcondition not satisfied" on the
  `r matches Some` (soundness) clause: E0 80 80 would decode to 0, an overlong form. Without the
  0x80..=0xC1 / 0xF5.. test: "precondition not satisfied" on the lemma_dec2 and lemma_dec4 calls.
  Without the element facts in lemma_complete: "assertion failed" on its `assert forall`. Without
  any one requires line of a bit_vector assert: "bitvector assertion not satisfied". With
  `c == <the sum>` alone in lemma_dec4: "Resource limit (rlimit) exceeded" on lemma_dec4. With an
  empty lemma_dec_k body: "postcondition not satisfied" on `c == …` and the clauses after it.
*/
// BEGIN SPEC
spec fn is_scalar(c: u32) -> bool {
    c <= 0x10FFFF && !(0xD800 <= c <= 0xDFFF)
}

spec fn utf8(c: u32) -> Seq<u8> {
    if c < 0x80 {
        seq![c as u8]
    } else if c < 0x800 {
        seq![(0xC0 + c / 64) as u8, (0x80 + c % 64) as u8]
    } else if c < 0x1_0000 {
        seq![(0xE0 + c / 4096) as u8, (0x80 + (c / 64) % 64) as u8, (0x80 + c % 64) as u8]
    } else {
        seq![
            (0xF0 + c / 262144) as u8,
            (0x80 + (c / 4096) % 64) as u8,
            (0x80 + (c / 64) % 64) as u8,
            (0x80 + c % 64) as u8,
        ]
    }
}

proof fn utf8_check_value()
    ensures utf8(0x20AC) == seq![0xE2u8, 0x82u8, 0xACu8],
{
    assert(utf8(0x20AC) == seq![0xE2u8, 0x82u8, 0xACu8]) by (compute);
}

fn utf8_decode(s: &[u8]) -> (r: Option<(u32, usize)>)
    ensures
        r matches Some((c, n)) ==> is_scalar(c) && n == utf8(c).len() && n <= s.len()
            && s@.subrange(0, n as int) == utf8(c),
        forall|c: u32| is_scalar(c) && #[trigger] utf8(c).len() <= s.len()
            && s@.subrange(0, utf8(c).len() as int) == utf8(c) ==> r == Some((c, utf8(c).len() as usize)),
// END SPEC
{
    // WHY: the forall it ensures stays known below and serves the completeness clause at every return.
    proof { lemma_complete(s@); }
    if s.len() == 0 {
        return None;
    }
    let b0 = s[0];
    if b0 < 0x80 {
        return Some((b0 as u32, 1));
    }
    if b0 < 0xC2 || b0 > 0xF4 {
        return None;
    }
    if b0 < 0xE0 {
        if s.len() < 2 || s[1] < 0x80 || s[1] > 0xBF { return None; }
        let b1 = s[1];
        let c: u32 = ((b0 & 0x1F) as u32) << 6 | (b1 & 0x3F) as u32;
        proof { lemma_dec2(b0, b1, c); }
        Some((c, 2))
    } else if b0 < 0xF0 {
        if s.len() < 3 || s[1] < 0x80 || s[1] > 0xBF || s[2] < 0x80 || s[2] > 0xBF { return None; }
        let b1 = s[1];
        let b2 = s[2];
        let c: u32 = ((b0 & 0x0F) as u32) << 12 | ((b1 & 0x3F) as u32) << 6 | (b2 & 0x3F) as u32;
        proof { lemma_dec3(b0, b1, b2, c); }
        // WHY: the bytes alone do not rule these out: E0 80 80 assembles to 0 (overlong), ED A0 80
        // to the surrogate 0xD800.
        if c < 0x800 || (0xD800 <= c && c <= 0xDFFF) { return None; }
        Some((c, 3))
    } else {
        if s.len() < 4 || s[1] < 0x80 || s[1] > 0xBF || s[2] < 0x80 || s[2] > 0xBF || s[3] < 0x80
            || s[3] > 0xBF {
            return None;
        }
        let b1 = s[1];
        let b2 = s[2];
        let b3 = s[3];
        let c: u32 = ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3F) as u32) << 12 | ((b2 & 0x3F) as u32) << 6
            | (b3 & 0x3F) as u32;
        proof { lemma_dec4(b0, b1, b2, b3, c); }
        if c < 0x1_0000 || c > 0x10FFFF { return None; }
        Some((c, 4))
    }
}

// MILESTONE (optional: change or delete; lemma_complete uses decodes_to)
// What the bytes of s say about a scalar c whose encoding starts s.
spec fn decodes_to(s: Seq<u8>, c: u32) -> bool {
    &&& s[0] < 0x80 || 0xC2 <= s[0] <= 0xF4
    &&& s[0] < 0x80 ==> utf8(c).len() == 1 && c == s[0]
    &&& 0xC2 <= s[0] <= 0xDF ==> utf8(c).len() == 2 && 0x80 <= s[1] <= 0xBF
        && c == (s[0] - 0xC0) * 64 + (s[1] - 0x80)
    &&& 0xE0 <= s[0] <= 0xEF ==> utf8(c).len() == 3 && 0x80 <= s[1] <= 0xBF && 0x80 <= s[2] <= 0xBF
        && c == (s[0] - 0xE0) * 4096 + (s[1] - 0x80) * 64 + (s[2] - 0x80)
    &&& 0xF0 <= s[0] <= 0xF4 ==> utf8(c).len() == 4 && 0x80 <= s[1] <= 0xBF && 0x80 <= s[2] <= 0xBF
        && 0x80 <= s[3] <= 0xBF
        && c == (s[0] - 0xF0) * 262144 + (s[1] - 0x80) * 4096 + (s[2] - 0x80) * 64 + (s[3] - 0x80)
}

proof fn lemma_complete(s: Seq<u8>)
    ensures
        forall|c: u32| is_scalar(c) && #[trigger] utf8(c).len() <= s.len()
            && s.subrange(0, utf8(c).len() as int) == utf8(c) ==> decodes_to(s, c),
{
    assert forall|c: u32| is_scalar(c) && #[trigger] utf8(c).len() <= s.len()
        && s.subrange(0, utf8(c).len() as int) == utf8(c) implies decodes_to(s, c) by {
        // WHY: the goal mentions s[0], s[1], … but never utf8(c)[i], so the prefix equality alone
        // gives no byte; this forall creates the terms.
        assert forall|i: int| 0 <= i < utf8(c).len() implies #[trigger] s[i] == utf8(c)[i] by {}
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_dec2(b0: u8, b1: u8, c: u32)
    requires
        0xC2 <= b0 <= 0xDF,
        0x80 <= b1 <= 0xBF,
        c == ((b0 & 0x1F) as u32) << 6 | (b1 & 0x3F) as u32,
    ensures
        c == (b0 - 0xC0) * 64 + (b1 - 0x80),
        is_scalar(c),
        utf8(c) == seq![b0, b1],
{
    assert(c == (b0 - 0xC0) * 64 + (b1 - 0x80)) by (bit_vector)
        requires
            0xC2 <= b0 <= 0xDF,
            0x80 <= b1 <= 0xBF,
            c == ((b0 & 0x1F) as u32) << 6 | (b1 & 0x3F) as u32,
    ;
}

// MILESTONE (optional: change or delete)
proof fn lemma_dec3(b0: u8, b1: u8, b2: u8, c: u32)
    requires
        0xE0 <= b0 <= 0xEF,
        0x80 <= b1 <= 0xBF,
        0x80 <= b2 <= 0xBF,
        c == ((b0 & 0x0F) as u32) << 12 | ((b1 & 0x3F) as u32) << 6 | (b2 & 0x3F) as u32,
    ensures
        c == (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80),
        0x800 <= c && !(0xD800 <= c <= 0xDFFF) ==> is_scalar(c) && utf8(c) == seq![b0, b1, b2],
{
    assert(c == (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) by (bit_vector)
        requires
            0xE0 <= b0 <= 0xEF,
            0x80 <= b1 <= 0xBF,
            0x80 <= b2 <= 0xBF,
            c == ((b0 & 0x0F) as u32) << 12 | ((b1 & 0x3F) as u32) << 6 | (b2 & 0x3F) as u32,
    ;
}

// MILESTONE (optional: change or delete)
proof fn lemma_dec4(b0: u8, b1: u8, b2: u8, b3: u8, c: u32)
    requires
        0xF0 <= b0 <= 0xF4,
        0x80 <= b1 <= 0xBF,
        0x80 <= b2 <= 0xBF,
        0x80 <= b3 <= 0xBF,
        c == ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3F) as u32) << 12 | ((b2 & 0x3F) as u32) << 6
            | (b3 & 0x3F) as u32,
    ensures
        c == (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80),
        0x1_0000 <= c <= 0x10FFFF ==> is_scalar(c) && utf8(c) == seq![b0, b1, b2, b3],
{
    // WHY: the four digit facts after the sum hand utf8's `/` and `%` their values directly;
    // with the sum alone this lemma exceeds the resource limit: in this file it needs about
    // rlimit 40 (measured: fails at 35, passes at 40), against the learner's 10 and the strict 5.
    assert(c == (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
        && c / 262144 == b0 - 0xF0 && (c / 4096) % 64 == b1 - 0x80 && (c / 64) % 64 == b2 - 0x80
        && c % 64 == b3 - 0x80) by (bit_vector)
        requires
            0xF0 <= b0 <= 0xF4,
            0x80 <= b1 <= 0xBF,
            0x80 <= b2 <= 0xBF,
            0x80 <= b3 <= 0xBF,
            c == ((b0 & 0x07) as u32) << 18 | ((b1 & 0x3F) as u32) << 12 | ((b2 & 0x3F) as u32) << 6
                | (b3 & 0x3F) as u32,
    ;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two directions, two kinds of bridge. Soundness: before each Some((c, k)), a lemma saying
    utf8(c) is exactly the k bytes read (R4, with R1 inside). Completeness: one lemma whose
    ensures is a forall over every scalar whose encoding starts s, called once at the top (R3),
    proved from the prefix's bytes (R2). W1 is the whole pattern for UTF-16.
H2. lemma_dec_k: one bit_vector assert of `c == <sum>`, its requires the lead band, each
    continuation band and c's definition (R1). lemma_dec4's assert also states the four digits
    utf8 reads (`c / 262144 == b0 - 0xF0 && (c / 4096) % 64 == b1 - 0x80 && …`): with the sum
    alone it exceeds the resource limit. lemma_complete: an `assert forall|c: u32| …
    implies decodes_to(s, c) by { … }` with the bytes of the prefix inside (R2). utf8_decode:
    `proof { lemma_complete(s@); }` first (R3), then the lead-byte branches, a lemma_dec_k call
    before each Some (R4), and the value tests that reject overlong forms, surrogates and values
    past U+10FFFF after assembling c.
H3. lemma_dec2:      assert(c == (b0 - 0xC0) * 64 + (b1 - 0x80)) by (bit_vector)
                         requires 0xC2 <= b0 <= 0xDF, 0x80 <= b1 <= 0xBF,
                         c == ((b0 & 0x1F) as u32) << 6 | (b1 & 0x3F) as u32, ;
    lemma_dec4:      assert(c == (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64
                         + (b3 - 0x80) && c / 262144 == b0 - 0xF0 && (c / 4096) % 64 == b1 - 0x80
                         && (c / 64) % 64 == b2 - 0x80 && c % 64 == b3 - 0x80) by (bit_vector)
                         requires <its five requires lines, as in lemma_dec4>, ;
    lemma_complete:  assert forall|c: u32| is_scalar(c) && #[trigger] utf8(c).len() <= s.len()
                         && s.subrange(0, utf8(c).len() as int) == utf8(c) implies decodes_to(s, c) by {
                         assert forall|i: int| 0 <= i < utf8(c).len()
                             implies #[trigger] s[i] == utf8(c)[i] by {}
                     }
    utf8_decode, the 3-byte branch:
        if s.len() < 3 || s[1] < 0x80 || s[1] > 0xBF || s[2] < 0x80 || s[2] > 0xBF { return None; }
        let b1 = s[1];
        let b2 = s[2];
        let c: u32 = ((b0 & 0x0F) as u32) << 12 | ((b1 & 0x3F) as u32) << 6 | (b2 & 0x3F) as u32;
        proof { lemma_dec3(b0, b1, b2, c); }
        if c < 0x800 || (0xD800 <= c && c <= 0xDFFF) { return None; }
        Some((c, 3))
*/
