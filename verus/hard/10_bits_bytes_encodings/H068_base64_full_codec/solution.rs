// H068 | Base64 with padding | 1.5-2 h | recursive Seq spec, induction from the front, hide, completeness at None exits, injectivity, ghost counter, by (bit_vector)
// GOAL
//   Canonical Base64 decoding (RFC 4648 §4: standard alphabet, '=' padding) of whole buffers.
//   From the medium: b64_char(v) maps a 6-bit value v (a sextet) to the alphabet 'A'-'Z', 'a'-'z',
//   '0'-'9', '+', '/'; is_b64(c) says c is one of those 64 characters; enc_group(b0, b1, b2) is
//   the 4 characters of the 24-bit number n = b0 * 65536 + b1 * 256 + b2 (bit 0 = least
//   significant), sextets most significant first. New: b64(s) encodes bytes s from the front. 3 or
//   more bytes: enc_group of the first three, then b64 of the rest. A 2-byte tail: the first 3
//   characters of enc_group(s[0], s[1], 0), then '=' (0x3D). A 1-byte tail: the first 2 of
//   enc_group(s[0], 0, 0), then "==". No bytes: nothing. The pad bits are the low bits of the last
//   sextet before '=' that no byte fills: canonical text has them 0, so "QR==" is rejected and
//   "QQ==" is "A".
//   b64_decode takes ANY bytes t: it returns Some(v) only when b64(v) == t (sound), and Some(v)
//   for every v with b64(v) == t (complete), so it must reject a bad length, a character outside
//   the alphabet, a misplaced '=' and nonzero pad bits. decode_last_group is the same contract
//   for the 4 characters of a last group (1-3 bytes).
//   Check values (given, proved): b64("fo") == "Zm8=", b64("foob") == "Zm9vYg==",
//   b64("foobar") == "Zm9vYmFy" (RFC 4648 §10). The group codec and lemma_group_chars are GIVEN.
//
// GUIDE
//   Entries R1–R9 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON: the order in which those entries and the four
//   milestones are used. Work top to bottom: each milestone sits above the SKELETON that plans it.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn b64_char(v: u8) -> u8 {
    if v < 26 {
        (0x41 + v) as u8
    } else if v < 52 {
        (0x61 + (v - 26)) as u8
    } else if v < 62 {
        (0x30 + (v - 52)) as u8
    } else if v == 62 {
        0x2B
    } else {
        0x2F
    }
}

spec fn is_b64(c: u8) -> bool {
    (0x41 <= c <= 0x5A) || (0x61 <= c <= 0x7A) || (0x30 <= c <= 0x39) || c == 0x2B || c == 0x2F
}

spec fn enc_group(b0: u8, b1: u8, b2: u8) -> (u8, u8, u8, u8) {
    let n = b0 * 65536 + b1 * 256 + b2;
    (
        b64_char((n / 262144) as u8),
        b64_char(((n / 4096) % 64) as u8),
        b64_char(((n / 64) % 64) as u8),
        b64_char((n % 64) as u8),
    )
}

spec fn b64(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() >= 3 {
        let g = enc_group(s[0], s[1], s[2]);
        seq![g.0, g.1, g.2, g.3] + b64(s.subrange(3, s.len() as int))
    } else if s.len() == 2 {
        let g = enc_group(s[0], s[1], 0);
        seq![g.0, g.1, g.2, 0x3Du8]
    } else if s.len() == 1 {
        let g = enc_group(s[0], 0, 0);
        seq![g.0, g.1, 0x3Du8, 0x3Du8]
    } else {
        Seq::empty()
    }
}

proof fn b64_check_value()
    ensures
        b64(seq![0x66u8, 0x6F]) == seq![0x5Au8, 0x6D, 0x38, 0x3D],
        b64(seq![0x66u8, 0x6F, 0x6F, 0x62]) == seq![0x5Au8, 0x6D, 0x39, 0x76, 0x59, 0x67, 0x3D, 0x3D],
        b64(seq![0x66u8, 0x6F, 0x6F, 0x62, 0x61, 0x72]) == seq![0x5Au8, 0x6D, 0x39, 0x76, 0x59, 0x6D, 0x46, 0x79],
{
    assert(b64(seq![0x66u8, 0x6F]) == seq![0x5Au8, 0x6D, 0x38, 0x3D]) by (compute);
    assert(b64(seq![0x66u8, 0x6F, 0x6F, 0x62]) == seq![0x5Au8, 0x6D, 0x39, 0x76, 0x59, 0x67, 0x3D, 0x3D]) by (compute);
    assert(b64(seq![0x66u8, 0x6F, 0x6F, 0x62, 0x61, 0x72]) == seq![0x5Au8, 0x6D, 0x39, 0x76, 0x59, 0x6D, 0x46, 0x79]) by (compute);
}
// END SPEC

// ---- GIVEN: the Base64 group codec of the medium, already verified. Use it as it is. --------
// encode_group returns enc_group of three bytes. decode_group takes any 4 bytes: Some((b0, b1,
// b2)) whose enc_group is exactly those 4 characters, and None exactly when one of them is not in
// the alphabet ('=' is not). Their ensures are all the rest of the file knows about them.

fn sextet_char(v: u8) -> (c: u8)
    requires
        v < 64,
    ensures
        c == b64_char(v),
{
    if v < 26 {
        0x41 + v
    } else if v < 52 {
        0x61 + (v - 26)
    } else if v < 62 {
        0x30 + (v - 52)
    } else if v == 62 {
        0x2B
    } else {
        0x2F
    }
}

fn char_sextet(c: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> v < 64 && b64_char(v) == c,
        r is None <==> !is_b64(c),
{
    if 0x41 <= c && c <= 0x5A {
        Some(c - 0x41)
    } else if 0x61 <= c && c <= 0x7A {
        Some(c - 0x61 + 26)
    } else if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30 + 52)
    } else if c == 0x2B {
        Some(62)
    } else if c == 0x2F {
        Some(63)
    } else {
        None
    }
}

fn encode_group(b0: u8, b1: u8, b2: u8) -> (r: (u8, u8, u8, u8))
    ensures
        r == enc_group(b0, b1, b2),
{
    let n: u32 = ((b0 as u32) << 16) | ((b1 as u32) << 8) | (b2 as u32);
    assert(n == b0 * 65536 + b1 * 256 + b2 && n >> 18 == n / 262144 && (n >> 12) & 63 == (n / 4096) % 64
        && (n >> 6) & 63 == (n / 64) % 64 && n & 63 == n % 64) by (bit_vector)
        requires
            n == ((b0 as u32) << 16) | ((b1 as u32) << 8) | (b2 as u32),
            ;
    (
        sextet_char((n >> 18) as u8),
        sextet_char(((n >> 12) & 63) as u8),
        sextet_char(((n >> 6) & 63) as u8),
        sextet_char((n & 63) as u8),
    )
}

fn decode_group(c0: u8, c1: u8, c2: u8, c3: u8) -> (r: Option<(u8, u8, u8)>)
    ensures
        r matches Some(t) ==> enc_group(t.0, t.1, t.2) == (c0, c1, c2, c3),
        r is None <==> !(is_b64(c0) && is_b64(c1) && is_b64(c2) && is_b64(c3)),
{
    let v0 = char_sextet(c0)?;
    let v1 = char_sextet(c1)?;
    let v2 = char_sextet(c2)?;
    let v3 = char_sextet(c3)?;
    let n: u32 = ((v0 as u32) << 18) | ((v1 as u32) << 12) | ((v2 as u32) << 6) | (v3 as u32);
    assert(n >> 16 < 256 && (n >> 8) & 0xFF < 256 && n & 0xFF < 256
        && (n >> 16) * 65536 + ((n >> 8) & 0xFF) * 256 + (n & 0xFF) == n
        && n / 262144 == v0 && (n / 4096) % 64 == v1 && (n / 64) % 64 == v2 && n % 64 == v3) by (bit_vector)
        requires
            n == ((v0 as u32) << 18) | ((v1 as u32) << 12) | ((v2 as u32) << 6) | (v3 as u32),
            v0 < 64,
            v1 < 64,
            v2 < 64,
            v3 < 64,
            ;
    Some(((n >> 16) as u8, ((n >> 8) & 0xFF) as u8, (n & 0xFF) as u8))
}

// Facts about the characters of one group: all 4 are in the alphabet, and a zero byte puts an
// 'A' (0x41, sextet 0) where the padding '=' goes. A function that hides enc_group (R3) gets
// them only through calls of this lemma, at the arguments it names.
proof fn lemma_group_chars(a: u8, b: u8, c: u8)
    ensures
        is_b64(enc_group(a, b, c).0),
        is_b64(enc_group(a, b, c).1),
        is_b64(enc_group(a, b, c).2),
        is_b64(enc_group(a, b, c).3),
        enc_group(a, b, 0).3 == 0x41,
        enc_group(a, 0, 0).2 == 0x41,
{
    assert((a * 65536 + b * 256) % 64 == 0 && ((a * 65536) / 64) % 64 == 0) by (bit_vector);
}

// MILESTONE (optional: change or delete)
proof fn lemma_b64_rest(v: Seq<u8>, k: int)
    requires
        0 <= k,
        3 * k <= v.len(),
    ensures
        b64(v).len() == 4 * ((v.len() + 2) / 3),
        b64(v).subrange(4 * k, b64(v).len() as int) == b64(v.subrange(3 * k, v.len() as int)),
    decreases v.len(),
{
    hide(enc_group);
    if v.len() >= 3 {
        let w = v.subrange(3, v.len() as int);
        let j = if k > 0 { k - 1 } else { 0 };
        lemma_b64_rest(w, j);
        if k > 0 {
            assert(w.subrange(3 * j, w.len() as int) =~= v.subrange(3 * k, v.len() as int));
        }
    }
    if k == 0 {
        assert(v.subrange(0, v.len() as int) =~= v);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_enc_group_injective(a: u8, b: u8, c: u8, x: u8, y: u8, z: u8)
    requires
        enc_group(a, b, c) == enc_group(x, y, z),
    ensures
        a == x && b == y && c == z,
{
    assert(a == x && b == y && c == z) by (bit_vector)
        requires
            (a * 65536 + b * 256 + c) / 262144 == (x * 65536 + y * 256 + z) / 262144,
            ((a * 65536 + b * 256 + c) / 4096) % 64 == ((x * 65536 + y * 256 + z) / 4096) % 64,
            ((a * 65536 + b * 256 + c) / 64) % 64 == ((x * 65536 + y * 256 + z) / 64) % 64,
            (a * 65536 + b * 256 + c) % 64 == (x * 65536 + y * 256 + z) % 64,
            ;
}

// MILESTONE (optional: change or delete)
proof fn lemma_b64_injective(u: Seq<u8>, v: Seq<u8>)
    requires
        b64(u) == b64(v),
    ensures
        u == v,
    decreases u.len(),
{
    hide(enc_group);
    lemma_b64_rest(u, 0);
    lemma_b64_rest(v, 0);
    let t = b64(u);
    if u.len() >= 3 && v.len() >= 3 {
        assert(t[0] == enc_group(u[0], u[1], u[2]).0 && t[1] == enc_group(u[0], u[1], u[2]).1
            && t[2] == enc_group(u[0], u[1], u[2]).2 && t[3] == enc_group(u[0], u[1], u[2]).3);
        assert(t[0] == enc_group(v[0], v[1], v[2]).0 && t[1] == enc_group(v[0], v[1], v[2]).1
            && t[2] == enc_group(v[0], v[1], v[2]).2 && t[3] == enc_group(v[0], v[1], v[2]).3);
        lemma_enc_group_injective(u[0], u[1], u[2], v[0], v[1], v[2]);
        assert(b64(u.subrange(3, u.len() as int)) =~= t.subrange(4, t.len() as int));
        assert(b64(v.subrange(3, v.len() as int)) =~= t.subrange(4, t.len() as int));
        lemma_b64_injective(u.subrange(3, u.len() as int), v.subrange(3, v.len() as int));
        assert(u =~= u.subrange(0, 3) + u.subrange(3, u.len() as int));
        assert(v =~= v.subrange(0, 3) + v.subrange(3, v.len() as int));
        assert(u.subrange(0, 3) =~= v.subrange(0, 3));
    } else if u.len() >= 3 {
        // v has 1 or 2 bytes: its character 3 is '=', while u's is in the alphabet
        lemma_group_chars(u[0], u[1], u[2]);
    } else if v.len() >= 3 {
        lemma_group_chars(v[0], v[1], v[2]);
    } else if u.len() == 2 && v.len() == 2 {
        lemma_group_chars(u[0], u[1], 0);
        lemma_group_chars(v[0], v[1], 0);
        lemma_enc_group_injective(u[0], u[1], 0, v[0], v[1], 0);
        assert(u =~= v);
    } else if u.len() == 1 && v.len() == 1 {
        lemma_group_chars(u[0], 0, 0);
        lemma_group_chars(v[0], 0, 0);
        lemma_enc_group_injective(u[0], 0, 0, v[0], 0, 0);
        assert(u =~= v);
    } else if u.len() == 0 || v.len() == 0 {
        assert(u =~= v);
    } else if u.len() == 2 {
        // v has 1 byte: its character 2 is '=', while u's is in the alphabet
        lemma_group_chars(u[0], u[1], 0);
    } else {
        lemma_group_chars(v[0], v[1], 0);
    }
}

/* SKELETON · decode_last_group
  0. Milestones first: the three above, in file order. (lemma_group_chars is GIVEN: the
     alphabet and 'A' facts.)
     lemma_b64_rest(v, k), for 3 * k <= v.len(): b64(v) has 4 * ((v.len() + 2) / 3)
       characters, and after the first 4 * k of them comes exactly b64(v.subrange(3 * k, ..)).
       First line hide(enc_group); (R3). Induction on v (R1) with the recursive call at
       (v.subrange(3, ..), k - 1), or k = 0 when k is 0; one `=~=` for the subrange of the
       subrange (R2), and for k == 0 one `=~=` saying v.subrange(0, v.len()) is v.
     lemma_enc_group_injective: one bit_vector assert of `a == x && b == y && c == z`. Its
       requires (exactly 4): the 4 sextet equalities, enc_group's `/` and `%` expressions on
       (a, b, c) against the same on (x, y, z), one line each, written straight on the u8
       parameters (in spec code `*` and `+` give int, so nothing overflows). No helper lemma
       about b64_char is needed: the ordinary solver proves each requires line from the
       lemma's own requires by itself (measured: the bit_vector assert is the lemma's whole
       body). No hide here: those lines need enc_group's body. (Its empty stub reports
       "Resource limit (rlimit) exceeded", not a postcondition; the assert ends that.)
     lemma_b64_injective(u, v): b64(u) == b64(v) ==> u == v, induction on u (R5). First line
       hide(enc_group); (R3), then both lengths from lemma_b64_rest(u, 0) and (v, 0). The
       nine length pairs (0, 1, 2 or 3+ bytes on each side, 0 against anything at once) fit
       in eight if / else if branches, in this order. Each lemma_group_chars call takes the
       bytes of the short side padded with 0, exactly as b64 does:
         u.len() >= 3 && v.len() >= 3: assert t[0..3] against enc_group(u[0], u[1], u[2]),
           and the same for v (both sides named), so lemma_enc_group_injective gives the
           first 3 bytes; the text after 4 characters is b64 of either tail (`=~=`, R5), so
           the recursive call gives the tails; then u =~= u.subrange(0, 3) + tail, the same
           for v, and u.subrange(0, 3) =~= v.subrange(0, 3).
         u.len() >= 3 (v has 1 or 2): lemma_group_chars(u[0], u[1], u[2]) alone: character 3
           is in the alphabet for u and '=' for v.
         v.len() >= 3: the same with v.
         both 2: lemma_group_chars(u[0], u[1], 0), the same for v,
           lemma_enc_group_injective(u[0], u[1], 0, v[0], v[1], 0), u =~= v.
         both 1: the same at (u[0], 0, 0) and (v[0], 0, 0).
         u.len() == 0 || v.len() == 0: u =~= v alone (the lengths force both to be 0).
         u.len() == 2 (v has 1): lemma_group_chars(u[0], u[1], 0) alone: character 2.
         else (u 1, v 2): lemma_group_chars(v[0], v[1], 0) alone.
     The hide in lemma_b64_rest and lemma_b64_injective, unlike in the guide's R2, is what the
     proofs planned here need (measured: each of them, complete but for its hide, gives
     "function body check: Resource limit (rlimit) exceeded"). A proof with other steps can
     get through without it (one learner's lemma_b64_rest, with one more `=~=` relating
     b64(v).subrange(4 * k, ..) to b64(r).subrange(4 * (k - 1), ..), did), so read it as a
     margin to keep, not a law. The empty stub of lemma_b64_rest shows that same error on the
     first run; with the hide as its only line it shows the two postconditions instead.
  1. hide(enc_group);. Not needed for decode_last_group to go through, but with it a missing step
     shows as a failed assertion instead of "rlimit exceeded".                               R3
  2. Three cases on the padding, in exec code: c3 != 0x3D (3 bytes); c3 == 0x3D but
     c2 != 0x3D (2 bytes); both 0x3D (1 byte). Any other '=' is left to decode_group, which
     rejects it.
  3. In each case call decode_group with every '=' replaced by 'A' (0x41, sextet 0), and check
     the pad bits: the bytes that the padding drops must be 0 (b2 for 2 bytes, b1 and b2 for
     1). Test the Option with d.is_none() || d.unwrap().2 != 0 (R7), then push the bytes kept.
  4. Each None exit: assert forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) ==
     seq![c0, c1, c2, c3] implies false by { … } (R4). Inside, split on w.len():
       the length that does not match this case: lemma_group_chars shows a character from
         the alphabet where this case has '=' (or the reverse);
       the matching length: lemma_group_chars puts 'A' at the pad positions, so decode_group
         saw exactly the characters of enc_group(w[0], …, 0), was Some, and
         lemma_enc_group_injective(decoded, w's bytes padded with 0) makes the pad bytes 0.
  5. The Some exit. Soundness: in the 3-byte case b64(out@) unfolds one level by itself, to 4
     characters + b64(out@.subrange(3, 3)), and no further; assert that this rest has length 0
     (W1 does the same). Completeness: lemma_b64_injective in an assert forall (R6).
  Checkpoints. Without hide(enc_group) in the planned proof of lemma_b64_rest or
  lemma_b64_injective: "Resource limit (rlimit) exceeded" on that lemma's body. Without lemma_enc_group_injective in the 2-byte exit:
  "assertion failed" on that exit's `assert forall … implies false`. Without lemma_b64_injective
  at the end: "assertion failed" on the final `assert forall … implies out@ == w`. Without the
  pad check `|| d.unwrap().2 != 0` (so "QR==" would decode): two errors, "postcondition not
  satisfied" on r matches Some(w) ==> b64(w@) == seq![c0, c1, c2, c3], and "precondition not
  satisfied" at the final lemma_b64_injective(w, out@) (its requires b64(u) == b64(v) fails,
  because out@ is no longer known to encode to the 4 characters). Without the length-0 assert
  of step 5: the same two errors.
*/
// BEGIN SPEC
fn decode_last_group(c0: u8, c1: u8, c2: u8, c3: u8) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(w) ==> b64(w@) == seq![c0, c1, c2, c3],
        forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) == seq![c0, c1, c2, c3]
            ==> (r matches Some(x) && x@ == w),
// END SPEC
{
    hide(enc_group);
    let mut out: Vec<u8> = Vec::new();
    if c3 != 0x3D {
        let d = decode_group(c0, c1, c2, c3);
        if d.is_none() {
            proof {
                assert forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) == seq![c0, c1, c2, c3]
                    implies false by {
                    if w.len() == 3 {
                        lemma_group_chars(w[0], w[1], w[2]);
                    }
                }
            }
            return None;
        }
        let (b0, b1, b2) = d.unwrap();
        out.push(b0);
        out.push(b1);
        out.push(b2);
        assert(b64(out@.subrange(3, 3)).len() == 0);
    } else if c2 != 0x3D {
        // WHY: '=' is decoded as 'A' (sextet 0); the pad bits are then exactly the dropped byte b2.
        let d = decode_group(c0, c1, c2, 0x41);
        if d.is_none() || d.unwrap().2 != 0 {
            proof {
                assert forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) == seq![c0, c1, c2, c3]
                    implies false by {
                    if w.len() == 3 {
                        lemma_group_chars(w[0], w[1], w[2]);
                    } else if w.len() == 2 {
                        lemma_group_chars(w[0], w[1], 0);
                        let b = d.unwrap();
                        lemma_enc_group_injective(b.0, b.1, b.2, w[0], w[1], 0);
                    }
                }
            }
            return None;
        }
        let (b0, b1, _) = d.unwrap();
        out.push(b0);
        out.push(b1);
    } else {
        let d = decode_group(c0, c1, 0x41, 0x41);
        if d.is_none() || d.unwrap().1 != 0 || d.unwrap().2 != 0 {
            proof {
                assert forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) == seq![c0, c1, c2, c3]
                    implies false by {
                    if w.len() == 3 {
                        lemma_group_chars(w[0], w[1], w[2]);
                    } else if w.len() == 2 {
                        lemma_group_chars(w[0], w[1], 0);
                    } else {
                        lemma_group_chars(w[0], 0, 0);
                        let b = d.unwrap();
                        lemma_enc_group_injective(b.0, b.1, b.2, w[0], 0, 0);
                    }
                }
            }
            return None;
        }
        let (b0, _, _) = d.unwrap();
        out.push(b0);
    }
    proof {
        assert forall|w: Seq<u8>| 1 <= w.len() <= 3 && #[trigger] b64(w) == seq![c0, c1, c2, c3]
            implies out@ == w by {
            lemma_b64_injective(w, out@);
        }
    }
    Some(out)
}

// MILESTONE (optional: change or delete)
proof fn lemma_b64_concat(u: Seq<u8>, w: Seq<u8>)
    requires
        u.len() % 3 == 0,
    ensures
        b64(u + w) == b64(u) + b64(w),
    decreases u.len(),
{
    hide(enc_group);
    if u.len() > 0 {
        assert((u + w).subrange(3, (u + w).len() as int) =~= u.subrange(3, u.len() as int) + w);
        lemma_b64_concat(u.subrange(3, u.len() as int), w);
    }
}

/* SKELETON · b64_decode
  0. Milestone lemma_b64_concat (just above): b64(u + w) == b64(u) + b64(w) when u.len() % 3 == 0.
     First line hide(enc_group); (R3). Measured: here it is a margin, not required. At this
     place in the file the lemma also verifies without it, but placed with the other
     milestones at the top it ran out of resources ("function body check: Resource limit
     (rlimit) exceeded"): solver luck you should not depend on. Induction on u (R1): one `=~=`
     saying that (u + w) without its first 3 bytes is u.subrange(3, ..) + w, then the
     recursive call on u.subrange(3, ..). Nothing else (measured): neither the regrouping of
     4 characters + (b64(rest) + b64(w)) nor the case u.len() == 0 needs a line.
     (R2 is the same lemma for Base32, with 5 for 3.)                                        R2
  1. hide(enc_group);                                                                         R3
  2. n % 4 != 0: return None. The None exit (R4): every b64(v) has a length divisible by 4
     (lemma_b64_rest(v, 0)). n == 0: return Some of the empty Vec.
  3. A loop over the groups before the last: i from 0 while n - i > 4 (no `i + 4` that could
     overflow), i = i + 4. A ghost counter g (R9) counts the groups decoded, so no invariant
     needs `/` or `%`. Inside the loop facts from before it are forgotten, so restate them.
     They all hold at entry with no proof line (measured: b64 of the empty out@ and
     t@.subrange(0, 0) are both empty; an extra assert(b64(out@) =~= t@.subrange(0, 0));
     does no harm). Invariants:
       n == t.len(), n % 4 == 0, i < n                  restated / bounds
       i == 4 * g, out.len() == 3 * g                  the counter                            R9
       b64(out@) == t@.subrange(0, i as int)           soundness so far
  4. In the body: decode_group(t[i], …, t[i + 3]). On None, the None exit (R4): for any v
     with b64(v) == t@, lemma_b64_rest(v, 0) then (v, g) give the rest of the text as
     b64 of rest = v.subrange(3 * g, ..). That rest has 3 or more bytes (more than 4 characters
     are left), so its first 4 characters are those of enc_group of its first 3 bytes:
     lemma_group_chars puts them in the alphabet, and 4 asserts b64(rest)[k] == t@[i + k]
     link them to the 4 characters decode_group rejected.
  5. Otherwise soundness (R3's loop has the same shape), with s = seq![b0, b1, b2], before the
     pushes:
       assert(b64(s.subrange(3, 3)).len() == 0);   b64(s) unfolds one level by itself, to
                                                   4 characters + b64 of the empty rest; this
                                                   line makes it unfold that rest too
       lemma_b64_concat(out@, s);
     and after them out@ =~= old out@ + s (keep the old out@ in a let ghost name).
  6. The last group: decode_last_group(t[i], …, t[i + 3]), after asserting that those 4
     characters are t@.subrange(i as int, n as int) (`=~=`). On None, the None exit: for any
     v, lemma_b64_rest(v, 0) and (v, g) make that subrange b64 of a 1-3 byte rest, and
     decode_last_group's completeness would have given Some.
  7. On Some(w): out.append(&mut w) (R8), keeping the old out@ and w@ in let ghost names.
     Soundness: lemma_b64_concat(old out, old w) and `prefix + last group =~= t@`.
     Completeness: lemma_b64_injective in an assert forall (R6).
  Checkpoints. Without the hide in b64_decode: "Resource limit (rlimit) exceeded" on the
  function body. Without lemma_b64_rest(v, g) in the loop's None exit: "assertion failed" on the
  asserts b64(rest)[k] == t@[i + k]. Without `proof { g = g + 1; }`: "invariant not satisfied at
  end of loop body" on i == 4 * g and out.len() == 3 * g. Without lemma_b64_concat in the body:
  the same on b64(out@) == t@.subrange(0, i as int). Without lemma_b64_injective at the end:
  "assertion failed" on the final `assert forall … implies out@ == v`.
*/
// BEGIN SPEC
fn b64_decode(t: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        r matches Some(v) ==> b64(v@) == t@,
        forall|v: Seq<u8>| #[trigger] b64(v) == t@ ==> (r matches Some(w) && w@ == v),
// END SPEC
{
    // WHY: without it this body runs out of resources (enc_group's `/` and `%` everywhere).
    hide(enc_group);
    let n = t.len();
    if n % 4 != 0 {
        proof {
            assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies false by {
                lemma_b64_rest(v, 0);
            }
        }
        return None;
    }
    let mut out: Vec<u8> = Vec::new();
    if n == 0 {
        return Some(out);
    }
    let mut i: usize = 0;
    // WHY: a ghost group count keeps `/` and `%` out of the invariants (i == 4 * g, not i % 4 == 0).
    let ghost mut g: int = 0;
    while n - i > 4
        invariant
            n == t.len(),
            n % 4 == 0,
            i < n,
            i == 4 * g,
            out.len() == 3 * g,
            b64(out@) == t@.subrange(0, i as int),
        decreases n - i,
    {
        let d = decode_group(t[i], t[i + 1], t[i + 2], t[i + 3]);
        if d.is_none() {
            proof {
                assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies false by {
                    lemma_b64_rest(v, 0);
                    lemma_b64_rest(v, g);
                    let rest = v.subrange(3 * g, v.len() as int);
                    lemma_group_chars(rest[0], rest[1], rest[2]);
                    assert(b64(rest)[0] == t@[i as int]);
                    assert(b64(rest)[1] == t@[i + 1]);
                    assert(b64(rest)[2] == t@[i + 2]);
                    assert(b64(rest)[3] == t@[i + 3]);
                }
            }
            return None;
        }
        let (b0, b1, b2) = d.unwrap();
        proof {
            let s = seq![b0, b1, b2];
            assert(b64(s.subrange(3, 3)).len() == 0);
            lemma_b64_concat(out@, s);
        }
        let ghost o0 = out@;
        out.push(b0);
        out.push(b1);
        out.push(b2);
        assert(out@ =~= o0 + seq![b0, b1, b2]);
        i = i + 4;
        proof { g = g + 1; }
    }
    let tail = decode_last_group(t[i], t[i + 1], t[i + 2], t[i + 3]);
    assert(seq![t[i as int], t[i + 1], t[i + 2], t[i + 3]] =~= t@.subrange(i as int, n as int));
    if tail.is_none() {
        proof {
            assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies false by {
                lemma_b64_rest(v, 0);
                lemma_b64_rest(v, g);
            }
        }
        return None;
    }
    let mut w = tail.unwrap();
    let ghost o0 = out@;
    let ghost w0 = w@;
    out.append(&mut w);
    proof {
        lemma_b64_concat(o0, w0);
        assert(t@.subrange(0, i as int) + t@.subrange(i as int, n as int) =~= t@);
        assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies out@ == v by {
            lemma_b64_injective(v, out@);
        }
    }
    Some(out)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three layers. Facts about b64 of whole sequences, by induction from the front (R1, R2):
    its length and the rest after k groups, injectivity (R5), concatenation at a group
    boundary. Facts about one group: alphabet and pad characters (given), injectivity of
    enc_group (one bit_vector assert). Then the code: None exits proved by `assert forall …
    implies false` (R4) and Some exits by injectivity (R6). hide(enc_group) (R3) wherever the
    characters themselves are not needed: the planned proofs of lemma_b64_rest,
    lemma_b64_injective and b64_decode run out of resources without it.
H2. decode_last_group: decode with 'A' for each '=' and require the dropped bytes to be 0.
    b64_decode: a ghost counter g with i == 4 * g, out.len() == 3 * g (R9) and
    b64(out@) == t@.subrange(0, i as int); stop the loop before the last group and give it to
    decode_last_group. A None exit takes an arbitrary v with b64(v) == t@ and finds the
    contradiction in b64(v.subrange(3 * g, ..)), the encoding of v's remaining bytes.
H3. lemma_b64_rest: hide(enc_group); if v.len() >= 3 { let w = v.subrange(3, ..);
        let j = if k > 0 { k - 1 } else { 0 }; lemma_b64_rest(w, j); if k > 0 {
        assert(w.subrange(3 * j, ..) =~= v.subrange(3 * k, ..)); } }
        if k == 0 { assert(v.subrange(0, v.len() as int) =~= v); }
    lemma_enc_group_injective: assert(a == x && b == y && c == z) by (bit_vector) requires
        (a * 65536 + b * 256 + c) / 262144 == (x * 65536 + y * 256 + z) / 262144, and the same
        for (… / 4096) % 64, (… / 64) % 64 and … % 64, ;
    lemma_b64_injective: hide(enc_group); lemma_b64_rest(u, 0); lemma_b64_rest(v, 0); then the
        cases of the SKELETON.
    lemma_b64_concat: hide(enc_group); if u.len() > 0 { assert((u + w).subrange(3, ..) =~=
        u.subrange(3, ..) + w); lemma_b64_concat(u.subrange(3, ..), w); }
    decode_last_group, 2 bytes: let d = decode_group(c0, c1, c2, 0x41);
        if d.is_none() || d.unwrap().2 != 0 { … w.len() == 2: lemma_group_chars(w[0], w[1], 0);
        let b = d.unwrap(); lemma_enc_group_injective(b.0, b.1, b.2, w[0], w[1], 0); … }
    loop None exit: assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies false by {
        lemma_b64_rest(v, 0); lemma_b64_rest(v, g); let rest = v.subrange(3 * g, v.len() as int);
        lemma_group_chars(rest[0], rest[1], rest[2]); assert(b64(rest)[0] == t@[i as int]); … }
    Some exits: assert forall|v: Seq<u8>| #[trigger] b64(v) == t@ implies out@ == v by {
        lemma_b64_injective(v, out@); }
*/
