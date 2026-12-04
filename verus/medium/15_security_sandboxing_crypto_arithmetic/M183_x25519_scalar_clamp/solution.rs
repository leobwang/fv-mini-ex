// M183 | X25519 scalar clamping | 15-20 min | little-endian value spec, induction lemma on drop_first, by (compute), u8 by (bit_vector), lemma call before the write, restating a product, &mut [u8; 32]
// GOAL
//   X25519 is Diffie-Hellman key exchange on the elliptic curve Curve25519 (RFC 7748). Its secret
//   scalar is 32 bytes k[0..31], read as a little-endian number: le(s) = s[0] + 256 * le(s without
//   its first byte), and le of the empty sequence is 0, so le(k) = k[0] + 256 k[1] + … + 256^31 k[31].
//   pow256(n) = 256^n. le_last (given, proved) splits off the last byte:
//   le(s) = le(s without its last byte) + 256^(len - 1) * (last byte).
//   RFC 7748 §5 (decodeScalar25519) clamps k in place: clear the low 3 bits of k[0] (k[0] & 248),
//   clear the top bit of k[31] and set the one below it ((k[31] & 127) | 64). Prove what that does
//   to the bytes, and to the number: it becomes a multiple of 8 (Curve25519's cofactor, see
//   cheatsheet.md) and lies in [2^254, 2^255), so its top bit is bit 254. old(k) / final(k) are k
//   at entry / at return. pow2_254() and pow2_255() are 2^254 and 2^255 as hex literals. The
//   intended body is RFC 7748's two branch-free mask lines; this problem checks the values, not
//   the timing (M179 is the constant-time one).
// BANNED: reveal_with_fuel
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · clamp
  1. Above clamp, a lemma on plain u8 words x0, x31 with two ensures, each proved by
     assert … by (bit_vector):  (x0 & 248) % 8 == 0  and  64 <= ((x31 & 127) | 64) <= 127.     R3
  2. In clamp, call it on k[0] and k[31] in a proof block BEFORE the writes (so it speaks about
     the old bytes), then write k[0] = k[0] & 248 and k[31] = (k[31] & 127) | 64. The three
     byte ensures and le(final(k)@) % 8 == 0 now hold: le unfolds one level by itself.         R4
  3. A lemma le_bound(s: Seq<u8>) with ensures le(s) < pow256(s.len()), by induction: one
     recursive call on s.drop_first(), and decreases s.len().                                  R1
  4. After the writes, with s = k@: call the given le_last(s) and le_bound(s.drop_last()), prove
     pow256(31) == 2^248 (0x100_0000_…int: a 1 and 62 hex zeros) by (compute) (R2), and restate
     le_last's equation with the product written as pow256(31) * s[31] (R5). The rest is linear:
     2^254 = 64 * 2^248 <= le(s) < 2^248 + 127 * 2^248 = 2^255.                              R2, R5
  Checkpoints. Without the lemma call of step 2: "postcondition not satisfied" on
  le(final(k)@) % 8 == 0 and on the 2^254 / 2^255 ensures. Without the le_bound call, the
  compute assert or the restated equation of step 4: "postcondition not satisfied" on the
  2^254 / 2^255 ensures only. Without the le_last call: "assertion failed" on the restated
  equation. In le_bound, without the recursive call: "postcondition not satisfied" on its
  ensures; without decreases: "recursive function must have a decreases clause".
*/
// BEGIN SPEC
spec fn le(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + 256 * le(s.drop_first()) }
}

spec fn pow256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * pow256((n - 1) as nat) }
}

proof fn le_last(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        le(s) == le(s.drop_last()) + pow256((s.len() - 1) as nat) * s.last(),
    decreases s.len(),
{
    if s.len() == 1 {
        assert(le(s.drop_first()) == 0);
        assert(pow256((s.len() - 1) as nat) == 1);
    } else {
        let t = s.drop_first();
        le_last(t);
        assert(t.drop_last() =~= s.drop_last().drop_first());
        assert(256 * (pow256((t.len() - 1) as nat) * t.last()) == pow256((s.len() - 1) as nat) * s.last())
            by (nonlinear_arith)
            requires
                pow256((s.len() - 1) as nat) == 256 * pow256((t.len() - 1) as nat),
                t.last() == s.last();
    }
}

#[verifier::inline]
spec fn pow2_254() -> int { 0x4000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int }

#[verifier::inline]
spec fn pow2_255() -> int { 0x8000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int }

fn clamp(k: &mut [u8; 32])
    ensures
        final(k)@[0] == old(k)@[0] & 248,
        final(k)@[31] == (old(k)@[31] & 127) | 64,
        forall|i: int| 1 <= i < 31 ==> final(k)@[i] == old(k)@[i],
        le(final(k)@) % 8 == 0,
        pow2_254() <= le(final(k)@) < pow2_255(),
// END SPEC
{
    proof { clamp_bytes(k[0], k[31]); }
    k[0] = k[0] & 248;
    k[31] = (k[31] & 127) | 64;
    proof {
        let s = k@;
        le_last(s);
        le_bound(s.drop_last());
        assert(pow256(31) == pow2_248()) by (compute);
        // WHY: le_last's product is pow256(s.len() - 1) * s.last(); the linear solver needs it
        // written with the factors it knows before it can use pow256(31) == 2^248.
        assert(le(s) == le(s.drop_last()) + pow256(31) * s[31]);
    }
}

// 2^248
#[verifier::inline]
spec fn pow2_248() -> int { 0x100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000int }

proof fn clamp_bytes(x0: u8, x31: u8)
    ensures
        (x0 & 248) % 8 == 0,
        64 <= ((x31 & 127) | 64) <= 127,
{
    assert((x0 & 248) % 8 == 0) by (bit_vector);
    assert(64 <= ((x31 & 127) | 64) <= 127) by (bit_vector);
}

proof fn le_bound(s: Seq<u8>)
    ensures
        le(s) < pow256(s.len()),
    decreases s.len(),
{
    if s.len() > 0 {
        le_bound(s.drop_first());
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The byte ensures follow from the two writes. Everything about the number needs facts the
    verifier cannot find alone: the bit facts (R3, called before the writes as in R4), the split
    at the last byte (the given le_last) and a bound on le proved by induction (R1). W1 combines
    the three for a plain sum.
H2. le_bound: le(s) < pow256(s.len()), one recursive call on s.drop_first(). In clamp, after the
    writes: le_last(k@) and le_bound(k@.drop_last()) give le(k@) as (a number below pow256(31))
    + pow256(31) * k[31]. pow256(31) by (compute) (R2), then restate the split at length 32 (R5).
H3. proof fn le_bound(s: Seq<u8>) ensures le(s) < pow256(s.len()), decreases s.len(),
        { if s.len() > 0 { le_bound(s.drop_first()); } }
    clamp, after the writes:  le_last(k@); le_bound(k@.drop_last());
        assert(pow256(31) == 0x100_0000_…_0000int) by (compute);
        assert(le(k@) == le(k@.drop_last()) + pow256(31) * k@[31]);
*/
