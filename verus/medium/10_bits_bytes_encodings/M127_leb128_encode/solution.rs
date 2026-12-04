// M127 | LEB128 encode | 15-20 min | frozen LEB128 spec, while loop with a Seq invariant, bit_vector for masks and shifts, induction lemma, by (compute)
// GOAL
//   Unsigned LEB128 (canonical, shortest form) writes x in 7-bit groups, least significant group
//   first. Every byte but the last is its group plus 0x80 (bit 7, the continuation bit; bit 0 is
//   the least significant); the last byte is the top group, < 128. leb(x) is that byte sequence,
//   written with % and /, and pow128(k) is 128^k. Return r with r@ == leb(x) and r.len() <= 10
//   (64 bits fill at most 10 groups of 7). Check values (given, proved): leb(300) == [0xAC, 0x02],
//   leb(2^64 - 1).len() == 10.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · leb128_encode
  1. A new Vec out, a copy rest: u64 = x (the part not yet written), and one loop
     `while rest >= 128` with `decreases rest`: leb's own cut point.                              R1
  2. The invariant (one line): the bytes written so far, followed by the encoding of what is
     left, are the whole encoding. Shape: out@ + leb(rest …) == leb(x …).                         R1
  3. In the body, as real encoders do: push the low 7 bits with the continuation bit set,
     `((rest & 0x7F) | 0x80) as u8`, then `rest = rest >> 7`. Exec `&`, `|`, `>>` mean nothing
     to the ordinary solver, so before the push put one bit_vector assert saying that these
     two values equal leb's `% 128 + 128` and `/ 128`.                                            R2
     Its requires:
       hypothesis   why                                                     entry
       (none)       the identity holds for every u64 and mentions only rest   R2
     Exactly 0 requires. Two casts of equal values are equal, so `as u8` needs no bound. The
     same assert gives `decreases rest` its fact: rest >> 7 < rest.
  4. After the loop rest < 128: push `rest as u8` (leb's first arm). Now r@ == leb(x) holds.
  5. The length. Outside the spec, a lemma of your own: a proof fn with requires 1 <= k and
     x < pow128(k), ensures leb(x).len() <= k, decreases k. In the branch x >= 128 it calls
     itself on x / 128 and k - 1 (R3). That call needs 1 <= k - 1, which holds only because
     pow128(1) == 128, one level below what the verifier unfolds: mention pow128(0) (R4).   R3 R4 W1
  6. At the end of leb128_encode: pow128(10) > 0xFFFF_FFFF_FFFF_FFFF (2^64 - 1; `^` is XOR,
     not a power) by (compute), then call the lemma on x and 10 inside `proof { }`.            R5 W2
  Checkpoints. Without the R1 invariant: "postcondition not satisfied" on both ensures. Without
  the R2 assert: "invariant not satisfied at end of loop body" and "decreases not satisfied at
  end of loop". Without the lemma call: "postcondition not satisfied" on r.len() <= 10. Without
  the R5 assert: "precondition not satisfied" on x < pow128(k). In the lemma, without the
  recursive call: "postcondition not satisfied"; without the R4 mention: "precondition not
  satisfied" on 1 <= k.
*/
// BEGIN SPEC
spec fn leb(x: nat) -> Seq<u8>
    decreases x,
{
    if x < 128 {
        seq![x as u8]
    } else {
        seq![(x % 128 + 128) as u8] + leb(x / 128)
    }
}

spec fn pow128(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 128 * pow128((k - 1) as nat) }
}

proof fn leb_check_value()
    ensures
        leb(300) == seq![0xACu8, 0x02u8],
        leb(0xFFFF_FFFF_FFFF_FFFF).len() == 10,
{
    assert(leb(300) == seq![0xACu8, 0x02u8]) by (compute);
    assert(leb(0xFFFF_FFFF_FFFF_FFFF).len() == 10) by (compute);
}

fn leb128_encode(x: u64) -> (r: Vec<u8>)
    ensures
        r@ == leb(x as nat),
        r.len() <= 10,
// END SPEC
{
    let mut out: Vec<u8> = Vec::new();
    let mut rest: u64 = x;
    while rest >= 128
        invariant
            out@ + leb(rest as nat) == leb(x as nat),
        decreases rest,
    {
        // WHY: exec & | >> have no arithmetic meaning outside bit_vector; this ties them to leb's
        // % and /, and also gives `decreases rest` its fact rest >> 7 < rest.
        assert(((rest & 0x7F) | 0x80) == rest % 128 + 128 && rest >> 7 == rest / 128) by (bit_vector);
        out.push(((rest & 0x7F) | 0x80) as u8);
        rest = rest >> 7;
    }
    out.push(rest as u8);
    assert(pow128(10) > 0xFFFF_FFFF_FFFF_FFFF) by (compute);
    proof {
        lemma_leb_len(x as nat, 10);
    }
    out
}

proof fn lemma_leb_len(x: nat, k: nat)
    requires
        1 <= k,
        x < pow128(k),
    ensures
        leb(x).len() <= k,
    decreases k,
{
    if x >= 128 {
        // WHY: k == 1 is ruled out by pow128(1) == 128 * pow128(0) == 128, but the verifier
        // unfolds pow128(k) only one level; mentioning pow128(0) unfolds the next one.
        assert(pow128(0) == 1);
        lemma_leb_len(x / 128, (k - 1) as nat);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Peel one 7-bit group per round, lowest first, as leb does. The invariant says "written so
    far + encoding of the rest == encoding of x" (R1; W2 is the same shape in base 10).
H2. With & | >>, one bit_vector assert per round ties them to leb's % and / (R2). For the length,
    prove by induction on k that x < pow128(k) bounds leb(x).len() by k (R3, R4; W1 is the base-10
    version), get pow128(10) > 2^64 - 1 by (compute) (R5), and call the lemma at the end (W2).
H3. while rest >= 128  invariant out@ + leb(rest as nat) == leb(x as nat),  decreases rest,
      { assert(((rest & 0x7F) | 0x80) == rest % 128 + 128 && rest >> 7 == rest / 128) by (bit_vector);
        out.push(((rest & 0x7F) | 0x80) as u8);  rest = rest >> 7; }
    out.push(rest as u8);
    assert(pow128(10) > 0xFFFF_FFFF_FFFF_FFFF) by (compute);
    proof { lemma_leb_len(x as nat, 10); }
    proof fn lemma_leb_len(x: nat, k: nat) requires 1 <= k, x < pow128(k)
        ensures leb(x).len() <= k  decreases k
        { if x >= 128 { assert(pow128(0) == 1); lemma_leb_len(x / 128, (k - 1) as nat); } }
*/
