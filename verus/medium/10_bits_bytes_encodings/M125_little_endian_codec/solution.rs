// M125 | Little-endian n-byte codec | 15-20 min | le_val front recursion, pow256 bound lemma, induction on a nat, by (nonlinear_arith) with requires, exact as u8 after % 256, backward Horner loop, by (compute)
// GOAL
//   Little-endian: byte 0 is the least significant. pow256(n) = 256^n, and le_val(s) is the
//   number the bytes s encode: le_val(s) = s[0] + 256 * le_val(s[1..]), and 0 for no bytes.
//   Check value (given, proved): le_val([0x78, 0x56, 0x34, 0x12]) == 0x1234_5678.
//   encode_le writes x (1 <= n <= 8, x < 256^n) as exactly n bytes; decode_le reads at most 8
//   bytes back into a u64, with no overflow. lemma_le_val_push (given, proved) says what one more
//   byte at the end adds. You prove lemma_le_val_bound: s.len() <= m gives le_val(s) < 256^m.
//   Two sittings: finish encode_le first. Then take lemma_le_val_bound and decode_le, which needs it.
// BANNED: u16_from_le_bytes, u32_from_le_bytes, u64_from_le_bytes, u16_to_le_bytes, u32_to_le_bytes, u64_to_le_bytes, from_le_bytes, to_le_bytes
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn pow256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * pow256((n - 1) as nat) }
}

spec fn le_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] as nat + 256 * le_val(s.subrange(1, s.len() as int)) }
}

proof fn le_val_check_value()
    ensures le_val(seq![0x78u8, 0x56u8, 0x34u8, 0x12u8]) == 0x1234_5678,
{
    assert(le_val(seq![0x78u8, 0x56u8, 0x34u8, 0x12u8]) == 0x1234_5678) by (compute);
}

proof fn lemma_le_val_push(s: Seq<u8>, b: u8)
    ensures le_val(s.push(b)) == le_val(s) + pow256(s.len()) * b,
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(b).subrange(1, 1) =~= s);
        assert(pow256(0) == 1);
    } else {
        let t = s.subrange(1, s.len() as int);
        assert(s.push(b).subrange(1, s.len() as int + 1) =~= t.push(b));
        lemma_le_val_push(t, b);
        assert(256 * (pow256(t.len()) * b) == pow256(s.len()) * b) by (nonlinear_arith)
            requires pow256(s.len()) == 256 * pow256(t.len());
    }
}
// END SPEC

/* SKELETON · encode_le
  1. A new Vec r and y: u64, the part of x not written yet (start x). One loop: for i in 0..n.
     Each pass takes the low byte b = (y % 256) as u8 (the cast is exact: y % 256 < 256 is
     known, so b == y % 256), pushes it, then divides y by 256.
  2. Invariants. Inside the loop the `requires` are not known, so the bound on x comes in as y's:
       r.len() == i                                  where the next push lands
       y < pow256(n - i)                             the rest fits in n - i bytes, so at i = n
                                                     it says y < 1, that is, y == 0
       le_val(r@) + pow256(i) * y == x               bytes written + the rest at its weight   W1
     (n - i and i are usize: write pow256((n - i) as nat) and pow256(i as nat).)
  3. Before the loop. At i = 0 the weight invariant is le_val(r@) + pow256(0) * x == x. pow256(0)
     there is a factor of a product with a variable, and the verifier does not evaluate it:
     assert its value first.                                                                  R1
  4. In the body, before the push, in a proof block:
       call lemma_le_val_push(r@, b). It speaks about r@.push(b), so call it while r@ is
       still the OLD r: after the push it would be about the wrong sequence.                  R3
       one nonlinear_arith assert that splits pow256(i) * y into b's part and the rest's
       part, pow256(i) * b + 256 * pow256(i) * (y / 256). Its one requires: y split by 256,
       y == 256 * (y / 256) + b. Write the rest's part in exactly this order:
       256 * pow256(i) is pow256(i + 1) unfolded and y / 256 is the next y, so the product
       is the one the next pass's invariant mentions.                                        R2
  Checkpoints. Without the R1 assert: "invariant not satisfied before loop" on the weight
  invariant. Without the lemma call, or without the nonlinear_arith assert: "invariant not
  satisfied at end of loop body" on the weight invariant. Without the bound on y:
  "postcondition not satisfied" on le_val(r@) == x.
*/
// BEGIN SPEC
fn encode_le(x: u64, n: usize) -> (r: Vec<u8>)
    requires
        1 <= n <= 8,
        x < pow256(n as nat),
    ensures
        r.len() == n,
        le_val(r@) == x,
// END SPEC
{
    let mut r: Vec<u8> = Vec::new();
    let mut y: u64 = x;
    // WHY: pow256(0) appears only as a factor of pow256(0) * x, where it is not evaluated.
    assert(pow256(0) == 1);
    for i in 0..n
        invariant
            r.len() == i,
            y < pow256((n - i) as nat),
            le_val(r@) + pow256(i as nat) * y == x,
    {
        let b: u8 = (y % 256) as u8;
        proof {
            // WHY: on the old r@; after the push the lemma would speak about r@.push(b).push(b).
            lemma_le_val_push(r@, b);
            assert(pow256(i as nat) * y == pow256(i as nat) * b + 256 * pow256(i as nat) * (y / 256)) by (nonlinear_arith)
                requires
                    y == 256 * (y / 256) + b,
                    ;
        }
        r.push(b);
        y = y / 256;
    }
    r
}

/* SKELETON · lemma_le_val_bound
  1. Induction on m, not on s alone: add `decreases m,` after END SPEC. (On s alone it cannot
     work: when s is empty the bound pow256(m) still needs m to go down. `decreases s.len(), m,`
     also works, but m alone is enough.)                                                       R4
  2. m == 0: then s is empty, and le_val(s) == 0 < 1 == pow256(0). The verifier sees this alone.
  3. m > 0: one recursive call on m - 1, in each of two cases.                                 R4
       s not empty: on the tail s.subrange(1, s.len()). With le_val(s) == s[0] + 256 * le_val(tail)
         and s[0] <= 255 the verifier gets le_val(s) < 256 * pow256(m - 1) == pow256(m).
       s empty: on s itself. That gives 0 < pow256(m - 1), so pow256(m) > 0 too.
  Checkpoints. Without `decreases m`: "recursive function must have a decreases clause". Without
  either recursive call: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn lemma_le_val_bound(s: Seq<u8>, m: nat)
    requires s.len() <= m,
    ensures le_val(s) < pow256(m),
// END SPEC
    decreases m,
{
    if s.len() > 0 {
        lemma_le_val_bound(s.subrange(1, s.len() as int), (m - 1) as nat);
    } else if m > 0 {
        // WHY: s is empty, but pow256(m) > 0 still needs the induction.
        lemma_le_val_bound(s, (m - 1) as nat);
    }
}

/* SKELETON · decode_le
  1. Read from the last byte down (Horner's rule): r: u64 (start 0), k: usize (start s.len()), and
     `while k > 0` with `decreases k`. Each pass: k = k - 1, then r = s[k] as u64 + 256 * r.
     le_val peels off the FIRST byte, so the suffix s[k..] read so far unfolds into exactly
     that update.
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need (R5):
       k <= s.len()
       s.len() <= 8                                  restated from `requires`                 R5
       r == le_val(s@.subrange(k, s.len()))          the value of the suffix read so far
  3. In the body, after k = k - 1 and before the update:
       the suffix s@.subrange(k, s.len()) unfolds one byte: an =~= assert that its tail,
       .subrange(1, s.len() - k), is s@.subrange(k + 1, s.len())                               R6
       the new value fits in a u64: in a proof block, call lemma_le_val_bound on that suffix
       with m = 8, and give the value of pow256(8), which is 2^64, with `by (compute)`        R7
  4. After the loop the value invariant speaks about s@.subrange(0, s.len()); turn that into s@.  R8
  Checkpoints. Without the restated s.len() <= 8: "precondition not satisfied" on the lemma call.
  Without the R6 assert: "invariant not satisfied at end of loop body" on the value invariant,
  and "possible arithmetic underflow/overflow" on the update. Without the lemma call, or without
  the `by (compute)` assert: "possible arithmetic underflow/overflow" on the update. Without the
  R8 step: "postcondition not satisfied" on r == le_val(s@).
*/
// BEGIN SPEC
fn decode_le(s: &[u8]) -> (r: u64)
    requires s.len() <= 8,
    ensures r == le_val(s@),
// END SPEC
{
    let mut r: u64 = 0;
    let mut k: usize = s.len();
    while k > 0
        invariant
            k <= s.len(),
            s.len() <= 8,
            r == le_val(s@.subrange(k as int, s.len() as int)),
        decreases k,
    {
        k = k - 1;
        assert(s@.subrange(k as int, s.len() as int).subrange(1, s.len() - k) =~= s@.subrange(k + 1, s.len() as int));
        proof {
            lemma_le_val_bound(s@.subrange(k as int, s.len() as int), 8);
            assert(pow256(8) == 0x1_0000_0000_0000_0000) by (compute);
        }
        r = s[k] as u64 + 256 * r;
    }
    assert(s@.subrange(0, s.len() as int) =~= s@);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. encode is W1 with base 256 and an exact length: the rest y must reach 0, which the bound
    y < pow256(n - i) gives at i = n. decode reads backwards, as W2 does, with Horner's update
    in place of a sum; its overflow is excluded by the bound lemma (R7). The lemma is an
    induction on m (R4).
H2. encode: assert pow256(0) == 1 before the loop (R1); in the body call the push lemma on the
    old r@ (R3) and split pow256(i) * y by nonlinear_arith (R2). Lemma: decreases m; for m > 0
    call it on (tail, m - 1) or, for empty s, on (s, m - 1). decode: restate s.len() <= 8 (R5),
    unfold the suffix (R6), bound it by pow256(8) == 2^64 (R7), and finish with =~= (R8).
H3. encode invariant r.len() == i, y < pow256((n - i) as nat), le_val(r@) + pow256(i as nat) * y == x
      body: let b: u8 = (y % 256) as u8;
            proof { lemma_le_val_push(r@, b);
                    assert(pow256(i as nat) * y == pow256(i as nat) * b + 256 * pow256(i as nat) * (y / 256))
                        by (nonlinear_arith) requires y == 256 * (y / 256) + b; }
    lemma: if s.len() > 0 { lemma_le_val_bound(s.subrange(1, s.len() as int), (m - 1) as nat); }
           else if m > 0 { lemma_le_val_bound(s, (m - 1) as nat); }
    decode invariant k <= s.len(), s.len() <= 8, r == le_val(s@.subrange(k as int, s.len() as int))
      body: k = k - 1;
            assert(s@.subrange(k as int, s.len() as int).subrange(1, s.len() - k) =~= s@.subrange(k + 1, s.len() as int));
            proof { lemma_le_val_bound(s@.subrange(k as int, s.len() as int), 8);
                    assert(pow256(8) == 0x1_0000_0000_0000_0000) by (compute); }
      after: assert(s@.subrange(0, s.len() as int) =~= s@);
*/
