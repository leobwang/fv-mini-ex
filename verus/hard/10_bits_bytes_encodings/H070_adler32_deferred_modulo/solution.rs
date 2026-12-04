// H070 | Adler-32 with deferred modulo | 1-2 h | concatenation lemmas by induction, nonlinear_arith identities and product bounds, lemma_mul_mod_noop_right, exact unreduced loop invariants, overflow bound from a lemma (zlib NMAX), invariants for a frozen chunked driver (one % per chunk), milestones
// GOAL
//   Adler-32 (RFC 1950 §9) as in M130. For bytes s with n = s.len(): sum_bytes(s) = s[0] + … +
//   s[n-1]; A = sum_a(s) = 1 + sum_bytes(s); B = sum_b(s) = sum_a(p) added up over every non-empty
//   prefix p of s; adler32(s) = (B % 65521) * 65536 + A % 65521. New: wsum(s) =
//   sum_bytes(p) added up over every non-empty prefix p of s. zlib does not reduce % 65521 after
//   every byte: it adds up to NMAX = 5552 bytes in u32 and reduces once. 5552 is the largest n with
//   65520 + n * 65520 + 255 * n * (n + 1) / 2 < 2^32 (the worst case: a, b at 65520, bytes at 255).
//   data[lo..hi) means the bytes data[lo], …, data[hi-1]. Prove:
//   (1) lemma_chunk_combine: reducing the prefix's A and B, then adding a chunk t, then reducing
//       gives A and B of the whole, mod 65521;
//   (2) adler_chunk: from a, b < 65521, add the chunk data[lo..hi) with NO %, returning the exact
//       sums a + sum_bytes(chunk) and b + (hi - lo) * a + wsum(chunk);
//   (3) adler32_fast returns adler32(data@) for any data. Its exec code is given and frozen: it
//       calls adler_chunk on chunks of at most 5552 bytes and reduces once per chunk. You write
//       its loop invariants and its two proof blocks.
//   Check value (given, proved): adler32("Wikipedia") == 0x11E60398.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W3: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;

verus! {

// BEGIN SPEC
spec fn sum_bytes(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_bytes(s.drop_last()) + s.last() }
}

spec fn sum_a(s: Seq<u8>) -> int {
    1 + sum_bytes(s)
}

spec fn sum_b(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_b(s.drop_last()) + sum_a(s) }
}

spec fn wsum(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { wsum(s.drop_last()) + sum_bytes(s) }
}

spec fn adler32(s: Seq<u8>) -> int {
    (sum_b(s) % 65521) * 65536 + sum_a(s) % 65521
}

proof fn adler32_check_value()
    ensures adler32(seq![0x57u8, 0x69u8, 0x6Bu8, 0x69u8, 0x70u8, 0x65u8, 0x64u8, 0x69u8, 0x61u8]) == 0x11E6_0398,
{
    assert(adler32(seq![0x57u8, 0x69u8, 0x6Bu8, 0x69u8, 0x70u8, 0x65u8, 0x64u8, 0x69u8, 0x61u8]) == 0x11E6_0398) by (compute);
}
// END SPEC

// MILESTONE (optional: change or delete)
proof fn lemma_sum_bytes_concat(s: Seq<u8>, t: Seq<u8>)
    ensures
        sum_bytes(s + t) == sum_bytes(s) + sum_bytes(t),
    decreases t.len(),
{
    if t.len() > 0 {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_sum_bytes_concat(s, t.drop_last());
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_sum_b_concat(s: Seq<u8>, t: Seq<u8>)
    ensures
        sum_b(s + t) == sum_b(s) + t.len() * sum_a(s) + wsum(t),
    decreases t.len(),
{
    if t.len() > 0 {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_sum_b_concat(s, t.drop_last());
        // WHY: sum_b adds sum_a of the LONGER sequence s + t, which splits by the other milestone.
        lemma_sum_bytes_concat(s, t);
        let n = t.len() as int;
        assert((n - 1) * sum_a(s) + sum_a(s) == n * sum_a(s)) by (nonlinear_arith);
    }
}

/* SKELETON · lemma_chunk_combine
  1. Two milestones first (above), both by induction on t: peel t's last byte with one
     `assert((s + t).drop_last() =~= s + t.drop_last());` (R2), then call the lemma itself on
     t.drop_last() (R1). No base case: for an empty t the verifier sees s + t == s by itself.
       lemma_sum_bytes_concat   sum_bytes splits over s + t                                R1 R2
       lemma_sum_b_concat       sum_b(s + t) == sum_b(s) + t.len() * sum_a(s) + wsum(t)     W1
         Each of the t.len() prefixes that reach into t contains all of s, so each adds
         sum_a(s) once more. It also needs lemma_sum_bytes_concat(s, t), because sum_b adds
         sum_a of the longer sequence, and one product regrouped by nonlinear_arith:
         (n - 1) * x + x == n * x, x being sum_a(s) (R3).
  2. Body: call both milestones at (s, t). The first ensures then follows by itself: with the
     literal modulus 65521 the verifier reduces sums ((x % 65521 + y) % 65521 == (x + y) % 65521).
  3. The second ensures has t.len() * (sum_a(s) % 65521): a reduced value inside a product with a
     variable, which the verifier does not reduce by itself. One vstd call does:
     lemma_mul_mod_noop_right(t.len() as int, sum_a(s), 65521) (R4).
  Checkpoints. Without the lemma_sum_bytes_concat call: "postcondition not satisfied" on the
  first ensures. Without the lemma_sum_b_concat call, or without the R4 call: "postcondition not
  satisfied" on the second ensures. In a milestone, without the =~= step, the recursive call,
  the lemma_sum_bytes_concat call or the nonlinear_arith assert: "postcondition not satisfied" on
  its ensures.
*/
// BEGIN SPEC
proof fn lemma_chunk_combine(s: Seq<u8>, t: Seq<u8>)
    ensures
        (sum_a(s) % 65521 + sum_bytes(t)) % 65521 == sum_a(s + t) % 65521,
        (sum_b(s) % 65521 + t.len() * (sum_a(s) % 65521) + wsum(t)) % 65521 == sum_b(s + t) % 65521,
// END SPEC
{
    lemma_sum_bytes_concat(s, t);
    lemma_sum_b_concat(s, t);
    // WHY: the verifier reduces a sum mod a literal by itself, but not a factor of a product.
    lemma_mul_mod_noop_right(t.len() as int, sum_a(s), 65521);
}

// MILESTONE (optional: change or delete)
proof fn lemma_sums_bound(s: Seq<u8>)
    ensures
        sum_bytes(s) <= 255 * s.len(),
        wsum(s) <= 255 * (s.len() * (s.len() + 1) / 2),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sums_bound(s.drop_last());
        let n = s.len() as int;
        assert((n - 1) * n / 2 + n == n * (n + 1) / 2) by (nonlinear_arith);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_nmax(n: int, a: int, b: int)
    requires
        0 <= n <= 5552,
        0 <= a <= 65520,
        0 <= b <= 65520,
    ensures
        b + n * a + 255 * (n * (n + 1) / 2) <= 0xFFFF_FFFF,
{
    assert(n * a <= 5552 * 65520) by (nonlinear_arith)
        requires
            0 <= n <= 5552,
            0 <= a <= 65520,
    ;
    assert(n * (n + 1) <= 5552 * 5553) by (nonlinear_arith)
        requires
            0 <= n <= 5552,
    ;
}

/* SKELETON · adler_chunk
  1. The overflow argument, as two milestones (above):
       lemma_sums_bound(s)    sum_bytes(s) <= 255 * n, wsum(s) <= 255 * (n * (n + 1) / 2),
                              n = s.len(): induction on s (R1), plus the identity
                              (n - 1) * n / 2 + n == n * (n + 1) / 2 by nonlinear_arith (R3)
       lemma_nmax(n, a, b)    zlib's NMAX bound: two product bounds by nonlinear_arith with
                              requires (R5), n * a <= 5552 * 65520 and n * (n + 1) <= 5552 * 5553
  2. Two u32 running values x (start a) and y (start b), and one loop: for i in lo..hi. Each
     pass adds the byte to x, then the NEW x to y (as in M130). No % anywhere: the ensures asks
     for the exact sums.
  3. Invariants (W2):
       x, y exact      the two ensures with hi replaced by i
       restated        a < 65521, b < 65521, hi - lo <= 5552, hi <= data.len(): inside the loop
                       the requires are not known, and the body needs each of them
     No linear bound `y <= i * K` keeps y + x in range: y grows like the square of the chunk
     length. The bound comes from y's exact value and the lemmas.
  4. In the body, before the two updates:
       unfold one byte    assert(data@.subrange(lo as int, i + 1).drop_last() =~= …(lo, i))
                          (M130's R2, with lo where M130 had 0)
       proof { … }        lemma_sums_bound on data[lo..i+1), lemma_nmax(i + 1 - lo, a, b), and
                          (i - lo) * a + a == (i + 1 - lo) * a by nonlinear_arith           R6 R3
  Checkpoints. Without the unfold step, or without the lemma_sums_bound call: "possible
  arithmetic underflow/overflow" on both updates. Without the lemma_nmax call: the same, on
  `y = y + x` only. Without the nonlinear_arith assert: "invariant not satisfied at end of loop
  body" on the y invariant, plus the overflow on `y = y + x`. Without a restated a < 65521,
  b < 65521 or hi - lo <= 5552: "precondition not satisfied" at the lemma_nmax call. Without
  hi <= data.len(): "precondition not met: index in bounds for this access" on data[i], and
  "assertion failed" on the unfold step.
*/
// BEGIN SPEC
fn adler_chunk(a: u32, b: u32, data: &[u8], lo: usize, hi: usize) -> (r: (u32, u32))
    requires
        a < 65521,
        b < 65521,
        lo <= hi <= data.len(),
        hi - lo <= 5552,
    ensures
        r.0 == a + sum_bytes(data@.subrange(lo as int, hi as int)),
        r.1 == b + (hi - lo) * a + wsum(data@.subrange(lo as int, hi as int)),
// END SPEC
{
    let mut x: u32 = a;
    let mut y: u32 = b;
    for i in lo..hi
        invariant
            a < 65521,
            b < 65521,
            hi - lo <= 5552,
            hi <= data.len(),
            x == a + sum_bytes(data@.subrange(lo as int, i as int)),
            y == b + (i - lo) * a + wsum(data@.subrange(lo as int, i as int)),
    {
        assert(data@.subrange(lo as int, i + 1).drop_last() =~= data@.subrange(lo as int, i as int));
        proof {
            // WHY: y has no bound of its own; its exact value and these two lemmas bound y + x.
            lemma_sums_bound(data@.subrange(lo as int, i + 1));
            lemma_nmax(i + 1 - lo, a as int, b as int);
            assert((i - lo) * a + a == (i + 1 - lo) * a) by (nonlinear_arith);
        }
        x = x + data[i] as u32;
        y = y + x;
    }
    (x, y)
}

/* SKELETON · adler32_fast
  Its exec code is given and frozen: a (start 1) and b (start 0), the loop over chunk starts j,
  the chunk end hi (j + 5552 clipped to data.len(), tested as data.len() - j > 5552 so that it
  cannot overflow: W3), one adler_chunk call per chunk, and the function's only two %. You fill
  the three holes, the lines between an END SPEC and the next BEGIN SPEC.
  1. Invariants, before the frozen decreases: j <= data.len(), and a, b are sum_a and sum_b of
     data[0..j) mod 65521 (M130's invariants). They also give a, b < 65521 for adler_chunk's
     requires.
  2. The proof block before the call: lemma_chunk_combine at the prefix data[0..j) and the chunk
     data[j..hi), then glue the two into data[0..hi) with one =~= (R7). These spec facts do not
     mention r, so they can come first; after the call, adler_chunk's ensures give r's exact
     sums, and the frozen % turns them into the next pass's invariants.
  3. The proof block after the loop: turn data@.subrange(0, data.len() as int) into data@
     (M130's R3). The frozen return b * 65536 + a cannot overflow once b < 65521 is known.
  Checkpoints. Without the lemma_chunk_combine call, or without the R7 step: "invariant not
  satisfied at end of loop body" on both reduced invariants. Without the final =~=, or without
  j <= data.len(): "postcondition not satisfied". Without the b invariant: "precondition not
  satisfied" at the adler_chunk call on b < 65521, "possible arithmetic underflow/overflow" on
  b * 65536 + a, and "postcondition not satisfied". Without the a invariant: the same with a,
  plus "invariant not satisfied at end of loop body" on the b invariant (b adds a's chunk sums).
*/
// BEGIN SPEC
fn adler32_fast(data: &[u8]) -> (r: u32)
    ensures r == adler32(data@),
{
    let mut a: u32 = 1;
    let mut b: u32 = 0;
    let mut j: usize = 0;
    while j < data.len()
// END SPEC
        invariant
            j <= data.len(),
            a == sum_a(data@.subrange(0, j as int)) % 65521,
            b == sum_b(data@.subrange(0, j as int)) % 65521,
// BEGIN SPEC
        decreases data.len() - j,
    {
        let hi = if data.len() - j > 5552 { j + 5552 } else { data.len() };
        proof {
// END SPEC
            // WHY: these facts do not mention r, so they can come before the call.
            lemma_chunk_combine(data@.subrange(0, j as int), data@.subrange(j as int, hi as int));
            assert(data@.subrange(0, j as int) + data@.subrange(j as int, hi as int) =~= data@.subrange(0, hi as int));
// BEGIN SPEC
        }
        let r = adler_chunk(a, b, data, j, hi);
        a = r.0 % 65521;
        b = r.1 % 65521;
        j = hi;
    }
    proof {
// END SPEC
        assert(data@.subrange(0, data.len() as int) =~= data@);
// BEGIN SPEC
    }
    b * 65536 + a
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three separate jobs. The algebra: how sum_bytes and sum_b split over a concatenation s + t
    (milestones lemma_sum_bytes_concat and lemma_sum_b_concat; R1, R2 and W1 are the same
    induction on odd and acc), then one vstd mod lemma (R4). The overflow: zlib's NMAX argument
    as the milestones lemma_sums_bound and lemma_nmax (R3, R5), used from adler_chunk's loop
    (W2 is that loop on u16 windows of 300 bytes). The driver: its exec code is W3's window loop,
    given; you write W3's invariants and proof, with lemma_chunk_combine in place of r7_glue.
H2. Concatenation lemmas: induct on t, peeling its last byte with (s + t).drop_last() =~=
    s + t.drop_last(). lemma_chunk_combine: call both, then
    lemma_mul_mod_noop_right(t.len() as int, sum_a(s), 65521). adler_chunk: invariants are the
    ensures at i (exact, no %) plus the restated requires; each pass unfolds one byte, calls
    lemma_sums_bound on data[lo..i+1) and lemma_nmax(i + 1 - lo, a, b), and regroups
    (i - lo) * a + a. adler32_fast: M130's reduced invariants; in the proof block before the call,
    lemma_chunk_combine(prefix, chunk) and glue prefix + chunk into data[0..hi) (R7).
H3. lemma_sum_bytes_concat: if t.len() > 0 { assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_sum_bytes_concat(s, t.drop_last()); }
    lemma_sum_b_concat: the same two lines (recursing on itself), then
        lemma_sum_bytes_concat(s, t); let n = t.len() as int;
        assert((n - 1) * sum_a(s) + sum_a(s) == n * sum_a(s)) by (nonlinear_arith);
    lemma_chunk_combine: lemma_sum_bytes_concat(s, t); lemma_sum_b_concat(s, t);
        lemma_mul_mod_noop_right(t.len() as int, sum_a(s), 65521);
    lemma_sums_bound: if s.len() > 0 { lemma_sums_bound(s.drop_last()); let n = s.len() as int;
        assert((n - 1) * n / 2 + n == n * (n + 1) / 2) by (nonlinear_arith); }
    lemma_nmax: assert(n * a <= 5552 * 65520) by (nonlinear_arith) requires 0 <= n <= 5552,
        0 <= a <= 65520; assert(n * (n + 1) <= 5552 * 5553) by (nonlinear_arith)
        requires 0 <= n <= 5552;
    adler_chunk: let mut x = a; let mut y = b; for i in lo..hi
        invariant a < 65521, b < 65521, hi - lo <= 5552, hi <= data.len(),
            x == a + sum_bytes(data@.subrange(lo as int, i as int)),
            y == b + (i - lo) * a + wsum(data@.subrange(lo as int, i as int)),
        { assert(data@.subrange(lo as int, i + 1).drop_last() =~= data@.subrange(lo as int, i as int));
          proof { lemma_sums_bound(data@.subrange(lo as int, i + 1));
                  lemma_nmax(i + 1 - lo, a as int, b as int);
                  assert((i - lo) * a + a == (i + 1 - lo) * a) by (nonlinear_arith); }
          x = x + data[i] as u32; y = y + x; }  (x, y)
    adler32_fast, the three holes:
        invariant j <= data.len(), a == sum_a(data@.subrange(0, j as int)) % 65521,
            b == sum_b(data@.subrange(0, j as int)) % 65521,
        first proof block:
          lemma_chunk_combine(data@.subrange(0, j as int), data@.subrange(j as int, hi as int));
          assert(data@.subrange(0, j as int) + data@.subrange(j as int, hi as int)
              =~= data@.subrange(0, hi as int));
        last proof block: assert(data@.subrange(0, data.len() as int) =~= data@);
*/
