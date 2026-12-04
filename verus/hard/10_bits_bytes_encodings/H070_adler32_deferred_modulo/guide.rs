/* Guide for H070 (Adler-32 with deferred modulo).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/10_bits_bytes_encodings/H070_adler32_deferred_modulo/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H070` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (odd-byte counts in u16 windows
of at most 300 bytes, reduced mod 7; no byte sums, no Adler-32).
Assumed: Verus basics (fn, requires/ensures, for and while loops with invariants, u8/u16/u32,
slices and s@, spec fn, proof fn), unfolding a last-element spec fn with drop_last and =~=
(M037), and invariants on values reduced by a literal modulus (M130).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// odd(s) = how many bytes of s are odd. It peels off the LAST byte: odd(s) is defined from
// odd(s.drop_last()).
pub open spec fn odd(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { odd(s.drop_last()) + (s.last() % 2) as int }
}

// acc(s) = odd(p) added up over every non-empty prefix p of s. It also peels off the last byte,
// and what it adds, odd(s), is taken on the LONGER sequence s.
pub open spec fn acc(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { acc(s.drop_last()) + odd(s) }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls ITSELF on a smaller argument changes the CONTEXT: the call's ensures
// at s.drop_last() is the induction hypothesis. `decreases s.len()` makes the call legal (the
// argument is shorter). The verifier unfolds odd(s) one level by itself, but it knows nothing
// about odd(s.drop_last()) until the call.
proof fn r1_odd_le(s: Seq<u8>)
    ensures
        0 <= odd(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(odd(s.drop_last()) <= s.len() - 1);
        r1_odd_le(s.drop_last());  // ◀ R1
    }
}

// R2 · `assert((p + q).drop_last() =~= p + q.drop_last());` changes the CONTEXT. A spec fn that
// peels off the last element, applied to a concatenation p + q, unfolds only once the verifier
// sees that "p + q without its last byte" is p + q.drop_last(). Induction then runs on q (R1),
// and p stays fixed. No base case is needed: for an empty q the verifier sees p + q == p.
proof fn r2_odd_concat(p: Seq<u8>, q: Seq<u8>)
    ensures
        odd(p + q) == odd(p) + odd(q),
    decreases q.len(),
{
    if q.len() > 0 {
        // ? assert(odd(p + q) == odd(p + q.drop_last()) + (q.last() % 2) as int);
        assert((p + q).drop_last() =~= p + q.drop_last());  // ◀ R2
        r2_odd_concat(p, q.drop_last());
    }
}

// R3 · `assert(E) by (nonlinear_arith);` changes the GOAL: the ordinary solver treats a product of
// two VARIABLES as an unknown, so it cannot regroup n * x - x as (n - 1) * x, nor halve a
// product. nonlinear_arith proves such identities. A variable times a literal (2 * x) is linear
// and needs nothing.
proof fn r3_identities(n: int, x: int)
    ensures
        n * x - x == (n - 1) * x,
        n * (n + 1) / 2 + (n + 1) == (n + 1) * (n + 2) / 2,
{
    // ? assert(3 * x - x == 2 * x);
    assert(n * x - x == (n - 1) * x) by (nonlinear_arith);  // ◀ R3
    assert(n * (n + 1) / 2 + (n + 1) == (n + 1) * (n + 2) / 2) by (nonlinear_arith);  // ◀ R3
}

// R4 · `lemma_mul_mod_noop_right(n, x, m)` (vstd::arithmetic::div_mod; requires 0 < m) changes the
// CONTEXT: n * (x % m) % m == (n * x) % m. With a literal modulus the verifier reduces SUMS by
// itself ((z % 7 + y) % 7 == (z + y) % 7), but not a reduced value inside a PRODUCT with a
// variable.
proof fn r4_mod_product(n: int, x: int, z: int)
    ensures
        (z + n * (x % 7)) % 7 == (z + n * x) % 7,
{
    // ? assert((z % 7 + x) % 7 == (z + x) % 7);
    lemma_mul_mod_noop_right(n, x, 7);  // ◀ R4
}

// R5 · `assert(P) by (nonlinear_arith) requires A;` changes the GOAL LIST: each A is a goal at that
// point, and then P is proved from the A's ALONE (not the fn's requires). This is how to bound a
// product: the ordinary solver does not multiply k <= 300 by c <= 100.
proof fn r5_product_bound(k: int, c: int)
    requires
        0 <= k <= 300,
        0 <= c <= 100,
    ensures
        k * c <= 30000,
{
    // ? assert(k * c <= 30000);
    assert(k * c <= 300 * 100) by (nonlinear_arith)
        requires
            0 <= k <= 300,  // ◀ R5
            0 <= c <= 100,  // ◀ R5
    ;
}

// R6 · a lemma call in a `proof { }` block before an exec `+` changes the CONTEXT of its overflow
// goal. Here c is the EXACT value odd(v@), with no bound of its own; the lemma's ensures
// (odd(s) <= s.len()) turns `v.len() < 255` into c < 255, so `c + 1` fits a u8.
fn r6_next(v: &[u8], c: u8) -> (d: u8)
    requires
        v.len() < 255,
        c == odd(v@),
    ensures
        d == c + 1,
{
    proof {
        r1_odd_le(v@);  // ◀ R6
    }
    c + 1
}

// R7 · `assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));` changes the CONTEXT: a
// fact about a concatenation p + w (r2_odd_concat) now speaks about the longer prefix. Without
// it the verifier does not see that the two sequences are equal, because the equality is needed
// inside a spec fn's argument.
proof fn r7_glue(s: Seq<u8>, j: int, k: int)
    requires
        0 <= j <= k <= s.len(),
    ensures
        odd(s.subrange(0, k)) == odd(s.subrange(0, j)) + odd(s.subrange(j, k)),
{
    r2_odd_concat(s.subrange(0, j), s.subrange(j, k));
    assert(s.subrange(0, j) + s.subrange(j, k) =~= s.subrange(0, k));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: how acc splits over a concatenation. Every prefix of p + q that reaches into
// q also contains all of p, so each of those q.len() prefixes adds odd(p) once more. Induction
// on q: peel q's last byte (R2), the hypothesis on q.drop_last() (R1), odd of the longer
// sequence (r2_odd_concat), and one product regrouped (R3).
proof fn w1_acc_concat(p: Seq<u8>, q: Seq<u8>)
    ensures
        acc(p + q) == acc(p) + q.len() * odd(p) + acc(q),
    decreases q.len(),
{
    if q.len() > 0 {
        assert((p + q).drop_last() =~= p + q.drop_last());  // ◀ W1
        w1_acc_concat(p, q.drop_last());  // ◀ W1
        r2_odd_concat(p, q);  // ◀ W1
        let n = q.len() as int;
        assert(n * odd(p) - odd(p) == (n - 1) * odd(p)) by (nonlinear_arith);  // ◀ W1
    }
}

// W2 · R1 + R3 + R5 + R6: odd and acc of a window v[lo..hi) of at most 300 bytes, EXACT, in u16.
// acc grows quadratically, so no linear bound `t <= i * K` keeps t + c in range. Instead the
// invariants keep the exact values, and each pass calls a bound lemma (R6) proved by induction
// (R1, R3), with the window length bounded by nonlinear_arith (R5): 300 * 301 / 2 = 45150 fits.
proof fn w2_bound(s: Seq<u8>)
    ensures
        odd(s) <= s.len(),
        acc(s) <= s.len() * (s.len() + 1) / 2,
    decreases s.len(),
{
    if s.len() > 0 {
        w2_bound(s.drop_last());  // ◀ W2
        let n = s.len() as int;
        assert(n * (n + 1) / 2 == (n - 1) * n / 2 + n) by (nonlinear_arith);  // ◀ W2
    }
}

fn w2_window(v: &[u8], lo: usize, hi: usize) -> (r: (u16, u16))
    requires
        lo <= hi <= v.len(),
        hi - lo <= 300,
    ensures
        r.0 == odd(v@.subrange(lo as int, hi as int)),
        r.1 == acc(v@.subrange(lo as int, hi as int)),
{
    let mut c: u16 = 0;
    let mut t: u16 = 0;
    for i in lo..hi
        invariant
            hi - lo <= 300,
            hi <= v.len(),
            c == odd(v@.subrange(lo as int, i as int)),
            t == acc(v@.subrange(lo as int, i as int)),
    {
        assert(v@.subrange(lo as int, i + 1).drop_last() =~= v@.subrange(lo as int, i as int));
        proof {
            w2_bound(v@.subrange(lo as int, i + 1));  // ◀ W2
            let k = i + 1 - lo;
            assert(k * (k + 1) <= 300 * 301) by (nonlinear_arith)
                requires
                    0 <= k,  // ◀ W2
                    k <= 300,  // ◀ W2
            ;
        }
        c = c + (v[i] % 2) as u16;
        t = t + c;
    }
    (c, t)
}

// W3 · R6 + R7 + an exec call: odd(v@) % 7, reduced once per window of at most 300 bytes. Each
// window end is clipped to v.len() so that w2_window's requires hold. The window's exact count
// is glued onto the prefix (r7_glue, R7) and only then reduced; a bound lemma (R6) keeps c + w.0
// in range, since w2_window's ensures give w.0's exact value and no bound.
fn w3_odd_mod7(v: &[u8]) -> (r: u16)
    ensures
        r == odd(v@) % 7,
{
    let mut c: u16 = 0;
    let mut j: usize = 0;
    while j < v.len()
        invariant
            j <= v.len(),
            c == odd(v@.subrange(0, j as int)) % 7,
        decreases v.len() - j,
    {
        let hi = if v.len() - j > 300 { j + 300 } else { v.len() };
        // ? let hi = j + 300;
        let w = w2_window(v, j, hi);
        proof {
            r7_glue(v@, j as int, hi as int);  // ◀ W3
            r1_odd_le(v@.subrange(j as int, hi as int));  // ◀ W3
        }
        c = (c + w.0) % 7;
        j = hi;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W3
    c
}

} // verus!
