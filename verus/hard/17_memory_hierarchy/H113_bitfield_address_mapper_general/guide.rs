/* Guide for H113 (General bit-field address mapper).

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
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H113_bitfield_address_mapper_general/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H113` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no address fields, no widths).
Assumed: Verus basics (fn, proof fn, requires/ensures, assert, proof { } blocks in exec code,
for loops with invariants, Vec push), u64 and nat/int, `x as nat`. M204 (Tag, index, offset
round trip) met the vstd::bits lemmas, pow2, lemma_breakdown and by (nonlinear_arith); M037
(Prefix sums) met loops that build a Vec.
*/
use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_adds, lemma2_to64};
use vstd::arithmetic::div_mod::{lemma_breakdown, lemma_small_mod, lemma_mod_multiples_vanish};
use vstd::bits::{low_bits_mask, lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, lemma_u64_low_bits_mask_is_mod};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A log stores records one after another; record j has a 4-byte header and s[j] payload bytes.
// tot(s, k) = the bytes taken by the first k records, so record k starts at byte tot(s, k).
pub open spec fn tot(s: Seq<u64>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { tot(s, n - 1) + 4 + s[n - 1] as nat }
}

// ==== Part R ==================================================================================

// R1 · a recursive proof fn is a proof by INDUCTION and changes the CONTEXT: the call on k - 1
// gives the lemma's ensures at k - 1 (the induction hypothesis), and the verifier unfolds tot(s, k)
// once by itself to finish the step. `decreases k` makes the call a GOAL list entry (k - 1 is
// smaller and >= 0); the `if k > 0` guard supplies it. With no call, nothing is known about k - 1.
proof fn r1_induction(s: Seq<u64>, k: int)
    requires
        0 <= k <= s.len(),
        forall|j: int| 0 <= j < s.len() ==> s[j] <= 1500,
    ensures
        tot(s, k) <= k * 1504,
    decreases k,
{
    if k > 0 {
        // ? assert(tot(s, k - 1) <= (k - 1) * 1504);
        r1_induction(s, k - 1);  // ◀ R1
    }
}

// R2 · the vstd::bits lemmas for & and >> change the CONTEXT (M204):
//   lemma_u64_low_bits_mask_is_mod(x, n):  x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)
//   lemma_u64_pow2_no_overflow(n):         0 < pow2(n) < u64::MAX, so that `as u64` is exact
//   lemma_u64_shr_is_div(y, s):            y >> s == y / pow2(s)   (s: u64, s < 64)
// Here the low b bits are kept first, then shifted down by s.
fn r2_mask_shift(x: u64, m: u64, b: u64, s: u64) -> (r: u64)
    requires
        b < 64,
        s < 64,
        m == low_bits_mask(b as nat),
    ensures
        r == (x as nat % pow2(b as nat)) / pow2(s as nat),
{
    let y = x & m;
    proof {
        lemma_u64_low_bits_mask_is_mod(x, b as nat);  // ◀ R2
        lemma_u64_pow2_no_overflow(b as nat);  // ◀ R2
        lemma_u64_shr_is_div(y, s);  // ◀ R2
    }
    y >> s
}

// R3 · `lemma_pow2_pos(e);` and `lemma_pow2_adds(e1, e2);` change the CONTEXT: pow2(e) > 0, and
// pow2(e1 + e2) == pow2(e1) * pow2(e2), in that product order. A position that is a sum (start of
// a field plus its width) becomes a product, which the div/mod lemmas talk about.
proof fn r3_pow2(x: nat, e1: nat, e2: nat)
    ensures
        x % pow2(e1 + e2) < pow2(e1) * pow2(e2),
{
    lemma_pow2_pos(e1 + e2);  // ◀ R3
    lemma_pow2_adds(e1, e2);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F from A alone, with products
// of variables. Two shapes recur: a BOUND (a low part r < d plus c units of d stays below m units
// of d when c < m) and a CANCELLATION (u * d == v * d with d > 0 gives u == v). The verifier does
// neither by itself.
proof fn r4_nonlinear(r: nat, c: nat, d: nat, m: nat, u: nat, v: nat)
    requires
        r < d,
        c < m,
        u * d == v * d,
    ensures
        r + c * d < d * m,
        u == v,
{
    // ? assert(c * d < m * d);
    assert(r + c * d < d * m) by (nonlinear_arith) requires r < d, c < m;  // ◀ R4
    assert(u == v) by (nonlinear_arith) requires d > 0, u * d == v * d;  // ◀ R4
}

// R5 · `lemma_u64_shl_is_mul(x, s);` changes the CONTEXT: x << s == x * pow2(s). Its requires
// x * pow2(s) <= u64::MAX is a GOAL at the call. For x = 1 lemma_u64_pow2_no_overflow(s) gives it
// (M204's mask); for a general x < pow2(k) it is a bound: x * pow2(s) <= pow2(k) * pow2(s)
// (R4's nonlinear_arith), which is pow2(k + s) (R3), which fits when k + s < 64.
fn r5_shl(x: u64, k: u64, s: u64) -> (r: u64)
    requires
        k + s < 64,
        x < pow2(k as nat),
    ensures
        r == x * pow2(s as nat),
{
    proof {
        lemma_pow2_adds(k as nat, s as nat);  // ◀ R5
        lemma_u64_pow2_no_overflow((k + s) as nat);  // ◀ R5
        assert(x * pow2(s as nat) <= pow2(k as nat) * pow2(s as nat)) by (nonlinear_arith) requires x < pow2(k as nat);  // ◀ R5
        lemma_u64_shl_is_mul(x, s);  // ◀ R5
    }
    x << s
}

// R6 · `lemma_breakdown(x, y, z);` (requires 0 <= x, 0 < y, 0 < z, GOALS at the call) changes the
// CONTEXT: x % (y * z) == y * ((x / y) % z) + x % y. It cuts the part of x below y * z once more,
// at y: the low part x % y, plus the next digit (x / y) % z in units of y. The lemma writes the
// product y * (...). A goal that writes (...) * y, as here, is not matched to it: state the swap
// by (nonlinear_arith). (Other goals of this shape were matched without the swap, for example
// after a `let` names the digit: that varies, so when the postcondition fails, add the swap.)
proof fn r6_breakdown(x: nat, y: nat, z: nat)
    requires
        y > 0,
        z > 0,
    ensures
        x % (y * z) - x % y == ((x / y) % z) * y,
{
    lemma_breakdown(x as int, y as int, z as int);  // ◀ R6
    assert(y * ((x / y) % z) == ((x / y) % z) * y) by (nonlinear_arith);  // ◀ R6
}

// R7 · `lemma2_to64();` changes the CONTEXT: pow2(0) == 1, pow2(1) == 2, ..., pow2(64) as literals.
// pow2 is opaque, so without it even pow2(0) == 1 is unknown. The base case of an induction over
// bit positions (position 0) needs it: x / pow2(0) and x % pow2(0) are then x / 1 and x % 1.
proof fn r7_literals(x: nat)
    ensures
        x / pow2(0) == x,
        x % pow2(0) == 0,
        pow2(10) == 1024,
{
    // ? assert(pow2(0) == 1);
    lemma2_to64();  // ◀ R7
}

// R8 · two remainder lemmas change the CONTEXT (both need 0 < m, a GOAL at the call):
//   lemma_mod_multiples_vanish(a, b, m):  (m * a + b) % m == b % m   (int arguments; m first in
//                                          the product)
//   lemma_small_mod(x, m)                 (nat arguments; x < m):  x % m == x
// Together: adding whole multiples of m to something below m leaves it as the remainder.
proof fn r8_remainder(a: nat, b: nat, m: nat)
    requires
        b < m,
    ensures
        (m * a + b) % m == b,
{
    lemma_mod_multiples_vanish(a as int, b as int, m as int);  // ◀ R8
    lemma_small_mod(b, m);  // ◀ R8
}

// R9 · `assert forall|k: int| P(k) implies Q(k) by { ... }` changes the CONTEXT: afterwards
// forall k. P(k) ==> Q(k) is known. Inside the braces k is a fresh variable with P(k) known, and
// the goal is Q(k): call a lemma at that k there. This is how an ensures `forall` is proved from a
// lemma about one k.
proof fn r9_forall(s: Seq<u64>)
    requires
        forall|j: int| 0 <= j < s.len() ==> s[j] <= 1500,
    ensures
        forall|k: int| 0 <= k <= s.len() ==> tot(s, k) <= k * 1504,
{
    assert forall|k: int| 0 <= k <= s.len() implies tot(s, k) <= k * 1504 by {
        r1_induction(s, k);  // ◀ R9
    }
}

// ==== Part W ==================================================================================

// W1 · R1 inside a loop: the start of every record of the log, with a running offset o.
//   invariant: o is where record i starts (tot), and the Vec holds every start so far;
//   in the body: the induction lemma at i + 1 bounds o + 4 + s[i], so the addition fits.
// In the proof block i is a usize: `i + 1` is accepted where the lemma takes an int, but a
// sequence index in spec code needs `as int` (s@[i as int]; s@[i] is a type error).
fn w1_starts(s: &Vec<u64>) -> (st: Vec<u64>)
    requires
        s.len() <= 1000,
        forall|j: int| 0 <= j < s.len() ==> s[j] <= 1500,
    ensures
        st.len() == s.len(),
        forall|k: int| 0 <= k < s.len() ==> st[k] == tot(s@, k),
{
    let mut st: Vec<u64> = Vec::new();
    let mut o: u64 = 0;
    for i in 0..s.len()
        invariant
            s.len() <= 1000,
            forall|j: int| 0 <= j < s.len() ==> s[j] <= 1500,
            o == tot(s@, i as int),  // ◀ W1
            st.len() == i,
            forall|k: int| 0 <= k < i ==> st[k] == tot(s@, k),
    {
        proof {
            r1_induction(s@, i + 1);  // ◀ W1
        }
        st.push(o);
        o = o + 4 + s[i];
    }
    st
}

// W2 · R3 + R4 + R8: a DMA engine copies x bytes, then n more bursts of 2^(e+c) bytes each. The
// offset within a 2^e-byte block, x % 2^e, does not change: each burst is pow2(e) * pow2(c) (R3),
// regrouped with pow2(e) first (R4, the product order R8's lemma reads), then dropped (R8).
// The `let` names p and q stand in the regrouping; inside a nonlinear assert a `let` name is
// opaque (the probe: even p == pow2(e) is unknown there), so a fact about p goes in `requires`.
proof fn w2_aligned(x: nat, e: nat, c: nat, n: nat)
    ensures
        (x + n * pow2(e + c)) % pow2(e) == x % pow2(e),
{
    let p = pow2(e);
    let q = pow2(c);
    // ? assert(p == pow2(e)) by (nonlinear_arith);
    lemma_pow2_pos(e);  // ◀ W2
    lemma_pow2_adds(e, c);  // ◀ W2
    assert(x + n * (p * q) == p * (n * q) + x) by (nonlinear_arith);  // ◀ W2
    lemma_mod_multiples_vanish((n * q) as int, x as int, p as int);  // ◀ W2
}

} // verus!
