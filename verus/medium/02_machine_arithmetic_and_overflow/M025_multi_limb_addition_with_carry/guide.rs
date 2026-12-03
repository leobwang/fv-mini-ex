/* Guide for M025 (Multi-limb addition with carry (mpn_add_n)).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M025_multi_limb_addition_with_carry/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M025` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no two-vector addition, no
64-bit limbs).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn); M014 (loop isolation); M015 (Vec::push and r.len() == i); M018
(`=~=` on prefixes, s.drop_last()); M019 and M021 (`assert … by (nonlinear_arith) requires …`).
R3, R6 and R7 recall those.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Limbs here are u32, so the base is 2^32. radix(k) = (2^32)^k is the weight of limb k, and
// big(s) = s[0] + s[1] * 2^32 + s[2] * 2^64 + ... is the number whose limbs are s, least
// significant first. Like most recursive spec fns on sequences, big peels off the LAST limb.
pub open spec fn radix(k: nat) -> int
    decreases k,
{
    if k == 0 { 1 } else { 0x1_0000_0000 * radix((k - 1) as nat) }
}

pub open spec fn big(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { big(s.drop_last()) + s.last() * radix((s.len() - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `let s = x.wrapping_add(y);` and the carry test `s < x` change the CONTEXT. vstd's spec of
// wrapping_add is a linear case split, `if x + y > u32::MAX { x + y - 2^32 } else { x + y }`,
// with no overflow goal. The sum wrapped exactly when s came out below x, so after
// `if s < x { c = 1; }` the verifier knows x + y == s + c * 2^32 by itself: both branches are
// linear, so no step is needed for the arithmetic.
fn r1_add_carry(x: u32, y: u32) -> (r: (u32, u32))
    ensures
        r.0 <= 1,
        r.0 * 0x1_0000_0000 + r.1 == x + y,
{
    // ? let bad: u32 = x + y;
    let s = x.wrapping_add(y);
    // ? assert(s == x + y);
    // ? assert(s < x <==> x + y >= 0x1_0000_0000);
    let mut c: u32 = 0;
    if s < x { c = 1; }  // ◀ R1
    (c, s)
}

// R2 · a bound on the incoming carry or borrow, here `requires b <= 1`, changes the CONTEXT: the
// two borrows of one limb are then never both 1, so the outgoing borrow b1 + b2 is again a bit.
// Without the bound the limb equation still holds (wrapping_sub's spec, x - y plus 2^32 when that
// is negative, is exact for any b), but b1 + b2 can be 2. A carry chain keeps this bound as a
// loop invariant.
fn r2_sub_borrow(x: u32, y: u32, b: u32) -> (r: (u32, u32))
    requires
        b <= 1,  // ◀ R2
    ensures
        r.0 <= 1,
        r.1 == x - y - b + r.0 * 0x1_0000_0000,
{
    let d1 = x.wrapping_sub(y);
    let b1: u32 = if x < y { 1 } else { 0 };
    let d = d1.wrapping_sub(b);
    let b2: u32 = if d1 < b { 1 } else { 0 };
    // ? assert(b1 + b2 <= 1);
    (b1 + b2, d)
}

// R3 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: big
// peels off the last limb, so unfolding big on the prefix of length k + 1 needs "that prefix
// without its last limb is the prefix of length k", which the verifier does not see by itself
// (M018). Afterwards big of the longer prefix is big of the shorter one plus limb k times its
// weight.
proof fn r3_prefix(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        big(s.subrange(0, k + 1)) == big(s.subrange(0, k)) + s[k] * radix(k as nat),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R3
}

// R4 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT: the same unfolding for a
// sequence that grew by a push. After it, big(s.push(x)) is big(s) plus x times the weight of
// the new top position. The weight radix(k + 1) unfolds to 2^32 * radix(k) by itself.
proof fn r4_push(s: Seq<u32>, x: u32)
    ensures
        big(s.push(x)) == big(s) + x * radix(s.len()),
{
    assert(s.push(x).drop_last() =~= s);  // ◀ R4
    // ? assert(radix(s.len() + 1) == 0x1_0000_0000 * radix(s.len()));
}

// R5 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved from A alone,
// with reasoning about products. Here it multiplies a limb equation by the limb's weight p.
// Verus does not distribute p over a sum by itself, so x * p + c * p is not linked to
// (x + c) * p without this step, and the block sees only its `requires`.
proof fn r5_scale(x: int, c: int, s: int, c2: int, p: int)
    requires
        x + c == s + c2 * 0x1_0000_0000,
    ensures
        x * p + c * p == s * p + c2 * (0x1_0000_0000 * p),
{
    // ? assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p));
    // ? assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith);
    assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith) requires x + c == s + c2 * 0x1_0000_0000;  // ◀ R5
}

// R6 · `assert(s.subrange(0, s.len() as int) =~= s);` changes the CONTEXT: after a loop the
// invariant speaks about the prefix of full length, and the ensures about the whole sequence.
// The verifier does not identify the two by itself (M018).
proof fn r6_whole(s: Seq<u32>)
    ensures
        big(s.subrange(0, s.len() as int)) == big(s),
{
    assert(s.subrange(0, s.len() as int) =~= s);  // ◀ R6
}

// R7 · loop isolation (M014) changes the CONTEXT inside a loop: the function's `requires` are not
// known there. A loop over v that also reads w[i] needs v.len() == w.len() restated in the
// invariant, or the index w[i] is not known to be in bounds.
fn r7_restate(v: &Vec<u32>, w: &Vec<u32>) -> (n: usize)
    requires
        v.len() == w.len(),
    ensures
        n <= v.len(),
{
    let mut n: usize = 0;
    for i in 0..v.len()
        invariant
            v.len() == w.len(),  // ◀ R7
            n <= i,
    {
        if v[i] == w[i] {
            n = n + 1;
        }
    }
    n
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4 + R5 + R6: add one word w to a number with u32 limbs (GMP's mpn_add_1). The
// carry c starts as w and after limb 0 is a bit. Invariant: the low i limbs of r plus the carry,
// at weight radix(i), equal the low i limbs of v plus w. In the body: one wrapping add with its
// carry test (R1), then a proof block with the push unfolding (R4), the prefix unfolding (R3) and
// the limb equation times the weight p (R5). After the loop: the full prefix is v@ (R6).
fn w1_add_1(v: &Vec<u32>, w: u32) -> (r: (Vec<u32>, u32))
    ensures
        r.0.len() == v.len(),
        big(r.0@) + r.1 * radix(v.len() as nat) == big(v@) + w,
{
    let mut r: Vec<u32> = Vec::new();
    let mut c: u32 = w;
    for i in 0..v.len()
        invariant
            r.len() == i,
            big(r@) + c * radix(i as nat) == big(v@.subrange(0, i as int)) + w,
    {
        let x = v[i];
        let s = x.wrapping_add(c);
        let c2: u32 = if s < x { 1 } else { 0 };
        proof {
            let p = radix(i as nat);
            assert(r@.push(s).drop_last() =~= r@);  // ◀ W1
            assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
            assert(x * p + c * p == s * p + c2 * (0x1_0000_0000 * p)) by (nonlinear_arith) requires x + c == s + c2 * 0x1_0000_0000;  // ◀ W1
        }
        r.push(s);
        c = c2;
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    (r, c)
}

} // verus!
