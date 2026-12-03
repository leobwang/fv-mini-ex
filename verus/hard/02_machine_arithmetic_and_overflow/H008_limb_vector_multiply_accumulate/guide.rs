/* Guide for H008 (Multiply-accumulate a limb vector by a word (mpn_addmul_1)).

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
    shows which part the verifier could not prove. Fix the clause under `failed this
    postcondition`, not every clause the tree marks ✘.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/02_machine_arithmetic_and_overflow/H008_limb_vector_multiply_accumulate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H008` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no multiply-accumulate into a
vector, no 64-bit limbs, no carry word across a loop).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn); M014 (loop isolation); M018 (`=~=` on prefixes, s.drop_last());
E083 (a u128 multiply-accumulate split into two words); M021 and M025
(`assert … by (nonlinear_arith) requires …`, a little-endian value spec). R4, R5 and R6 recall
those.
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

// R1 · `v.set(i, x)` on a `&mut Vec` changes the CONTEXT: afterwards v@ is the previous v@ with
// entry i replaced by x (`update`), so the length and every other entry are unchanged. In the
// `ensures`, old(v) is v on entry and final(v) is v on return; in the body, v is v now.
fn r1_set(v: &mut Vec<u32>, x: u32)
    requires
        old(v).len() == 4,
    ensures
        final(v).len() == 4,
        final(v)[2] == x,
        final(v)[0] == old(v)[0],
{
    v.set(2, x);  // ◀ R1
    // ? assert(v@ =~= old(v)@.update(2, x));
}

// R2 · a loop that rewrites a `&mut Vec` in place keeps two invariants besides its main one
// (they change the GOAL LIST). `v.len() == n`: the loop modifies v, so inside and after it
// nothing is known about v that the invariant does not say, not even its length. And
// `forall|j| i <= j < n ==> v[j] == old(v)[j]`: the entries not yet written still hold their
// values on entry, so at pass i the verifier knows that v[i] is old(v)[i].
fn r2_halve(v: &mut Vec<u32>)
    ensures
        final(v).len() == old(v).len(),
        forall|j: int| 0 <= j < old(v).len() ==> final(v)[j] == old(v)[j] / 2,
{
    let n = v.len();
    for i in 0..n
        invariant
            n == old(v).len(),
            v.len() == n,  // ◀ R2
            forall|j: int| i <= j < n ==> v[j] == old(v)[j],  // ◀ R2
            forall|j: int| 0 <= j < i ==> v[j] == old(v)[j] / 2,
    {
        // ? assert(v[i as int] == old(v)[i as int]);
        let x = v[i];
        v.set(i, x / 2);
    }
}

// R3 · `let ghost prev = v@;` before a write, then `assert(v@.subrange(0, i) =~= prev.subrange(0, i));`
// after it, change the CONTEXT. The snapshot names v as it was just before the write (old(v) is v
// at the start of the function, not of this pass). A write at position i leaves the prefix below
// i equal, but a spec fn applied to the two prefixes (big here) is equal only once the verifier
// has compared the prefixes element by element: that is what the `=~=` assert does.
fn r3_prefix_kept(v: &mut Vec<u32>, i: usize, x: u32)
    requires
        i < old(v).len(),
    ensures
        big(final(v)@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)),
{
    let ghost prev = v@;
    v.set(i, x);
    // ? assert(v@.subrange(0, i as int) == prev.subrange(0, i as int));
    // ? assert(big(v@.subrange(0, i as int)) == big(prev.subrange(0, i as int)));
    assert(v@.subrange(0, i as int) =~= prev.subrange(0, i as int));  // ◀ R3
}

// R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: big
// peels off the last limb, so unfolding big on the prefix of length k + 1 needs "that prefix
// without its last limb is the prefix of length k" (M018, M025). The weight radix(k + 1) unfolds
// to 2^32 * radix(k) by itself.
proof fn r4_unfold(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        big(s.subrange(0, k + 1)) == big(s.subrange(0, k)) + s[k] * radix(k as nat),
{
    // ? assert(radix((k + 1) as nat) == 0x1_0000_0000 * radix(k as nat));
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R4
}

// R5 · a TIGHT product bound before a widened multiply-accumulate changes the GOAL LIST (E083):
// the `+ z` after the `*` is an overflow goal too. The type's maximum covers the `*` only; the
// largest product of two u32, u32::MAX * u32::MAX = 2^64 - 2^33 + 1, leaves room for two more
// u32. The split uses `/` and `%` by the literal 2^32: `>> 32` and a truncating `as u32` have
// unknown values.
fn r5_mac(x: u32, y: u32, z: u32) -> (r: (u32, u32))
    ensures
        r.0 * 0x1_0000_0000 + r.1 == x * y + z,
{
    assert(x * y <= u64::MAX) by (nonlinear_arith);  // the type's maximum: enough for the `*` alone
    // ? assert(x * y + z <= u64::MAX);
    assert(x * y <= u32::MAX * u32::MAX) by (nonlinear_arith);  // ◀ R5
    let t = (x as u64) * (y as u64) + (z as u64);
    // ? assert(((t >> 32) as u32) == t / 0x1_0000_0000);
    // ? assert((t as u32) == t % 0x1_0000_0000);
    ((t / 0x1_0000_0000) as u32, (t % 0x1_0000_0000) as u32)
}

// R6 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL: F is proved from A alone,
// with reasoning about products (M021, M025). Here a word equation x == hi * b + lo is weighed by
// a limb weight p. Without `by (nonlinear_arith)` the solver does not distribute p over a sum;
// with it but without `requires`, the block does not see x == hi * b + lo.
proof fn r6_weigh(x: int, b: int, hi: int, lo: int, p: int)
    requires
        x == hi * b + lo,
    ensures
        lo * p + hi * (b * p) == x * p,
{
    // ? assert(lo * p + hi * (b * p) == x * p);
    // ? assert(lo * p + hi * (b * p) == x * p) by (nonlinear_arith);
    assert(lo * p + hi * (b * p) == x * p) by (nonlinear_arith) requires x == hi * b + lo;  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4 + R6: add a into v in place, digit by digit, when no digit sum
// overflows (so there is no carry). The value invariant compares three prefixes of length i:
// the written part of v, the same part of old(v), and a's. In the body: snapshot v (R3), write
// (R1), keep the low prefix (R3), unfold the three prefixes (R4), weigh the digit equation (R6).
// After the loop: each prefix of full length is the whole sequence.
fn w1_add_digits(v: &mut Vec<u32>, a: &Vec<u32>)
    requires
        old(v).len() == a.len(),
        forall|j: int| 0 <= j < a.len() ==> old(v)[j] + a[j] < 0x1_0000_0000,
    ensures
        final(v).len() == a.len(),
        big(final(v)@) == big(old(v)@) + big(a@),
{
    let n = a.len();
    for i in 0..n
        invariant
            n == a.len(),
            n == old(v).len(),
            v.len() == n,
            forall|j: int| 0 <= j < n ==> old(v)[j] + a[j] < 0x1_0000_0000,
            forall|j: int| i <= j < n ==> v[j] == old(v)[j],
            big(v@.subrange(0, i as int)) == big(old(v)@.subrange(0, i as int)) + big(a@.subrange(0, i as int)),  // ◀ W1
    {
        let ghost prev = v@;
        let vi = v[i];
        let ai = a[i];
        let d = vi + ai;
        v.set(i, d);
        assert(v@.subrange(0, i as int) =~= prev.subrange(0, i as int));  // ◀ W1
        proof {
            r4_unfold(v@, i as int);  // ◀ W1
            r4_unfold(old(v)@, i as int);  // ◀ W1
            r4_unfold(a@, i as int);  // ◀ W1
        }
        let ghost p = radix(i as nat);
        // ? assert(d * p == old(v)[i as int] * p + ai * p) by (nonlinear_arith) requires d == old(v)[i as int] + ai;
        assert(d * p == vi * p + ai * p) by (nonlinear_arith) requires d == vi + ai;  // ◀ W1
    }
    assert(v@.subrange(0, n as int) =~= v@);  // ◀ W1
    assert(old(v)@.subrange(0, n as int) =~= old(v)@);  // ◀ W1
    assert(a@.subrange(0, n as int) =~= a@);  // ◀ W1
}

// W2 · R5 + R6: a two-limb number d0 + d1 * 2^32 times one word y, as a three-limb result. Each
// limb's product goes through R5, the high word of limb 0 riding into limb 1 as its `z`. One
// nonlinear step, with both limb equations as its `requires`, closes the algebra: the
// distribution of y over the limbs and the weighing of limb 1 by 2^32, at once.
fn w2_two_limbs_times(d0: u32, d1: u32, y: u32) -> (r: (u32, u32, u32))
    ensures
        r.0 + r.1 * 0x1_0000_0000 + r.2 * 0x1_0000_0000_0000_0000 == (d0 + d1 * 0x1_0000_0000) * y,
{
    let (h0, l0) = r5_mac(d0, y, 0);
    let (h1, l1) = r5_mac(d1, y, h0);
    assert(l0 + l1 * 0x1_0000_0000 + h1 * 0x1_0000_0000_0000_0000 == (d0 + d1 * 0x1_0000_0000) * y) by (nonlinear_arith) requires h0 * 0x1_0000_0000 + l0 == d0 * y + 0, h1 * 0x1_0000_0000 + l1 == d1 * y + h0;  // ◀ W2
    (l0, l1, h1)
}

} // verus!
