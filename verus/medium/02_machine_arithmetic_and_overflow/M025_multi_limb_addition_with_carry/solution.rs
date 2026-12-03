// M025 | Multi-limb addition with carry (mpn_add_n) | 10-15 min | carry chain, wrapping_add, carry detection, prefix-value invariant, =~=, nonlinear_arith
// GOAL
//   A big number is stored as a vector of 64-bit words called limbs, least significant first
//   (little-endian): with B = 2^64, the limbs s[0], s[1], ..., s[n-1] stand for
//   value(s) = s[0] + s[1]*B + ... + s[n-1]*B^(n-1), and base_pow(k) = B^k is the weight of
//   limb k. Add two numbers of n limbs each, as mpn_add_n does (the n-limb add of GMP, the GNU
//   Multiple Precision Arithmetic Library): return the n sum limbs r.0 and the carry out of the
//   top limb r.1, a 0 or a 1, so that value(r.0) + r.1 * B^n == value(a) + value(b) over
//   unbounded integers. The named subset of mpn_add_n: equal lengths, a fresh output vector, no
//   aliasing. Every limb must be computed in u64 with its carry detected, as mpn_add_n does on a
//   machine with no wider word. Banned: the wider types u128 and i128, which would compute
//   x + y + c without a carry test, and the `nonlinear` attribute, which turns on nonlinear
//   reasoning for a whole function.
// BANNED: u128, i128, nonlinear
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · add_n
  One pass from limb 0 (least significant) up, with a carry c: u64 passed from each limb to the
  next, as in GMP's generic C code for mpn_add_n.
  1. let mut r: Vec<u64> = Vec::new(); let mut c: u64 = 0; then for i in 0..a.len().
  2. Invariants. Inside the loop the `requires` are not known, so restate what you need:
       a.len() == b.len()           restated, so that b[i] is in bounds                          R7
       r.len() == i                 where the next push lands
       c <= 1                       the carry is a bit                                           R2
       value(r@) + c * base_pow(i as nat)
           == value(a@.subrange(0, i as int)) + value(b@.subrange(0, i as int))
                                    the low i limbs are added; c is the carry out of them
  3. Body: the limb sum x + y + c, with x = a[i] and y = b[i], in two wrapping adds, each
     followed by its own carry test:
       s1 = x.wrapping_add(y),  c1 = 1 when s1 < x, else 0                                       R1
       s = s1.wrapping_add(c),  c2 = 1 when s < s1, else 0                                       R1
     Afterwards x + y + c == s + (c1 + c2) * 2^64 is known with no step. With c <= 1 the two
     carries are never both 1, so the new carry c1 + c2 is again <= 1 (R2).
  4. A proof block before r.push(s), with p = base_pow(i as nat):
       value unfolded on r after the push (r@ is still the old r here)                           R4
       value unfolded one limb on the prefixes of a and b of length i + 1                        R3
       the limb equation multiplied by the limb weight p:                                        R5
         assert(x * p + y * p + c * p == s * p + (c1 + c2) * (0x1_0000_0000_0000_0000 * p))
             by (nonlinear_arith) requires x + y + c == s + (c1 + c2) * 0x1_0000_0000_0000_0000;
     Then r.push(s); c = c1 + c2;. base_pow(i + 1) == 2^64 * base_pow(i) needs no step.
  5. After the loop: the prefixes of length a.len() are all of a@ and b@; return (r, c).         R6
  Checkpoints. The naive body `let s = x + y + c;`: "possible arithmetic underflow/overflow" on
  it, tree ✘ x + y < 18446744073709551616. Without the R4 step, either R3 step or the R5 step:
  "invariant not satisfied at end of loop body" on the value invariant. The R5 step without its
  `requires`: "assertion failed" on that assert. Without the invariant c <= 1: "postcondition
  not satisfied" on r.1 <= 1. Without the restated a.len() == b.len(): "precondition not
  satisfied" on b[i], and "assertion failed" on the R3 step for b (plain ./check prints only the
  last 25 lines of output: run ./check -v verus M025 to see both). Without the R6 step after the
  loop: "postcondition not satisfied" on the value clause. When a postcondition fails, fix the
  clause under `failed this postcondition`, not every clause the tree marks ✘.
*/
// BEGIN SPEC
spec fn base_pow(k: nat) -> int
    decreases k,
{
    if k == 0 { 1 } else { 0x1_0000_0000_0000_0000 * base_pow((k - 1) as nat) }
}

spec fn value(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { value(s.drop_last()) + s.last() * base_pow((s.len() - 1) as nat) }
}

fn add_n(a: &Vec<u64>, b: &Vec<u64>) -> (r: (Vec<u64>, u64))
    requires
        a.len() == b.len(),
    ensures
        r.0.len() == a.len(),
        r.1 <= 1,
        value(r.0@) + r.1 * base_pow(a.len() as nat) == value(a@) + value(b@),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    let mut c: u64 = 0;
    for i in 0..a.len()
        invariant
            a.len() == b.len(),
            r.len() == i,
            c <= 1,  // WHY: without it c1 + c2 could be 2, and r.1 <= 1 fails
            value(r@) + c * base_pow(i as nat) == value(a@.subrange(0, i as int)) + value(
                b@.subrange(0, i as int),
            ),
    {
        let x = a[i];
        let y = b[i];
        let s1 = x.wrapping_add(y);
        let c1: u64 = if s1 < x { 1 } else { 0 };  // WHY: x + y wrapped iff the sum is below x
        let s = s1.wrapping_add(c);
        let c2: u64 = if s < s1 { 1 } else { 0 };
        proof {
            let p = base_pow(i as nat);
            assert(r@.push(s).drop_last() =~= r@);
            assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));
            assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
            // WHY: Verus does not distribute p over a sum by itself
            assert(x * p + y * p + c * p == s * p + (c1 + c2) * (0x1_0000_0000_0000_0000 * p))
                by (nonlinear_arith)
                requires x + y + c == s + (c1 + c2) * 0x1_0000_0000_0000_0000;
        }
        r.push(s);
        c = c1 + c2;
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);
    assert(b@.subrange(0, b.len() as int) =~= b@);
    (r, c)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. W1 is this exercise with one vector and one carry: copy its loop shape. The limb sum now has
    three inputs (x, y and the carry), so it takes two wrapping adds, each with its carry test
    (R1), and the carry stays a bit only if the invariant says c <= 1 (R2).
H2. The proof block goes before r.push(s), so that r@ there is still the old r: R4 is then
    assert(r@.push(s).drop_last() =~= r@);. R3 for a is
    assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));, and the same for b.
    In the R5 step, p is base_pow(i as nat) and c is the carry coming IN (before c = c1 + c2).
    After the loop, R6 for a and for b: assert(a@.subrange(0, a.len() as int) =~= a@);.
H3. Body:
      let x = a[i]; let y = b[i];
      let s1 = x.wrapping_add(y); let c1: u64 = if s1 < x { 1 } else { 0 };
      let s = s1.wrapping_add(c); let c2: u64 = if s < s1 { 1 } else { 0 };
      proof { let p = base_pow(i as nat);
              assert(r@.push(s).drop_last() =~= r@);
              assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));
              assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
              assert(x * p + y * p + c * p == …) by (nonlinear_arith) requires …;  (SKELETON step 4) }
      r.push(s); c = c1 + c2;
    After the loop: the two R6 steps of H2, then (r, c).
*/
