// H008 | Multiply-accumulate a limb vector by a word (mpn_addmul_1) | 1-2 h | &mut Vec with old/final, Vec::set, u128 multiply-accumulate, carry word, prefix-value invariant over three sequences, ghost snapshot, nonlinear_arith on plain ints, milestones
// GOAL
//   A natural number is stored as a Vec<u64> of limbs (base-2^64 digits), least significant
//   first: with base_pow(k) = (2^64)^k, value(s) = s[0] * base_pow(0) + s[1] * base_pow(1) + ...
//   Write GMP's mpn_addmul_1 on the subset "equal lengths n, r and a not aliased" (which &mut
//   and & guarantee): add a * w to r in place, for one word w, and return the carry-out word c,
//   so that value(final r) + c * base_pow(n) == value(old r) + value(a) * w over unbounded
//   integers. old(r) is r on entry and final(r) is r on return. A limb's a[i] * w + r[i] + c
//   needs 128 bits, so u128 is allowed for it. Banned: the `nonlinear` attribute, which turns
//   on nonlinear reasoning for a whole function; each product fact is a `by (nonlinear_arith)`
//   step.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · addmul_1
  One pass over the limbs, low to high, with a carry word c (start 0). At limb i compute the
  128-bit a[i] * w + r[i] + c: its low word goes into r[i], its high word is the next carry.
  The four milestones below the spec are the facts one pass needs; prove them first.
  1. mul_add_wide (milestone): E083's function. Bound the product first with exactly
       assert(x * y <= u64::MAX * u64::MAX) by (nonlinear_arith);
     then the sum in u128, split by / and % 0x1_0000_0000_0000_0000, cast to u64.         R5
  2. lemma_value_prefix_step (milestone): value of a prefix one limb longer.                R4
  3. lemma_value_ignores_tail (milestone): sequences that agree below i have the same
     prefix value.                                                                          R3
  4. lemma_mac_step (milestone): the algebra of one pass on plain ints, in one step:
       assert((rv + lo * p) + hi * (0x1_0000_0000_0000_0000 * p)
               == (ov + ri * p) + (av + ai * p) * w)
           by (nonlinear_arith)
           requires
               rv + c * p == ov + av * w,
               ai * w + ri + c == hi * 0x1_0000_0000_0000_0000 + lo;                       R6
  5. addmul_1: let n = a.len(); let mut c: u64 = 0; for i in 0..n, with invariants:
       n == a.len()                        from `let n` before the loop, which the loop
                                           forgets (loop isolation)
       old(r).len() == n                   restated from `requires` (loop isolation)
       r.len() == n                        the loop writes r, so its length is forgotten   R2
       the untouched-limbs invariant: every limb from i on is still old(r)'s               R2
       the value invariant: the GOAL's equation on the prefixes r[0..i), old(r)[0..i),
       a[0..i), with c at weight base_pow(i) in place of base_pow(n)                        W1
  6. Body: a ghost snapshot prev of r@ (R3), the limb's (hi, lo) from milestone 1, r.set
     (R1), then a proof { } block after the write: milestone 2 on each of the three
     sequences, milestone 3 to carry r's prefix over the write, and milestone 4 with the
     arguments its comment lists. Those are ints, so cast each word (`hi as int`, ...);
     ri is old(r)[i], not r[i], which already holds lo. Then c = hi.
     base_pow(i + 1) == 2^64 * base_pow(i) needs no step (R4's probe).               R1 R3 W2
  7. After the loop: r@, old(r)@ and a@ each equal their subrange(0, n) (=~=).              W1
  Checkpoints. Without n == a.len() in the invariant: "precondition not satisfied" on the
  mul_add_wide line (a[i]) and on milestone 2 for a@. Without old(r).len() == n: the same
  on milestone 2 for old(r)@. Without r.len() == n: "precondition not satisfied" on r[i]
  and r.set, "assertion failed" on the r@ =~=, "postcondition not satisfied" on
  final(r).len() == a.len(). Without the untouched-limbs invariant: "precondition not
  satisfied" on the milestone 4 call (its second requires). Without any one proof line of
  step 6: "invariant not satisfied at end of loop body" on the value invariant. Without
  one =~= of step 7: "postcondition not satisfied" on the value clause. The naive body
  x * y + z + c in u64: "possible arithmetic underflow/overflow". In mul_add_wide, without
  the bound, or with x * y <= u128::MAX: "possible arithmetic underflow/overflow" on the
  u128 line; with (t >> 64) as u64 or t as u64: "postcondition not satisfied". Milestone 4
  with an empty body: "postcondition not satisfied"; with the step but no requires:
  "assertion failed". old(r) inside a nonlinear_arith assert: "`old` is not supported in
  `nonlinear_arith` assert" (nothing is verified). In milestones 2 and 3 without their =~=:
  "postcondition not satisfied" there. When a postcondition fails, fix the clause under
  `failed this postcondition`, not every clause the tree marks ✘.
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

fn addmul_1(r: &mut Vec<u64>, a: &Vec<u64>, w: u64) -> (c: u64)
    requires
        old(r).len() == a.len(),
    ensures
        final(r).len() == a.len(),
        value(final(r)@) + c * base_pow(a.len() as nat) == value(old(r)@) + value(a@) * w,
// END SPEC
{
    let n = a.len();
    let mut c: u64 = 0;
    for i in 0..n
        invariant
            n == a.len(),
            old(r).len() == n,
            r.len() == n,
            forall|j: int| i <= j < n ==> r[j] == old(r)[j],
            value(r@.subrange(0, i as int)) + c * base_pow(i as nat)
                == value(old(r)@.subrange(0, i as int)) + value(a@.subrange(0, i as int)) * w,
    {
        // WHY: old(r) is r at the start of the function; prev is r at the start of this pass.
        let ghost prev = r@;
        let (hi, lo) = mul_add_wide(a[i], w, r[i], c);
        r.set(i, lo);
        proof {
            lemma_value_prefix_step(r@, i as int);
            lemma_value_prefix_step(old(r)@, i as int);
            lemma_value_prefix_step(a@, i as int);
            lemma_value_ignores_tail(r@, prev, i as int);
            // WHY: nonlinear_arith may not mention old(r), so the algebra is a lemma on ints.
            lemma_mac_step(
                value(prev.subrange(0, i as int)),
                value(old(r)@.subrange(0, i as int)),
                value(a@.subrange(0, i as int)),
                a[i as int] as int,
                old(r)[i as int] as int,
                w as int,
                c as int,
                hi as int,
                lo as int,
                base_pow(i as nat),
            );
        }
        c = hi;
    }
    assert(r@.subrange(0, n as int) =~= r@);
    assert(old(r)@.subrange(0, n as int) =~= old(r)@);
    assert(a@.subrange(0, n as int) =~= a@);
    c
}

// MILESTONE (optional: change or delete)
fn mul_add_wide(x: u64, y: u64, z: u64, c: u64) -> (r: (u64, u64))
    ensures
        r.0 * 0x1_0000_0000_0000_0000 + r.1 == x * y + z + c,
{
    // WHY: u128::MAX would cover the product but not the `+ z + c` after it.
    assert(x * y <= u64::MAX * u64::MAX) by (nonlinear_arith);
    let t = (x as u128) * (y as u128) + (z as u128) + (c as u128);
    ((t / 0x1_0000_0000_0000_0000) as u64, (t % 0x1_0000_0000_0000_0000) as u64)
}

// MILESTONE (optional: change or delete)
proof fn lemma_value_prefix_step(s: Seq<u64>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        value(s.subrange(0, i + 1)) == value(s.subrange(0, i)) + s[i] * base_pow(i as nat),
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
}

// MILESTONE (optional: change or delete)
proof fn lemma_value_ignores_tail(s: Seq<u64>, t: Seq<u64>, i: int)
    requires
        0 <= i <= s.len(),
        i <= t.len(),
        forall|j: int| 0 <= j < i ==> s[j] == t[j],
    ensures
        value(s.subrange(0, i)) == value(t.subrange(0, i)),
{
    assert(s.subrange(0, i) =~= t.subrange(0, i));
}

// MILESTONE (optional: change or delete)
// At pass i, with p = base_pow(i): rv, ov, av are the values of the prefixes [0, i) of r
// (before the write), old(r) and a; ai = a[i], ri = old(r)[i]; w the word; c the carry in;
// (hi, lo) the two words of ai * w + ri + c.
proof fn lemma_mac_step(
    rv: int, ov: int, av: int, ai: int, ri: int, w: int, c: int, hi: int, lo: int, p: int,
)
    requires
        rv + c * p == ov + av * w,
        ai * w + ri + c == hi * 0x1_0000_0000_0000_0000 + lo,
    ensures
        (rv + lo * p) + hi * (0x1_0000_0000_0000_0000 * p) == (ov + ri * p) + (av + ai * p) * w,
{
    assert((rv + lo * p) + hi * (0x1_0000_0000_0000_0000 * p) == (ov + ri * p) + (av + ai * p) * w)
        by (nonlinear_arith)
        requires
            rv + c * p == ov + av * w,
            ai * w + ri + c == hi * 0x1_0000_0000_0000_0000 + lo;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass i = 0..n with a carry word c. Limb i's a[i] * w + r[i] + c fits in 128 bits
    (milestone 1, R5): its low word goes into r[i], its high word is the next c. The other
    milestones are the facts one pass needs: unfold a prefix (R4), keep a written prefix (R3),
    and the algebra (R6).
H2. Invariants: n == a.len() and old(r).len() == n (loop isolation), r's length and the
    limbs i..n still equal to old(r)'s (R2), and the GOAL's equation on the prefixes [0, i)
    with c at weight base_pow(i): W1's invariant plus a carry. In the body, snapshot r@
    before r.set (R3), unfold each of the three prefixes one limb (R4), and close the algebra
    with milestone 4 (R6, W2's carry chain): a nonlinear_arith step cannot mention old(r),
    so pass it plain ints.
H3. invariant
      forall|j: int| i <= j < n ==> r[j] == old(r)[j],
      value(r@.subrange(0, i as int)) + c * base_pow(i as nat)
          == value(old(r)@.subrange(0, i as int)) + value(a@.subrange(0, i as int)) * w,
    body: let ghost prev = r@; let (hi, lo) = mul_add_wide(a[i], w, r[i], c); r.set(i, lo);
      proof { lemma_value_prefix_step on r@, old(r)@ and a@;
              lemma_value_ignores_tail(r@, prev, i as int);
              lemma_mac_step(value(prev.subrange(0, i as int)),
                  value(old(r)@.subrange(0, i as int)), value(a@.subrange(0, i as int)),
                  a[i as int] as int, old(r)[i as int] as int, w as int, c as int,
                  hi as int, lo as int, base_pow(i as nat)); }
      c = hi;
*/
