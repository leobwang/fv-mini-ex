// H113 | General bit-field address mapper | 1-2 h | prefix-sum bit positions as a recursive spec fn, induction proof fns, Vec loop with a running offset, pow2 bounds from lemmas in loops, vstd::bits shift/mask/shl lemmas, lemma_breakdown, lemma_small_mod, lemma_mod_multiples_vanish, nonlinear_arith, assert forall, milestones
// GOAL
//   An address layout cuts a u64 address into n fields, field 0 in the lowest bits (bit 0 is the
//   least significant bit). The widths w give each field's size: field k has w[k] bits and
//   starts at bit pos(w, k) = w[0] + ... + w[k-1], and the layout uses pos(w, n) bits in all
//   (at most 63 here). pow2(e) is vstd's 2^e on nat. Field k of an address a is
//   field(a, w, k) = (a div 2^pos(w, k)) mod 2^w[k]. enc(f, w, k) = f[0] * 2^pos(w, 0) + ... +
//   f[k-1] * 2^pos(w, k-1) packs the first k fields of f. fits(f, w) says f has one field per
//   width and f[k] < 2^w[k] for each k. Two instances: M204's cache address (ob offset bits, then
//   ib index bits, then t tag bits) is w = [ob, ib, t], here with t <= 63 - ob - ib (M204's own
//   tag takes all 64 - ob - ib bits left, one more than the cap of 63 allows); M205's HBM map
//   without the XOR is w = [5, 5, 1, 4, 2, 2, 14] (byte, column, pseudo-channel, channel, bank,
//   bank group, row). mask(n) = 2^n - 1 (vstd's low_bits_mask(n)) is given, already proved as in
//   M204.
//   1. decode: every field of a. (Suggested: a >> o, then & mask.)
//   2. encode: enc(f, w, n) for fields that fit. (Suggested: << and +, not |: then no fact about
//      disjoint bits is needed.)
//   3. encode_decode: for a < 2^pos(w, n), packing a's fields gives back a.
//   4. decode_encode: for fields that fit, every field of the packed address is the field packed.
//
// GUIDE
//   Entries R1–R9 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   Five MILESTONE lemmas (optional: change or delete) sit before the functions that use them.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma_pow2_pos, lemma_pow2_adds, lemma2_to64};
use vstd::arithmetic::div_mod::{lemma_breakdown, lemma_small_mod, lemma_mod_multiples_vanish};
use vstd::bits::{low_bits_mask, lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div, lemma_u64_low_bits_mask_is_mod};

verus! {

// BEGIN SPEC
pub open spec fn pos(w: Seq<u64>, k: int) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { pos(w, k - 1) + w[k - 1] as nat }
}

pub open spec fn field(a: nat, w: Seq<u64>, k: int) -> nat {
    (a / pow2(pos(w, k))) % pow2(w[k] as nat)
}

pub open spec fn enc(f: Seq<u64>, w: Seq<u64>, k: int) -> nat
    decreases k,
{
    if k <= 0 { 0 } else { enc(f, w, k - 1) + (f[k - 1] as nat) * pow2(pos(w, k - 1)) }
}

pub open spec fn fits(f: Seq<u64>, w: Seq<u64>) -> bool {
    &&& f.len() == w.len()
    &&& forall|k: int| 0 <= k < w.len() ==> f[k] < pow2(w[k] as nat)
}

// Given and already proved (M204's mask): 2^n - 1, the n low bits set, in exec code.
fn mask(n: u64) -> (m: u64)
    requires
        n < 64,
    ensures
        m == low_bits_mask(n as nat),
{
    proof {
        lemma_u64_pow2_no_overflow(n as nat);
        lemma_u64_shl_is_mul(1u64, n);
    }
    (1u64 << n) - 1
}
// END SPEC

// MILESTONE (optional: change or delete)
// Bit positions never go down: field j starts no later than field k.
proof fn pos_mono(w: Seq<u64>, j: int, k: int)
    requires
        0 <= j <= k,
    ensures
        pos(w, j) <= pos(w, k),
    decreases k,
{
    if j < k {
        pos_mono(w, j, k - 1);
    }
}

/* SKELETON · decode
  1. A new Vec f, a running bit position o: u64 (start 0) and one loop: for i in 0..w.len().  W1
  2. Invariants (inside the loop the `requires` are not known: restate the one you need):
       pos(w@, w.len() as int) <= 63               restated from `requires`
       o == pos(w@, i as int)                      where field i starts                      W1
       f.len() == i                                where the next push lands
       every field pushed so far is right: the second ensures, with i in place of w.len()
  3. In the body, a proof block first: pos_mono (MILESTONE) at the right two positions (where
     field i ends, and where the layout ends) gives o + w[i] <= 63. That makes the mask
     width w[i] < 64 (mask's requires), the shift o < 64 (the >> lemma's requires) and
     o + w[i] fit a u64.                                                                     W1
     pos_mono itself is an induction on k: when j < k, the call at k - 1; pos(w, k) unfolds
     to pos(w, k - 1) + w[k - 1] by itself.                                                    R1
  4. Compute the field as a shift then a mask; then a proof block with R2's three calls, each
     at its own operation: the >> lemma at the shift, the mask lemma at the value being masked
     (the shifted value, not a) and the fit call at the mask width (the mask lemma's remainder
     is by pow2(w[i]) as u64; the fit call makes the cast exact). The field is then
     (a / pow2(o)) % pow2(w[i]): field's own divisions, in field's order.                   R2
  5. Push x and add w[i] to o: pos(w@, i + 1) unfolds to pos(w@, i) + w[i] by itself.
  Checkpoints. Without the pos_mono call: "possible bit shift underflow/overflow" on a >> o
  (✘ o < 64) and "precondition not satisfied" at the mask call (its n < 64). Without the >>
  lemma, the mask lemma or the fit call: "invariant not satisfied at end of loop body" on the
  fields invariant. Without o == pos(w@, i as int): the same, plus the bit shift error.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn decode(a: u64, w: &Vec<u64>) -> (f: Vec<u64>)
    requires
        pos(w@, w.len() as int) <= 63,
    ensures
        f.len() == w.len(),
        forall|k: int| 0 <= k < w.len() ==> f[k] == field(a as nat, w@, k),
// END SPEC
{
    let mut f: Vec<u64> = Vec::new();
    let mut o: u64 = 0;
    for i in 0..w.len()
        invariant
            pos(w@, w.len() as int) <= 63,
            o == pos(w@, i as int),
            f.len() == i,
            forall|k: int| 0 <= k < i ==> f[k] == field(a as nat, w@, k),
    {
        proof {
            // WHY: the widths are only bounded through their total; the prefix up to i + 1 is
            // part of it.
            pos_mono(w@, i + 1, w.len() as int);
        }
        let x = (a >> o) & mask(w[i]);
        proof {
            lemma_u64_shr_is_div(a, o);
            lemma_u64_low_bits_mask_is_mod(a >> o, w[i as int] as nat);
            lemma_u64_pow2_no_overflow(w[i as int] as nat);
        }
        f.push(x);
        o = o + w[i];
    }
    f
}

// MILESTONE (optional: change or delete)
// The first k fields of f, packed, take fewer than pos(w, k) bits.
proof fn enc_bound(f: Seq<u64>, w: Seq<u64>, k: int)
    requires
        fits(f, w),
        0 <= k <= w.len(),
    ensures
        enc(f, w, k) < pow2(pos(w, k)),
    decreases k,
{
    if k == 0 {
        lemma_pow2_pos(0);
    } else {
        enc_bound(f, w, k - 1);
        let p = pow2(pos(w, k - 1));
        let q = pow2(w[k - 1] as nat);
        let e = enc(f, w, k - 1);
        let x = f[k - 1] as nat;
        lemma_pow2_adds(pos(w, k - 1), w[k - 1] as nat);
        assert(e + x * p < p * q) by (nonlinear_arith) requires e < p, x < q;
    }
}

/* SKELETON · encode
  1. acc: u64 and o: u64, both 0, and one loop: for i in 0..w.len().
  2. Invariants: both `requires` restated; o is where field i starts (as in decode); acc is the
     first i fields packed.                                                                  W1
  3. In the body, one proof block that lets acc + (f[i] << o) fit a u64 and be the first i + 1
     fields packed. Name p = pow2(o), q = pow2(w[i]) and x = f[i] as a nat with `let`s (a `let`
     name is opaque inside a nonlinear assert: R4). The facts it needs, in this order:
     a. o + w[i] <= 63, as in decode                                                         R1
     b. acc < p: the MILESTONE enc_bound
     c. pow2(o + w[i]) == p * q, and that this power fits a u64 (its exponent < 64 is a)    R3 R5
     d. acc + x * p < p * q: R4's bound shape. Its two `requires`: one from b, one from fits  R4
     e. f[i] << o == x * p. The << lemma's requires, x * p fits a u64, follows from c and d   R5
     Product orders, checked: R3's lemma writes p * q, the order d uses; the << lemma writes
     x * p, enc's own order (the field, then the power). No swap is needed in encode.
  4. Add the shifted field to acc and the width to o; enc and pos unfold one step by themselves.
  enc_bound(f, w, k) (MILESTONE): induction on k (R1). Base: enc is 0, and 0 < pow2(0) needs a
  positivity call (R3). Step: the hypothesis at k - 1, then fact d one field earlier: c's product
  for pos(w, k) (the previous start plus the last width), and R4's bound with the hypothesis
  and fits as its two `requires`. Write the bound in enc's order (x * p) and R3's (p * q): no
  swap.                                                                                R1 R3 R4
  Checkpoints. Without step a: "precondition not satisfied" at the fit call of step c and at the
  << lemma call. Without step b: "requires not satisfied" at the step-d assert (its acc < p).
  Without the product call or the fit call of step c, or without step d: "precondition not
  satisfied" at the << lemma call, and "possible arithmetic underflow/overflow" on
  acc + (f[i] << o). Without step e: the same overflow, and "invariant not satisfied at end of
  loop body" on the acc invariant. In enc_bound, without the positivity call, the product call
  or the bound: "postcondition not satisfied"; without the recursive call: "requires not
  satisfied" at the bound.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn encode(f: &Vec<u64>, w: &Vec<u64>) -> (r: u64)
    requires
        pos(w@, w.len() as int) <= 63,
        fits(f@, w@),
    ensures
        r == enc(f@, w@, w.len() as int),
// END SPEC
{
    let mut acc: u64 = 0;
    let mut o: u64 = 0;
    for i in 0..w.len()
        invariant
            pos(w@, w.len() as int) <= 63,
            fits(f@, w@),
            o == pos(w@, i as int),
            acc == enc(f@, w@, i as int),
    {
        proof {
            let p = pow2(o as nat);
            let q = pow2(w[i as int] as nat);
            let x = f[i as int] as nat;
            pos_mono(w@, i + 1, w.len() as int);
            enc_bound(f@, w@, i as int);
            lemma_pow2_adds(o as nat, w[i as int] as nat);
            lemma_u64_pow2_no_overflow((o + w[i as int]) as nat);
            assert(acc + x * p < p * q) by (nonlinear_arith) requires acc < p, x < q;
            // WHY: shl_is_mul requires f[i] * pow2(o) <= u64::MAX; the bound above gives it.
            lemma_u64_shl_is_mul(f[i as int], o);
        }
        acc = acc + (f[i] << o);
        o = o + w[i];
    }
    acc
}

// MILESTONE (optional: change or delete)
// Cutting the low o + d bits of a at o: the low o bits, plus the next d-bit field in units of
// 2^o.
proof fn mod_split(a: nat, o: nat, d: nat)
    ensures
        a % pow2(o + d) == a % pow2(o) + ((a / pow2(o)) % pow2(d)) * pow2(o),
{
    lemma_pow2_pos(o);
    lemma_pow2_pos(d);
    lemma_pow2_adds(o, d);
    lemma_breakdown(a as int, pow2(o) as int, pow2(d) as int);
    // WHY: defensive. lemma_breakdown writes pow2(o) * digit, the ensures digit * pow2(o); Verus
    // matched them here without this line, but not R6's goal of the same shape.
    assert(pow2(o) * ((a / pow2(o)) % pow2(d)) == ((a / pow2(o)) % pow2(d)) * pow2(o)) by (nonlinear_arith);
}

// MILESTONE (optional: change or delete)
// When f holds a's fields, packing the first k gives the low pos(w, k) bits of a.
proof fn enc_prefix(a: nat, f: Seq<u64>, w: Seq<u64>, k: int)
    requires
        f.len() == w.len(),
        forall|j: int| 0 <= j < w.len() ==> f[j] == field(a, w, j),
        0 <= k <= w.len(),
    ensures
        enc(f, w, k) == a % pow2(pos(w, k)),
    decreases k,
{
    if k == 0 {
        lemma2_to64();
    } else {
        enc_prefix(a, f, w, k - 1);
        mod_split(a, pos(w, k - 1), w[k - 1] as nat);
    }
}

/* SKELETON · encode_decode
  Two MILESTONEs do the work; encode_decode itself is two lines.
  mod_split(a, o, d) is lemma_breakdown (R6) with y = pow2(o) and z = pow2(d).
     - lemma_breakdown's divisor preconditions 0 < y and 0 < z: one positivity call per power R3
     - it reads the modulus as y * z: R3's product of pow2(o + d), in the same order, no swap R3
     - product order of the new term: lemma_breakdown writes pow2(o) * digit, mod_split writes
       digit * pow2(o). Measured: in this file Verus matched the two without a swap (R6's own
       goal of the same shape was not matched). If your postcondition fails right after the
       lemma_breakdown call, state the swap by (nonlinear_arith), R6's second step.          R6
  enc_prefix(a, f, w, k) (MILESTONE): induction on k (R1). Base k == 0: a % pow2(0) == 0 needs
  pow2(0) == 1 (R7). Step: the hypothesis at k - 1, then mod_split cut at field k - 1. Its new
  term, field(a, w, k - 1) times the start's power, has enc's order (the field, then the power):
  no swap. pos(w, k) unfolds one step by itself.                                        R1 R7
  encode_decode, with t = pos(w, w.len() as int):
     1. enc_prefix at the last k: enc(f, w, w.len()) == a % pow2(t)
     2. R8's small-remainder lemma: a % pow2(t) == a. Its x < m is the requires a < pow2(t),
        and that also gives its 0 < m (a is a nat): no positivity call is needed.            R8
  Checkpoints. Without step 1 or step 2: "postcondition not satisfied". In mod_split, without
  a positivity call: "precondition not satisfied" at the lemma_breakdown call (✘ 0 < tmp%);
  without the product call or the lemma_breakdown call: "postcondition not satisfied". In
  enc_prefix, without R7 in the base, the recursive call or the mod_split call: "postcondition
  not satisfied".
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn encode_decode(a: nat, f: Seq<u64>, w: Seq<u64>)
    requires
        a < pow2(pos(w, w.len() as int)),
        f.len() == w.len(),
        forall|k: int| 0 <= k < w.len() ==> f[k] == field(a, w, k),
    ensures
        enc(f, w, w.len() as int) == a,
// END SPEC
{
    enc_prefix(a, f, w, w.len() as int);
    lemma_small_mod(a, pow2(pos(w, w.len() as int)));
}

// MILESTONE (optional: change or delete)
// The fields from k on are whole multiples of pow2(pos(w, k)): below that, only the first k
// fields are left.
proof fn enc_low(f: Seq<u64>, w: Seq<u64>, k: int, n: int)
    requires
        fits(f, w),
        0 <= k <= n <= w.len(),
    ensures
        enc(f, w, n) % pow2(pos(w, k)) == enc(f, w, k),
    decreases n,
{
    lemma_pow2_pos(pos(w, k));
    if n == k {
        enc_bound(f, w, k);
        lemma_small_mod(enc(f, w, k), pow2(pos(w, k)));
    } else {
        enc_low(f, w, k, n - 1);
        pos_mono(w, k, n - 1);
        let p = pow2(pos(w, k));
        let d = (pos(w, n - 1) - pos(w, k)) as nat;
        let r = pow2(d);
        let x = f[n - 1] as nat;
        lemma_pow2_adds(pos(w, k), d);
        // WHY: enc's new term is x * pow2(pos(w, n - 1)) = x * (p * r); the lemma reads p * (...).
        assert(x * (p * r) == p * (x * r)) by (nonlinear_arith);
        lemma_mod_multiples_vanish((x * r) as int, enc(f, w, n - 1) as int, p as int);
    }
}

/* SKELETON · decode_encode
  enc_low(f, w, k, n) (MILESTONE): for k <= n, enc(f, w, n) % pow2(pos(w, k)) == enc(f, w, k).
  Induction on n, from n == k up (R1). Write p = pow2(pos(w, k)). Every remainder lemma below
  has the divisor precondition 0 < p: a positivity call first.                              R3
     base n == k: the first k fields packed are below p (a MILESTONE above), so R8's
       small-remainder lemma applies                                                         R8
     step: the hypothesis at n - 1, then W2's pattern with the gap d = pos(w, n - 1) - pos(w, k)
       in place of W2's exponent c. d is a nat only after pos_mono says pos(w, k) <= pos(w, n - 1).
       Product order: enc's new term is x * (p * pow2(d)), the multiples lemma reads
       p * (...) + b with p first. The orders differ: regroup as W2 does.               R3 R4 R8 W2
  decode_encode: one assert forall over k (R9). For one k, with e = enc(f, w, w.len()), find two
  expressions for the same number, e % pow2(pos(w, k + 1)), the part of e below field k + 1:
     - one from enc_low (twice, at two starts), in terms of f[k];
     - one from mod_split cut at field k, in terms of field(e, w, k).
  Both contain the part of e below field k, so they leave y * p == x * p, where y = field(e, w, k),
  x = f[k] and p = pow2(pos(w, k)): both products have p second, no swap. R4's cancellation shape
  gives y == x; work out its two `requires` (p > 0 needs its own positivity call).     R3 R4 R9
  Note: `./check -v` prints "automatically chose triggers" notes for this assert forall (and for
  the spec's own foralls). They are not errors (R9).
  Checkpoints. Without the positivity call, either enc_low call or the mod_split call:
  "requires not satisfied" at the cancellation assert. Without the cancellation: "assertion
  failed" on the assert forall. In enc_low, without the p > 0 call: "precondition not satisfied"
  at the multiples lemma call; without the base's MILESTONE call: "precondition not satisfied"
  at the small-remainder lemma; without the product call, the regrouping, the multiples lemma,
  the recursive call or the pos_mono call: "postcondition not satisfied".
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn decode_encode(f: Seq<u64>, w: Seq<u64>)
    requires
        fits(f, w),
    ensures
        forall|k: int| 0 <= k < w.len() ==> field(enc(f, w, w.len() as int), w, k) == f[k],
// END SPEC
{
    let n = w.len() as int;
    let e = enc(f, w, n);
    assert forall|k: int| 0 <= k < n implies field(e, w, k) == f[k] by {
        let p = pow2(pos(w, k));
        let y = field(e, w, k);
        let x = f[k] as nat;
        lemma_pow2_pos(pos(w, k));
        enc_low(f, w, k, n);
        enc_low(f, w, k + 1, n);
        mod_split(e, pos(w, k), w[k] as nat);
        assert(y == x) by (nonlinear_arith) requires p > 0, y * p == x * p;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The exec fns are M037-style loops with a running bit position o == pos(w@, i) (W1), and
    their bounds come from lemmas called inside the loop: pos_mono for o + w[i] <= 63 (R1),
    enc_bound for acc < pow2(o). The proofs are inductions on the number of fields (R1) whose
    steps are M204's division facts, one field at a time: mod_split (R3, R6) for
    encode_decode, the remainder lemmas (R8) for decode_encode.
H2. decode: let x = (a >> o) & mask(w[i]); pos_mono(w@, i + 1, w.len() as int) before it,
    R2's three calls after it (mask lemma at a >> o).
    encode: invariant acc == enc(f@, w@, i as int); body: pos_mono, enc_bound, lemma_pow2_adds,
    lemma_u64_pow2_no_overflow at o + w[i], the bound by nonlinear_arith, lemma_u64_shl_is_mul.
    encode_decode: enc_prefix at w.len() (base: lemma2_to64; step: mod_split), then
    lemma_small_mod. decode_encode: assert forall over k; enc_low at k and at k + 1, mod_split
    at pos(w, k), then cancel pow2(pos(w, k)).
H3. The key lines, in the solution's order.
    encode, in the loop's proof block, after
      let p = pow2(o as nat); let q = pow2(w[i as int] as nat); let x = f[i as int] as nat;
    the calls
      pos_mono(w@, i + 1, w.len() as int); enc_bound(f@, w@, i as int);
      lemma_pow2_adds(o as nat, w[i as int] as nat);
      lemma_u64_pow2_no_overflow((o + w[i as int]) as nat);
      assert(acc + x * p < p * q) by (nonlinear_arith) requires acc < p, x < q;
      lemma_u64_shl_is_mul(f[i as int], o);
    enc_bound: base lemma_pow2_pos(0); step, with p = pow2(pos(w, k - 1)), q = pow2(w[k - 1]),
    e = enc(f, w, k - 1), x = f[k - 1] as nat:
      enc_bound(f, w, k - 1); lemma_pow2_adds(pos(w, k - 1), w[k - 1] as nat);
      assert(e + x * p < p * q) by (nonlinear_arith) requires e < p, x < q;
    mod_split:
      lemma_pow2_pos(o); lemma_pow2_pos(d); lemma_pow2_adds(o, d);
      lemma_breakdown(a as int, pow2(o) as int, pow2(d) as int);
      (plus the product swap by (nonlinear_arith) if the postcondition still fails)
    enc_prefix step: enc_prefix(a, f, w, k - 1); mod_split(a, pos(w, k - 1), w[k - 1] as nat);
    encode_decode (t as in its SKELETON): enc_prefix(a, f, w, w.len() as int);
      lemma_small_mod(a, pow2(t));
    enc_low: lemma_pow2_pos(pos(w, k)) first; base enc_bound(f, w, k) and
    lemma_small_mod(enc(f, w, k), p); step, with d = (pos(w, n - 1) - pos(w, k)) as nat and
    r = pow2(d):
      enc_low(f, w, k, n - 1); pos_mono(w, k, n - 1); lemma_pow2_adds(pos(w, k), d);
      assert(x * (p * r) == p * (x * r)) by (nonlinear_arith);
      lemma_mod_multiples_vanish((x * r) as int, enc(f, w, n - 1) as int, p as int);
    decode_encode, inside the assert forall:
      lemma_pow2_pos(pos(w, k)); enc_low(f, w, k, n); enc_low(f, w, k + 1, n);
      mod_split(e, pos(w, k), w[k] as nat);
      assert(y == x) by (nonlinear_arith) requires p > 0, y * p == x * p;
*/
