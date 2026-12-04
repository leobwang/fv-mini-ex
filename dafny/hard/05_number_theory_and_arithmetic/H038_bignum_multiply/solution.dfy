// H038 | Bignum schoolbook multiplication | 90-120 min | bignum, little-endian digits, nested loops, deferred carries, seq update, seq constructor, value bound, variables-only lemmas, GIVEN lemmas, milestones
// GOAL
//   Integers only. Multiply two numbers written as digit sequences in base B >= 2. A sequence s
//   is little-endian: s[0] is the least significant digit, and Value(s, B), this topic's shared
//   ghost function, is s[0] + B * s[1] + B * B * s[2] + ... (Value([], B) == 0). Digits(s, B),
//   also shared: every entry of s is < B. Pow(b, e) is b to the power e, with Pow(b, 0) == 1.
//   Return r with exactly |a| + |b| digits and Value(r, B) == Value(a, B) * Value(b, B). Value
//   and Digits are ghost: specs, invariants and asserts may use them, code may not. The
//   suggested algorithm is schoolbook multiplication with deferred carries: add every product
//   a[i] * b[j] into entry i + j of a sequence c of |a| + |b| zeros (entries may grow past B),
//   then one carry pass turns c into digits. That pass uses Dafny's Euclidean / and %, with the
//   divisor B >= 2: for m > 0, x % m lies in 0 .. m - 1 even for negative x (-7 / 3 == -3,
//   -7 % 3 == 2, where C gives -2 and -1). MulLe, ValuePrefix and ValueBound are GIVEN below,
//   already proved. The recursive GIVEN lemmas (ValuePrefix, ValueBound) and the recursive
//   milestones (ValueUpdate, ValueZeros, PowAdd) carry {:induction false}: Dafny does not
//   induct on them by itself, so an induction hypothesis is known only where a body calls the
//   lemma on a smaller argument. Expect "out of resource" as the first error: it does not mean
//   the statement is false.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// GIVEN (proved in division_is_unique)
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

// GIVEN (proved in bignum_add_subtract)
// The value of the first i + 1 entries: the first i, plus entry i weighted by B^i.
lemma {:induction false} ValuePrefix(s: seq<nat>, B: nat, i: nat)
  requires i < |s|
  ensures Value(s[..i+1], B) == Value(s[..i], B) + s[i] * Pow(B, i)
{
  if i > 0 {
    assert s[..i+1][1..] == s[1..][..i];
    assert s[..i][1..] == s[1..][..i-1];
    ValuePrefix(s[1..], B, i - 1);
  }
}

// GIVEN (proved in bignum_add_subtract)
// n digits in base B are worth less than B^n.
lemma {:induction false} ValueBound(s: seq<nat>, B: nat)
  requires B >= 2 && Digits(s, B)
  ensures Value(s, B) < Pow(B, |s|)
{
  if |s| > 0 {
    ValueBound(s[1..], B);
    MulLe(Value(s[1..], B), Pow(B, |s| - 1) - 1, B);
    assert (Pow(B, |s| - 1) - 1) * B == Pow(B, |s|) - B;
  }
}

// MILESTONE (optional: change or delete)
// Adding x to entry k adds x * B^k to the value (the entries need not be digits).
lemma {:induction false} ValueUpdate(s: seq<nat>, B: nat, k: nat, x: nat)
  requires k < |s|
  ensures Value(s[k := s[k] + x], B) == Value(s, B) + x * Pow(B, k)
{
  if k > 0 {
    ValueUpdate(s[1..], B, k - 1, x);
  }
}

// MILESTONE (optional: change or delete)
// A sequence of n zeros is worth 0.
lemma {:induction false} ValueZeros(n: nat, B: nat)
  ensures Value(seq(n, _ => 0), B) == 0
{
  if n > 0 {
    assert seq(n, _ => 0)[1..] == seq(n - 1, _ => 0);
    ValueZeros(n - 1, B);
  }
}

// MILESTONE (optional: change or delete)
// Exponents add.
lemma {:induction false} PowAdd(B: nat, x: nat, y: nat)
  ensures Pow(B, x + y) == Pow(B, x) * Pow(B, y)
{
  if x > 0 {
    PowAdd(B, x - 1, y);
  }
}

// MILESTONE (optional: change or delete)
// The product of an |a|-digit and a |b|-digit number fits in |a| + |b| digits.
lemma ProductFits(a: seq<nat>, b: seq<nat>, B: nat)
  requires B >= 2 && Digits(a, B) && Digits(b, B)
  ensures Value(a, B) * Value(b, B) < Pow(B, |a| + |b|)
{
  ValueBound(a, B);
  ValueBound(b, B);
  PowAdd(B, |a|, |b|);
  ProductBound(Value(a, B), Pow(B, |a|), Value(b, B), Pow(B, |b|));
}

// MILESTONE (optional: change or delete)
// One carry pass: r is digits, as long as c, and the carry out of the top accounts for the rest.
method Normalize(c: seq<nat>, B: nat) returns (r: seq<nat>, carry: nat)
  requires B >= 2
  ensures |r| == |c| && Digits(r, B) && Value(r, B) + carry * Pow(B, |c|) == Value(c, B)
{
  r, carry := [], 0;
  for i := 0 to |c|
    invariant |r| == i && Digits(r, B)
    invariant Value(r, B) + carry * Pow(B, i) == Value(c[..i], B)
  {
    var t := c[i] + carry;
    ValuePrefix(c, B, i);
    ValuePrefix(r + [t % B], B, i);
    assert (r + [t % B])[..i + 1] == r + [t % B];
    CarryStep(t, B, Pow(B, i));
    r, carry := r + [t % B], t / B;
  }
  assert c[..|c|] == c;
}

// Variables-only helpers: each is one nonlinear fact, proved with an empty body.
lemma CarryStep(t: int, B: int, P: int)
  requires B >= 2 && t >= 0
  ensures (t % B) * P + (t / B) * (B * P) == t * P
{
}

lemma InnerStep(X: int, Y: int, ai: int, P: int, V: int, bj: int, Q: int)
  ensures X * Y + ai * P * V + (ai * bj) * (P * Q) == X * Y + ai * P * (V + bj * Q)
{
}

lemma OuterStep(X: int, Y: int, ai: int, P: int)
  ensures X * Y + ai * P * Y == (X + ai * P) * Y
{
}

lemma ProductBound(x: int, X: int, y: int, Y: int)
  requires 0 <= x < X && 0 <= y < Y
  ensures x * y < X * Y
{
}

lemma CarryZero(R: nat, k: nat, P: nat, V: nat)
  requires R + k * P == V && V < P
  ensures k == 0
{
}

/* SKELETON · Mul
  1. Start c as |a| + |b| zeros (declare it seq<nat>). Milestone ValueZeros says it is worth 0.  R2
  2. Outer loop over i in 0 .. |a| - 1. Invariants, by role:
       the length never changes:          |c| == |a| + |b|
       c holds the rows done so far:      Value(c, B) is (value of the first i digits of a)
                                          times Value(b, B)
  3. Inner loop over j in 0 .. |b| - 1. It writes c, so it restates the length invariant, and
     its value invariant says: the rows done so far, plus digit a[i] (weighted by B^i) times
     the value of the first j digits of b. At j = |b| that must become the outer invariant
     at i + 1.                                                                             R4
  4. Inner body: add a[i] * b[j] into entry i + j of c. Before the update, call milestone
     ValueUpdate at the old c; then ValuePrefix on b, milestone PowAdd for the weight of
     entry i + j, and one variables-only lemma of your own for the regrouping.        R1, R5
  5. After the inner loop: b's slice up to |b| is b, ValuePrefix on a, and one regrouping
     lemma, to step the outer invariant.                                               W1, R5
  6. After the outer loop: a's slice up to |a| is a. Call milestone Normalize on c. Its carry
     is 0, and that takes two calls: milestone ProductFits (the product is below
     B^(|a| + |b|)), then one lemma of your own on bare variables: R + k * P == V and V < P
     give k == 0. The bound alone is not enough: k >= 1 ==> k * P >= P is a nonlinear fact,
     and the verifier does not find it inside Mul.                                         R5
  7. Milestones (optional). ValueUpdate: induction on k, one recursive call on s[1..].      R1
     ValueZeros: induction on n, one extensionality step, one recursive call.              R2
     PowAdd: induction on x, one recursive call.                                           R1
     ProductFits: ValueBound on a and on b, PowAdd for |a| + |b|, and a product bound
     (x < X and y < Y give x * y < X * Y) as a lemma on bare variables.                    R5
     Normalize: one loop over c with r (start []) and carry (start 0); invariants: r has i
     digits, and the value of r plus carry * B^i is the value of the first i entries of c.
     Body: t := c[i] + carry, then r + [t % B] and carry t / B. ValuePrefix on c, ValuePrefix
     at the extended r, and a variables-only lemma about t % B and t / B.          W1, R3, R5
  Checkpoints. Without the inner length invariant: "a precondition for this call could not be
  proved" at ValueUpdate (requires k < |s|), and "this invariant could not be proved to be
  maintained by the loop" on the outer length invariant. Without ValuePrefix on b: that same
  "maintained" error on the inner value invariant; without the slice step for b, or without
  ValuePrefix on a, on the outer value invariant. Without the ValueZeros call: "this loop
  invariant could not be proved on entry" on the outer value invariant. Without the
  ProductFits call: "a precondition for this call could not be proved" at the carry-is-0
  lemma (its V < P). Without the ValueUpdate call, the PowAdd call in the body, the inner
  regrouping lemma, the slice step for a, or the carry-is-0 lemma: "Verification out of
  resource (Mul)", with no line. To find the line, verify a scratch copy with
  --isolate-assertions added (guide.dfy, HOW TO USE): without the carry-is-0 lemma it points
  at the Value(r, B) == Value(a, B) * Value(b, B) part of the ensures. The outer regrouping
  lemma: this solution verifies without it, but other versions of the proof run out of
  resource without it, so keep it. In ProductFits: without ValueBound on a or on b, "a
  precondition for this call could not be proved" at the product bound; without PowAdd or the
  product bound, "Verification out of resource (ProductFits)". In Normalize: without either
  ValuePrefix call or the slice step for the extended r, "this invariant could not be proved
  to be maintained by the loop" on the value invariant; without the t % B, t / B lemma or the
  final slice step for c, "Verification out of resource (Normalize)". Empty milestone bodies:
  "a postcondition could not be proved on this return path" for ValueUpdate, ValueZeros and
  PowAdd; "Verification out of resource (ProductFits)" for ProductFits; for Normalize the
  postcondition error, plus "out-parameter 'carry', which is subject to definite-assignment
  rules, might be uninitialized at this return point" and the same for 'r'.
*/

// BEGIN SPEC
ghost predicate Digits(s: seq<nat>, B: nat) { forall i :: 0 <= i < |s| ==> s[i] < B }

ghost function Value(s: seq<nat>, B: nat): nat { if |s| == 0 then 0 else s[0] + B * Value(s[1..], B) }

function Pow(b: nat, e: nat): nat { if e == 0 then 1 else b * Pow(b, e - 1) }

method Mul(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>)
  requires B >= 2 && Digits(a, B) && Digits(b, B)
  ensures |r| == |a| + |b| && Digits(r, B) && Value(r, B) == Value(a, B) * Value(b, B)
// END SPEC
{
  var c: seq<nat> := seq(|a| + |b|, _ => 0);
  ValueZeros(|a| + |b|, B);
  for i := 0 to |a|
    invariant |c| == |a| + |b|
    invariant Value(c, B) == Value(a[..i], B) * Value(b, B)
  {
    for j := 0 to |b|
      invariant |c| == |a| + |b|
      invariant Value(c, B) == Value(a[..i], B) * Value(b, B) + a[i] * Pow(B, i) * Value(b[..j], B)
    {
      // WHY: ValueUpdate speaks about the old c and c[i + j := ...], so call it before the update.
      ValueUpdate(c, B, i + j, a[i] * b[j]);
      ValuePrefix(b, B, j);
      PowAdd(B, i, j);
      InnerStep(Value(a[..i], B), Value(b, B), a[i], Pow(B, i), Value(b[..j], B), b[j], Pow(B, j));
      c := c[i + j := c[i + j] + a[i] * b[j]];
    }
    assert b[..|b|] == b;
    ValuePrefix(a, B, i);
    OuterStep(Value(a[..i], B), Value(b, B), a[i], Pow(B, i));
  }
  assert a[..|a|] == a;
  var carry;
  r, carry := Normalize(c, B);
  ProductFits(a, b, B);
  CarryZero(Value(r, B), carry, Pow(B, |c|), Value(a, B) * Value(b, B));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two phases. First the columns: nested loops over i and j (R4) that add a[i] * b[j] into
    entry i + j of c, a sequence of zeros (R2). Then one carry pass, milestone Normalize (the
    W1 loop shape, plus a carry). Every Value of an updated or extended sequence comes from a
    lemma (R1, R3), and every regrouping of products of Value and Pow terms from a lemma on
    bare variables (R5).
H2. Outer invariant: Value(c, B) == Value(a[..i], B) * Value(b, B). Inner invariant: that plus
    a[i] * Pow(B, i) * Value(b[..j], B). Both loops restate |c| == |a| + |b|. Inner body, before
    the update: ValueUpdate at entry i + j, ValuePrefix(b, B, j), PowAdd(B, i, j), then one
    regrouping lemma. After the inner loop: assert b[..|b|] == b; ValuePrefix(a, B, i); one
    regrouping lemma. Normalize: invariant Value(r, B) + carry * Pow(B, i) == Value(c[..i], B);
    in the body ValuePrefix(c, B, i), and ValuePrefix at r + [t % B] with the slice step (R3),
    then a lemma (t % B) * P + (t / B) * (B * P) == t * P. ProductFits: ValueBound(a, B),
    ValueBound(b, B), PowAdd(B, |a|, |b|) and a lemma x * y < X * Y on bare variables. At the
    end of Mul: ProductFits(a, b, B), then a lemma R + k * P == V && V < P ensures k == 0 on
    bare nat variables, called at Value(r, B), carry, Pow(B, |c|), Value(a, B) * Value(b, B).
H3. The regrouping lemmas, each with an empty body (other groupings verify too):
      lemma InnerStep(X: int, Y: int, ai: int, P: int, V: int, bj: int, Q: int)
        ensures X * Y + ai * P * V + (ai * bj) * (P * Q) == X * Y + ai * P * (V + bj * Q)
      lemma OuterStep(X: int, Y: int, ai: int, P: int) ensures X * Y + ai * P * Y == (X + ai * P) * Y
    Inner body:
      ValueUpdate(c, B, i + j, a[i] * b[j]); ValuePrefix(b, B, j); PowAdd(B, i, j);
      InnerStep(Value(a[..i], B), Value(b, B), a[i], Pow(B, i), Value(b[..j], B), b[j], Pow(B, j));
      c := c[i + j := c[i + j] + a[i] * b[j]];
    After it: assert b[..|b|] == b; ValuePrefix(a, B, i);
      OuterStep(Value(a[..i], B), Value(b, B), a[i], Pow(B, i));
    End: assert a[..|a|] == a; var carry; r, carry := Normalize(c, B); ProductFits(a, b, B);
      CarryZero(Value(r, B), carry, Pow(B, |c|), Value(a, B) * Value(b, B));
    with  lemma CarryZero(R: nat, k: nat, P: nat, V: nat) requires R + k * P == V && V < P
            ensures k == 0 {}   (an empty body verifies; if k > 0 { MulLe(1, k, P); } works too)
    ProductFits body: ValueBound(a, B); ValueBound(b, B); PowAdd(B, |a|, |b|);
      ProductBound(Value(a, B), Pow(B, |a|), Value(b, B), Pow(B, |b|));
    with  lemma ProductBound(x: int, X: int, y: int, Y: int) requires 0 <= x < X && 0 <= y < Y
            ensures x * y < X * Y {}
    Normalize body: var t := c[i] + carry; ValuePrefix(c, B, i); ValuePrefix(r + [t % B], B, i);
      assert (r + [t % B])[..i + 1] == r + [t % B]; CarryStep(t, B, Pow(B, i));
      r, carry := r + [t % B], t / B;   and after the loop: assert c[..|c|] == c;
*/
