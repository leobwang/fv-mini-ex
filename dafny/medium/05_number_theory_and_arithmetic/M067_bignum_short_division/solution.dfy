// M067 | Short division of a bignum | 15-20 min | bignum, big-endian digits, quotient digit bound, nonlinear helper lemma, seq append, GIVEN MulLe
// GOAL
//   Integers only. A bignum is a seq<nat> of digits in base B >= 2 (Digits(s, B): every digit is
//   < B), most significant digit first: Val(s, B) is the big-endian value, Val([]) = 0 and
//   Val(s + [x]) = Val(s) * B + x. (The bignum hards use the little-endian Value instead.) Write
//   ShortDiv: divide a by a divisor d with 1 <= d <= B (d == B is allowed, although B itself is
//   not a digit) the schoolbook way, left to right: bring down the next digit, t = r * B + a[i],
//   write the quotient digit t / d and keep the remainder t % d. Return the quotient digits q
//   (as many as a has, each < B) and the final remainder r < d, with
//   Val(q, B) * d + r == Val(a, B). Dafny's / and % are Euclidean
//   (-7 / 3 == -3, -7 % 3 == 2, where C gives -2 and -1); here every number is a nat and d >= 1,
//   so they are the usual quotient and remainder. Val is ghost: code cannot compute it, so the
//   loop works digit by digit. The empty stub reports "a postcondition could not be proved";
//   with / and % inside the loop, expect "out of resource" (SKELETON, step 3).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// GIVEN (proved in division_is_unique)
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

// WHY: a method of its own, so that the loop sees only its ensures: no / and no % there.
method Digit(r: nat, x: nat, B: nat, d: nat) returns (y: nat, z: nat)
  requires r < d && x < B
  ensures y < B && z < d
  ensures y * d + z == r * B + x
{
  MulLe(r + 1, d, B);
  y, z := (r * B + x) / d, (r * B + x) % d;
}

lemma Step(v: int, B: int, d: int, r: int, x: int, y: int, z: int)
  requires y * d + z == r * B + x
  ensures (v * B + y) * d + z == (v * d + r) * B + x
{
}

/* SKELETON · ShortDiv
  1. q starts empty and r at 0. One loop over the digits, most significant first:
     for i := 0 to |a|. In the body, t = r * B + a[i]; append t / d to q; r becomes t % d.    R1
  2. Four invariants:
       q has one digit per digit scanned:            |q| == i                                R1
       every digit written so far is a digit:         Digits(q, B)                            R1
       the remainder is below the divisor:            r < d
       q and r divide the scanned prefix:             the last postcondition, with a
                                                      replaced by a[..i]                      R2
  3. The division of one digit, in a small helper method of your own above ShortDiv: from r < d
     and x < B it returns y = (r * B + x) / d and z = (r * B + x) % d. Let its ensures say all
     that the loop needs: the digit bound y < B, the remainder bound z < d and the
     decomposition y * d + z == r * B + x. Prove the digit bound with one GIVEN MulLe call that
     gives a product bound against the divisor d. The loop then holds no / and no %, so the
     verifier has much less nonlinear arithmetic to search.                                  R3
  4. The value step, in a second helper, a lemma on bare variables. Write v for Val(q, B), so
     that Val(q + [y], B) is v * B + y. Its ensures: the update identity for
     (v * B + y) * d + z. Its requires: the decomposition y * d + z == r * B + x. Call it in
     the body with Val(q, B) for v and the two results of step 3 for y and z.                R4
  5. Unfold Val on a[..i + 1] with the extensionality step, in the body before the update;
     after the loop, the same step for a[..|a|].                                              R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on both
  ensures (and "out-parameter 'r' ... might be uninitialized"). Without the r < d invariant: "a
  precondition for this call could not be proved" at the call of step 3, and the postcondition
  error on `ensures r < d && Val(q, B) * d + r == Val(a, B)`. Without the value invariant, or
  without the step after the loop: that postcondition error alone. Without the |q| == i or the
  Digits invariant: the postcondition error on `ensures |q| == |a| && Digits(q, B)`. Without the
  MulLe call in step 3's helper: "Verification out of resource (<helper>)". If that helper does
  not ensure z < d: "this invariant could not be proved to be maintained by the loop" on r < d;
  if it does not ensure the decomposition: the precondition error at the call of step 4. If it
  does not ensure y < B, or without the call of step 4, or without the extensionality step in
  the body: "Verification out of resource (ShortDiv)". That message names only the method, not
  the missing fact: when you get it, compare each invariant and each helper's requires and
  ensures with steps 2-5, one at a time.
*/

// BEGIN SPEC
ghost function Val(s: seq<nat>, B: nat): nat { if |s| == 0 then 0 else Val(s[..|s|-1], B) * B + s[|s|-1] }

ghost predicate Digits(s: seq<nat>, B: nat) { forall i :: 0 <= i < |s| ==> s[i] < B }

method ShortDiv(a: seq<nat>, B: nat, d: nat) returns (q: seq<nat>, r: nat)
  requires B >= 2 && 1 <= d <= B && Digits(a, B)
  ensures |q| == |a| && Digits(q, B)
  ensures r < d && Val(q, B) * d + r == Val(a, B)
// END SPEC
{
  q, r := [], 0;
  for i := 0 to |a|
    invariant |q| == i
    invariant Digits(q, B)
    invariant r < d
    invariant Val(q, B) * d + r == Val(a[..i], B)
  {
    var y, z := Digit(r, a[i], B, d);
    assert a[..i + 1][..i] == a[..i];
    Step(Val(q, B), B, d, r, a[i], y, z);
    q, r := q + [y], z;
  }
  assert a[..|a|] == a;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is the division you do on paper. Each step brings down a digit, t = r * B + a[i], and
    needs three facts: the new quotient digit t / d is a digit (R3), Val of the longer q and
    the longer prefix unfold one digit (R1, R2), and the value equation survives the update, a
    nonlinear identity best kept in its own lemma (R4).
H2. Invariants: |q| == i, Digits(q, B), r < d, and the value equation on a[..i]. Helpers:
    method Digit(r: nat, x: nat, B: nat, d: nat) returns (y: nat, z: nat)
      requires r < d && x < B  ensures y < B && z < d  ensures y * d + z == r * B + x
    (r < d gives r + 1 <= d: compare (r + 1) * B with d * B), and
    lemma Step(v: int, B: int, d: int, r: int, x: int, y: int, z: int)
      requires y * d + z == r * B + x ensures (v * B + y) * d + z == (v * d + r) * B + x
    with an empty body.
H3. invariant Val(q, B) * d + r == Val(a[..i], B)
    Digit body: MulLe(r + 1, d, B); y, z := (r * B + x) / d, (r * B + x) % d;
    Loop body: var y, z := Digit(r, a[i], B, d); assert a[..i + 1][..i] == a[..i];
    Step(Val(q, B), B, d, r, a[i], y, z); q, r := q + [y], z;
    After the loop: assert a[..|a|] == a;
    These are one choice of helpers and calls; others that give the same facts work as well.
*/
