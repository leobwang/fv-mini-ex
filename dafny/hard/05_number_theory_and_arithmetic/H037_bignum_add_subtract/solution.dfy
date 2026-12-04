// H037 | Bignum addition and subtraction | 60-90 min | little-endian digit sequences, carry and borrow invariants, Euclidean % for a negative column, induction on an append, value bound, variables-only lemmas, milestones
// GOAL
//   Integers only (int/nat). A bignum is a digit sequence s: seq<nat> in a base B >= 2, stored
//   LITTLE-endian: s[0] is the least significant digit. Digits(s, B) says every digit is < B.
//   Value(s, B) is the number s stands for: Value([]) == 0 and Value(s) == s[0] + B * Value(s[1..])
//   (it peels the FIRST digit). Pow(b, e) is b^e. Prove two schoolbook methods. Add returns a sum r
//   with one digit more than the longer input. Sub, for |b| <= |a| and Value(b) <= Value(a),
//   returns a difference r with |a| digits. Both go once from the least significant digit
//   (column) up, carrying or borrowing 0 or 1; a digit past the end of the shorter input reads
//   as 0. / and % are Dafny's Euclidean division: for B > 0, t % B is in 0 .. B - 1 even for
//   negative t (-7 / 3 == -3, -7 % 3 == 2, where C gives -2 and -1), so a negative column t
//   still has t % B as its digit and -(t / B) as its borrow. Value and Digits are ghost: invariants
//   may use them, code may not. The milestones carry {:induction false}: Dafny's automatic
//   induction is off, so each induction hypothesis is a recursive call you write. Expect "out of
//   resource" as the first error: it does not mean the statement is false, and guide entry R5
//   shows how to find which goal ran out.
//
// GUIDE
//   Entries R1–R6, W1 and W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below each have a SKELETON: the order in which those entries are used. Each
//   MILESTONE has its own short plan.

// BEGIN SPEC
ghost predicate Digits(s: seq<nat>, B: nat) { forall i :: 0 <= i < |s| ==> s[i] < B }

ghost function Value(s: seq<nat>, B: nat): nat {
  if |s| == 0 then 0 else s[0] + B * Value(s[1..], B)
}

function Pow(b: nat, e: nat): nat { if e == 0 then 1 else b * Pow(b, e - 1) }
// END SPEC

// MILESTONE (optional: change or delete)
// A digit d appended at the top (the most significant end) adds d * B^|r|.
// Plan: induction on r. Value peels the FIRST digit, so for a nonempty r, Value(r + [d]) unfolds
// to r[0] and Value((r + [d])[1..]). Say, with an extensionality assert, which append that tail
// is (R1); then the induction hypothesis, Push on the tail of r, finishes. The empty r needs
// nothing.
// Checkpoints. Empty body, without the extensionality assert, or without the recursive call: "a
// postcondition could not be proved on this return path", on ensures Value(r + [d], B) == ….
lemma {:induction false} Push(r: seq<nat>, B: nat, d: nat)
  ensures Value(r + [d], B) == Value(r, B) + d * Pow(B, |r|)
{
  if |r| > 0 {
    assert (r + [d])[1..] == r[1..] + [d];
    Push(r[1..], B, d);
  }
}

// MILESTONE (optional: change or delete)
// The first i + 1 digits of s are worth the first i plus digit i times B^i.
// Plan: a slice is not an append. Say, with an extensionality assert, that the slice of i + 1
// digits is the slice of i digits with digit i appended (R2); then one Push call does the rest.
// Checkpoint. Without the extensionality assert: "a postcondition could not be proved on this
// return path", on ensures Value(s[..i+1], B) == ….
lemma {:induction false} ValuePrefix(s: seq<nat>, B: nat, i: nat)
  requires i < |s|
  ensures Value(s[..i+1], B) == Value(s[..i], B) + s[i] * Pow(B, i)
{
  assert s[..i+1] == s[..i] + [s[i]];
  Push(s[..i], B, s[i]);
}

// MILESTONE (optional: change or delete)
// n digits are worth less than B^n.
// Plan: induction on s, the hypothesis at s[1..] as a call. Name the two numbers involved, the
// value v of s[1..] and p = Pow(B, |s| - 1). The hypothesis says v <= p - 1; multiplying that
// by B is a nonlinear step: MulLe from M060, written again as a helper of your own (R3). Then
// one regrouping assert for (p - 1) * B; with s[0] <= B - 1 the verifier finishes.
// Checkpoints. Empty body: "a postcondition could not be proved on this return path", on
// ensures Value(s, B) < Pow(B, |s|). Without the MulLe call, or without the regrouping assert:
// "Verification out of resource (ValueBound)". Without the recursive call: "a precondition for
// this call could not be proved" at the MulLe call.
lemma {:induction false} ValueBound(s: seq<nat>, B: nat)
  requires B >= 2 && Digits(s, B)
  ensures Value(s, B) < Pow(B, |s|)
{
  if |s| > 0 {
    var v, p := Value(s[1..], B), Pow(B, |s| - 1);
    ValueBound(s[1..], B);
    MulLe(v, p - 1, B);
    assert (p - 1) * B == p * B - B;
  }
}

// Helpers on bare variables: one nonlinear fact each, every body empty.
lemma MulLe(a: int, b: int, c: int)
  requires a <= b && c >= 0
  ensures a * c <= b * c
{
}

lemma CarryBound(t: int, B: int)
  requires B >= 2 && -B <= t < 2 * B
  ensures 0 <= t ==> 0 <= t / B <= 1
  ensures t < B ==> -1 <= t / B <= 0
{
}

lemma Split(t: int, B: int, P: int)
  requires B >= 2
  ensures (t % B) * P + (t / B) * (B * P) == t * P
{
}

lemma Sum3(x: int, y: int, z: int, P: int)
  ensures (x + y + z) * P == x * P + y * P + z * P
{
}

lemma Diff3(x: int, y: int, z: int, P: int)
  ensures (x - y - z) * P == x * P - y * P - z * P
{
}

function Min(x: int, y: int): int { if x <= y then x else y }

/* SKELETON · Add
  Prove the milestones first, or your own versions of them. Helper lemmas of your own go above
  this SKELETON, outside the spec.
  1. n is the longer length. r starts empty and the carry (a nat) at 0. One loop over the
     columns 0 .. n - 1.                                                                       W1
  2. Invariants, by role:
       shape:  r has one digit per column done, each < B; the carry is at most 1
       value:  Value(r) plus carry * Pow(B, i) is the value of a's first i digits plus the value
               of b's first i digits, where an input shorter than i counts whole (cut its prefix
               at the smaller of i and its length)                                             W1
  3. Body: the column sum t is a's digit i (0 past a's end), b's digit i and the carry. The new
     digit is t % B, the new carry t / B. (Testing t >= B and subtracting B also works, with a
     split helper written for that form.)
  4. Before the update, one fact per call:
       the carry stays at most 1: a helper of your own on bare variables about t / B           R4
       a's and b's prefixes grow by one digit: ValuePrefix, only inside that input           R2, W1
       r grows by one digit: Push                                                              R1
       the new digit times Pow(B, i) plus the new carry times B * Pow(B, i) is t * Pow(B, i):
       another helper on bare variables                                                        R4
       t * Pow(B, i) splits into the three parts of the column sum: a third helper on bare
       variables. Inline this one is fragile: written with t, or with a ghost variable for
       Pow(B, i), it runs out of resource                                                      R4
  5. After the loop, the carry becomes the top digit (Push again), and the cut prefixes are a
     and b themselves.                                                                     R1, W1
  Checkpoints. Without the carry helper, or with its fact as an inline assert: "Verification
  out of resource (Add)". The same without the t % B and t / B helper (or with it inline),
  without the three-part split helper, without the ValuePrefix call on b, without the Push call
  in the body, or without the extensionality assert after the loop. Without the ValuePrefix call
  on a: "this invariant could not be proved to be maintained by the loop", on the value
  invariant. Without the final Push: "a postcondition could not be proved on this return path",
  on ensures Value(r, B) == Value(a, B) + Value(b, B).
  "Out of resource (Add)" names no line. Run a scratch copy with --isolate-assertions (R5): it
  points at the invariant line with carry <= 1 when the carry helper is missing; at the value
  invariant for a missing split, three-part split, ValuePrefix or Push; at ensures Value(r, B)
  == … for a missing final Push or extensionality assert. Confirm without the flag.
*/

// BEGIN SPEC
method Add(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>)
  requires B >= 2 && Digits(a, B) && Digits(b, B)
  ensures |r| == (if |a| >= |b| then |a| else |b|) + 1 && Digits(r, B)
  ensures Value(r, B) == Value(a, B) + Value(b, B)
// END SPEC
{
  var n := if |a| >= |b| then |a| else |b|;
  r := [];
  var carry: nat := 0;
  for i := 0 to n
    invariant |r| == i && Digits(r, B) && carry <= 1
    invariant Value(r, B) + carry * Pow(B, i)
              == Value(a[..Min(i, |a|)], B) + Value(b[..Min(i, |b|)], B)
  {
    var x := if i < |a| then a[i] else 0;
    var y := if i < |b| then b[i] else 0;
    var t := x + y + carry;
    // WHY: a fact about t / B or t % B with a symbolic B runs out of resource inline in this
    // loop; on bare variables, in a lemma of its own, it needs no proof at all.
    CarryBound(t, B);
    if i < |a| { ValuePrefix(a, B, i); }
    if i < |b| { ValuePrefix(b, B, i); }
    Push(r, B, t % B);
    Split(t, B, Pow(B, i));
    Sum3(x, y, carry, Pow(B, i));
    r, carry := r + [t % B], t / B;
  }
  Push(r, B, carry);
  assert a[..|a|] == a && b[..|b|] == b;
  r := r + [carry];
}

/* SKELETON · Sub
  The same loop over a's columns, with a borrow in place of the carry.
  1. r starts empty and the borrow (a nat) at 0. The column t is a's digit i minus b's digit i
     (0 past b's end) minus the borrow, an int that may be as low as -B. The new digit is t % B
     and the new borrow -(t / B): Euclidean % puts a negative t's digit in 0 .. B - 1, and
     t / B is -1 there.                                                                        R5
  2. Invariants: Add's, with "Value(r) MINUS borrow * Pow(B, i)" equal to the value of a's
     first i digits minus the value of b's (b cut at the smaller of i and |b|).                W1
  3. Body: the facts of Add's step 4. The carry helper must also cover t < B, giving t / B in
     -1 .. 0, so that -(t / B) is a nat at most 1. The t % B and t / B helper is Add's. The
     three-part split is a's digit minus b's digit minus the borrow: its own helper, stated with
     minus. Add's sum helper on negated arguments does not do: -y for a nat y is rejected, and
     with -(y as int) the loop runs out of resource.                                R2, R1, R4
  4. After the loop the invariant is about a[..|a|] and b's cut prefix, b[..|b|] there: one
     extensionality assert makes those a and b. Only then does it say Value(r) - borrow *
     Pow(B, |a|) == Value(a) - Value(b), which is >= 0. A borrow of 1 would need Value(r) >=
     Pow(B, |a|): ValueBound on r rules that out, and the verifier then sees borrow == 0 by
     itself.                                                                               W1, W2
  Checkpoints. Without the ValueBound call: "a postcondition could not be proved on this
  return path", on ensures Value(r, B) + Value(b, B) == Value(a, B). Without the extensionality
  assert after the loop: "Verification out of resource (Sub)". The same without the carry
  helper (or with only Add's half of it), without the t % B and t / B helper, without the
  three-part split helper (or with Add's on -(y as int) and -(borrow as int)), or without the
  ValuePrefix call on a. Writing -y for the nat y as an argument: "result of operation might
  violate subset type constraint for 'nat'". Without the ValuePrefix call on b, or without the
  Push call: "this invariant could not be proved to be maintained by the loop", on the value
  invariant. With --isolate-assertions (R5) the carry cases point at the invariant line with
  borrow <= 1, the other out of resource cases at the value invariant, and the missing
  extensionality assert becomes the postcondition error on ensures Value(r, B) + ….
*/

// BEGIN SPEC
method Sub(a: seq<nat>, b: seq<nat>, B: nat) returns (r: seq<nat>)
  requires B >= 2 && Digits(a, B) && Digits(b, B) && |b| <= |a| && Value(b, B) <= Value(a, B)
  ensures |r| == |a| && Digits(r, B)
  ensures Value(r, B) + Value(b, B) == Value(a, B)
// END SPEC
{
  r := [];
  var borrow: nat := 0;
  for i := 0 to |a|
    invariant |r| == i && Digits(r, B) && borrow <= 1
    invariant Value(r, B) - borrow * Pow(B, i) == Value(a[..i], B) - Value(b[..Min(i, |b|)], B)
  {
    var y := if i < |b| then b[i] else 0;
    var t := a[i] - y - borrow;
    CarryBound(t, B);
    ValuePrefix(a, B, i);
    if i < |b| { ValuePrefix(b, B, i); }
    Push(r, B, t % B);
    Split(t, B, Pow(B, i));
    Diff3(a[i], y, borrow, Pow(B, i));
    r, borrow := r + [t % B], -(t / B);
  }
  assert a[..|a|] == a && b[..|b|] == b;
  ValueBound(r, B);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both methods are one for loop over the columns with a value invariant that ties r and the
    carry (borrow) to the prefixes of the inputs (W1). Each pass needs one call per nonlinear
    fact: ValuePrefix for the inputs (R2), Push for r (R1), and small helpers on bare variables
    for t / B, t % B and the three-part split of t * Pow(B, i) (R4). When a method runs out of
    resource, --isolate-assertions on a scratch copy shows which goal (R5). The milestones are
    inductions: Push and ValueBound peel the first digit (R1, R3), ValuePrefix is Push after an
    extensionality assert (R2).
H2. Value invariant for Add: Value(r, B) + carry * Pow(B, i) == Value(a[..Min(i, |a|)], B) +
    Value(b[..Min(i, |b|)], B), with your own function Min. Helpers on bare variables, each with
    an empty body: a carry bound, -B <= t < 2 * B gives t / B in -1 .. 1 (and in 0 .. 1 when
    t >= 0, in -1 .. 0 when t < B); the split (t % B) * P + (t / B) * (B * P) == t * P; the
    three-part split (x + y + z) * P == x * P + y * P + z * P, and for Sub the same with minus.
    Two carry helpers (one per method) or one split stated with the borrow also work. Sub's
    invariant uses minus: Value(r, B) - borrow * Pow(B, i) == Value(a[..i], B) -
    Value(b[..Min(i, |b|)], B). After Sub's loop: assert a[..|a|] == a && b[..|b|] == b; and
    ValueBound(r, B).
H3. lemma CarryBound(t: int, B: int) requires B >= 2 && -B <= t < 2 * B
      ensures 0 <= t ==> 0 <= t / B <= 1  ensures t < B ==> -1 <= t / B <= 0 { }
    lemma Split(t: int, B: int, P: int) requires B >= 2
      ensures (t % B) * P + (t / B) * (B * P) == t * P { }
    lemma Sum3(x: int, y: int, z: int, P: int) ensures (x + y + z) * P == x * P + y * P + z * P { }
    lemma Diff3(x: int, y: int, z: int, P: int) ensures (x - y - z) * P == x * P - y * P - z * P { }
    Add body: var t := x + y + carry; CarryBound(t, B); if i < |a| { ValuePrefix(a, B, i); }
      if i < |b| { ValuePrefix(b, B, i); } Push(r, B, t % B); Split(t, B, Pow(B, i));
      Sum3(x, y, carry, Pow(B, i)); r, carry := r + [t % B], t / B;
    after it: Push(r, B, carry); assert a[..|a|] == a && b[..|b|] == b; r := r + [carry];
    Sub body: var t := a[i] - y - borrow; the same calls (ValuePrefix(a, B, i) unguarded), with
      Diff3(a[i], y, borrow, Pow(B, i)) for Sum3; r, borrow := r + [t % B], -(t / B);
    Push: if |r| > 0 { assert (r + [d])[1..] == r[1..] + [d]; Push(r[1..], B, d); }
    ValuePrefix: assert s[..i+1] == s[..i] + [s[i]]; Push(s[..i], B, s[i]);
    ValueBound: if |s| > 0 { var v, p := Value(s[1..], B), Pow(B, |s| - 1);
      ValueBound(s[1..], B); MulLe(v, p - 1, B); assert (p - 1) * B == p * B - B; }
*/
