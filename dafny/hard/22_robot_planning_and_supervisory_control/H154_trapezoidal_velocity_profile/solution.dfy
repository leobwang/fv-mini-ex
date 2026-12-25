// H154 | Integer trapezoidal velocity profile that stops at the goal | 45-90 min | seq comprehension, concatenation, front-recursive sum, append lemma, induction, {:induction false}, sequence extensionality, nonlinear loop invariant, div and mod, exists witness, milestones, robotics
// GOAL
//   A robot drives D units along a straight track and must stop exactly at the goal. Time is
//   discrete: in tick k it moves vs[k] units (vs: seq<nat>, the speed in units per tick), so it
//   covers Sum(vs) units in all. Its speed limit is vmax >= 1, and its acceleration limit is
//   a_max = 1 (units chosen so): the speed changes by at most 1 per tick. Write Profile(D, vmax),
//   which returns a TRAPEZOIDAL profile vs: Shape(vs, kp, kq) says it starts at rest, ramps up
//   0, 1, ..., kp, holds the peak kp up to index kq (a plateau only if kp > 0), then
//   ramps down by 1 per tick, with at most ONE repeated speed on the way down (to absorb a
//   remainder). The repeated speed may be 0: one extra tick at rest at the end is allowed.
//   Trapezoid(vs, D, vmax) adds: it ends at rest (last speed 0), Sum(vs) == D, every speed is at
//   most vmax, and the peak is as high as allowed: kp == vmax, or (kp + 1) * (kp + 1) > D (a ramp
//   up to kp + 1 and back down alone covers (kp + 1) * (kp + 1) units). So for D == 0 the only
//   profile is [0]. Speeds are nats, so the position never moves back and the robot cannot
//   overshoot. Not claimed: that the profile is the fastest of all. Shape and Trapezoid are ghost
//   predicates (specs, invariants and asserts may use them, code may not).
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Sum(vs) = vs[0] + ... + vs[|vs| - 1]: the distance covered at the speeds vs. It peels off the
// FIRST element.
function Sum(vs: seq<nat>): nat
{
  if |vs| == 0 then 0 else vs[0] + Sum(vs[1..])
}

// vs has the trapezoid shape with ramp end kp and plateau end kq: it ramps up 0, 1, ..., kp (one
// unit per tick), holds kp up to index kq (a plateau only at a positive speed), then descends
// one unit per tick to the end, except that at most ONE speed after the plateau may repeat (0 too:
// one extra tick at rest at the end).
ghost predicate Shape(vs: seq<nat>, kp: nat, kq: nat)
{
  kp <= kq < |vs| && (kp == 0 ==> kq == 0) &&
  (forall k :: 0 <= k <= kp ==> vs[k] == k) &&
  (forall k :: kp <= k <= kq ==> vs[k] == kp) &&
  (forall k :: kq <= k < |vs| - 1 ==> vs[k + 1] + 1 == vs[k] || (kq < k && vs[k + 1] == vs[k])) &&
  (forall i, j :: kq < i < j < |vs| - 1 && vs[i + 1] == vs[i] ==> vs[j + 1] != vs[j])
}

// vs moves the robot exactly D units and ends at rest, never faster than vmax, in the trapezoid
// shape, and its peak kp is as high as vmax and D allow.
ghost predicate Trapezoid(vs: seq<nat>, D: nat, vmax: nat)
{
  |vs| >= 1 && vs[|vs| - 1] == 0 && Sum(vs) == D &&
  (forall k :: 0 <= k < |vs| ==> vs[k] <= vmax) &&
  exists kp: nat, kq: nat :: Shape(vs, kp, kq) && (kp == vmax || (kp + 1) * (kp + 1) > D)
}
// END SPEC

/* SKELETON · Profile
  Build the profile from whole pieces, not tick by tick. The HELPERS after Profile give the
  pieces (Up, Dn, Hold, Insert) and the MILESTONES their sums and the peak (each optional:
  change or delete it); your own helpers go outside the spec regions too. The three inductive
  milestones carry {:induction false}, so the recursive call you write is a real step (R1).
  1. D == 0: vs := [0], plus the witness for the `exists` in Trapezoid: kp = kq = 0.         R5
  2. The peak p, by PeakSpeed: a loop from 1 that climbs while p < vmax and (p + 1) * (p + 1)
     still fits in D; invariant: p * p fits. Its negated guard is the maximality.          R4, W2
  3. The rest D - p * p, split by / and % into c ticks at speed p and a remainder r < p. The
     division facts need no step.                                                         W2
  4. vs := ramp up to p, then c ticks at p, then the ramp down from p with one extra tick at
     speed r, inserted where the ramp down passes r (for r == 0: one extra tick at rest, last).
  5. The sum: a lemma of your own, BuildSum(p, c, r) with requires r < p, called once from
     Profile. It ensures that the built profile's Sum is p * p + c * p + r: SumApp twice to
     split the three pieces, then RampSum, HoldSum and InsertSum. With step 3's facts this is
     Sum(vs) == D. Keep it a lemma: its five calls written in Profile instead run
     out of resource.
  6. The witness for the `exists` in Trapezoid: assert Shape(vs, p, p + c) in Profile. The
     index reasoning across the three pieces needs no step, and neither does the bound
     vs[k] <= vmax. (A lemma for the shape is optional; inline is enough.)                    R5
  Milestones:
  7. SumApp: induction on a. The case |a| == 0 needs an extensionality step, the case
     |a| > 0 another one plus the recursive call.                                      R1, R2
  8. RampSum: induction on p. Write Up(p) as Up(p - 1) + [p] and Dn(p) as [p - 1] + Dn(p - 1)
     (extensionality, R3); the sum of the first one needs SumApp.                     R1, R3
  9. HoldSum: induction on c, writing Hold(c, p) as [p] followed by Hold(c - 1, p).          W1
  10. InsertSum: split s at j (extensionality), then SumApp on each concatenation.          R2
  11. PeakSpeed: the loop of step 2.                                                    R4, W2
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). Without step 1:
  "a precondition for this call could not be proved" at the PeakSpeed call (related location:
  `requires vmax >= 1 && D >= 1`). Without step 1's witness: "a postcondition could not be
  proved on this return path" at its `return` (related locations: the ensures, and "this
  proposition could not be proved" at the `exists` in Trapezoid). Without the BuildSum call:
  the postcondition error at the end of Profile, with the related proposition `Sum(vs) == D`;
  without the Shape assert of step 6, the same error with the related proposition the
  `exists`. BuildSum's five calls written in Profile in place of the BuildSum call:
  "Verification out of resource (Profile)". BuildSum without any one of its
  calls: the postcondition error on its ensures. SumApp without its |a| == 0 step: the
  postcondition error on SumApp's ensures (at that path); without the other extensionality step
  or the recursive call: the same error at the other path. RampSum without any one of its four
  lines, or HoldSum without either of its two: the postcondition error on its ensures. InsertSum
  without any one of its four lines: "Verification out of resource (InsertSum)". PeakSpeed
  without its invariant: two postcondition errors, on 1 <= p <= vmax and on p * p <= D; starting
  the loop at p := 0: "this loop invariant could not be proved on entry".
*/

// BEGIN SPEC
method Profile(D: nat, vmax: nat) returns (vs: seq<nat>)
  requires vmax >= 1
  ensures Trapezoid(vs, D, vmax)
// END SPEC
{
  if D == 0 {
    vs := [0];
    assert Shape(vs, 0, 0);
    return;
  }
  var p := PeakSpeed(D, vmax);
  var c := (D - p * p) / p;
  var r := (D - p * p) % p;
  vs := Up(p) + Hold(c, p) + Insert(Dn(p), p - r, r);
  // WHY: the sum of the built profile is a lemma over p, c, r; its five calls written here
  // instead run out of resource. The shape is light enough to assert here: the witness kp = p,
  // kq = p + c for the `exists` in Trapezoid.
  BuildSum(p, c, r);
  assert Shape(vs, p, p + c);
}

// The distance of the built profile.
lemma BuildSum(p: nat, c: nat, r: nat)
  requires r < p
  ensures Sum(Up(p) + Hold(c, p) + Insert(Dn(p), p - r, r)) == p * p + c * p + r
{
  SumApp(Up(p) + Hold(c, p), Insert(Dn(p), p - r, r));
  SumApp(Up(p), Hold(c, p));
  RampSum(p);
  HoldSum(c, p);
  InsertSum(Dn(p), p - r, r);
}

// HELPERS (optional: change or delete): the pieces of a profile.
// Up(p) = [0, 1, ..., p], the ramp up.
function Up(p: nat): seq<nat> { seq(p + 1, i requires 0 <= i <= p => i) }

// Dn(p) = [p - 1, ..., 1, 0], the ramp down from p.
function Dn(p: nat): seq<nat> { seq(p, i requires 0 <= i < p => p - 1 - i) }

// Hold(c, p) = c ticks at speed p, the plateau after the ramp's top.
function Hold(c: nat, p: nat): seq<nat> { seq(c, i => p) }

// s with x inserted before position j.
function Insert(s: seq<nat>, j: nat, x: nat): seq<nat>
  requires j <= |s|
{
  s[..j] + [x] + s[j..]
}

// MILESTONE (optional: change or delete)
// Sum splits over a concatenation.
lemma {:induction false} SumApp(a: seq<nat>, b: seq<nat>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    SumApp(a[1..], b);
  }
}

// MILESTONE (optional: change or delete)
// The ramp up to p and back down covers p * p units.
lemma {:induction false} RampSum(p: nat)
  ensures Sum(Up(p)) + Sum(Dn(p)) == p * p
{
  if p > 0 {
    assert Up(p) == Up(p - 1) + [p];
    assert Dn(p) == [p - 1] + Dn(p - 1);
    SumApp(Up(p - 1), [p]);
    RampSum(p - 1);
  }
}

// MILESTONE (optional: change or delete)
// c ticks at speed p cover c * p units.
lemma {:induction false} HoldSum(c: nat, p: nat)
  ensures Sum(Hold(c, p)) == c * p
{
  if c > 0 {
    assert Hold(c, p) == [p] + Hold(c - 1, p);
    HoldSum(c - 1, p);
  }
}

// MILESTONE (optional: change or delete)
// One extra tick at speed x covers x more units.
lemma InsertSum(s: seq<nat>, j: nat, x: nat)
  requires j <= |s|
  ensures Sum(Insert(s, j, x)) == Sum(s) + x
{
  assert s == s[..j] + s[j..];
  SumApp(s[..j], s[j..]);
  SumApp(s[..j] + [x], s[j..]);
  SumApp(s[..j], [x]);
}

// MILESTONE (optional: change or delete)
// The highest peak: the largest p <= vmax whose ramp up and down (p * p units) fits in D.
method PeakSpeed(D: nat, vmax: nat) returns (p: nat)
  requires vmax >= 1 && D >= 1
  ensures 1 <= p <= vmax && p * p <= D
  ensures p == vmax || (p + 1) * (p + 1) > D
{
  p := 1;
  while p < vmax && (p + 1) * (p + 1) <= D
    invariant 1 <= p <= vmax && p * p <= D
  {
    p := p + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not build vs tick by tick. A ramp up to p and back down covers p * p units (RampSum),
    each extra tick at the peak p more, and a remainder r < p fits as one repeated speed on the
    way down. So find the peak first (R4), then the number of plateau ticks and the remainder.
H2. p: the largest p <= vmax with p * p <= D (PeakSpeed, R4 and W2). Then c and r from / and %
    of D - p * p by p. The sum of the built profile comes from SumApp and the three sum
    milestones, each an induction with an extensionality step (R1–R3, W1). The `exists` in
    Trapezoid needs its witness, Shape at kp = p and kq = p + c (R5). Prove the sum in a
    lemma over p, c, r, not inline in Profile; the witness can be asserted inline.
H3. vs := Up(p) + Hold(c, p) + Insert(Dn(p), p - r, r);
    lemma BuildSum(p: nat, c: nat, r: nat) requires r < p
      ensures Sum(Up(p) + Hold(c, p) + Insert(Dn(p), p - r, r)) == p * p + c * p + r
    then in Profile: BuildSum(p, c, r); assert Shape(vs, p, p + c);
    In RampSum: assert Up(p) == Up(p - 1) + [p]; assert Dn(p) == [p - 1] + Dn(p - 1);
    then SumApp(Up(p - 1), [p]); and RampSum(p - 1);
*/
