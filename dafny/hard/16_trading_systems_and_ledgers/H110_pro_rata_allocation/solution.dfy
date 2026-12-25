// H110 | Pro-rata allocation with FIFO remainder | 45-90 min | seq comprehension, nonlinear arithmetic, floor division, lemma calls, proof by contradiction, {:induction false}, sum-update lemma, forall statement, disjunctive invariant, extensionality, milestones, trading systems
// GOAL
//   One price level of a limit order book: the resting (passive) orders waiting at one price,
//   in time priority (q[0] arrived first). q[i] is order i's size in integer lots, and
//   T = Sum(q) > 0 is the level's total. An aggressor (an incoming order that trades against
//   the level) fills F <= T lots. Pro-rata matching splits F in proportion to size instead of
//   by arrival: order i's base share is floor(F * q[i] / T), written F * q[i] / Sum(q) (Dafny's
//   / on nat rounds down). Rounding down leaves a remainder of fewer than |q| lots, and it goes
//   FIFO (first in, first out): to the earliest orders first, each filled up to its full size
//   before the next gets any. This is a subset of the rule at the CME (Chicago Mercantile
//   Exchange): no minimum-allocation threshold and no top-order priority. Write ProRata(F, q):
//   the allocation a has one entry per order, hands out exactly F lots, gives every order at
//   least its base share and at most its size, and gives extra lots to an order only when every
//   earlier order is full. Sum is head-first (s[0] + Sum(s[1..])) and compiled, so code may
//   call it; the update lemma you need is M192's SumUpdate (a milestone below). The milestone
//   SumScaleLe carries {:induction false}: Dafny's automatic induction would prove it with an
//   empty body, so its recursive call is yours.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ProRata
  Prove the milestones of step 6 first: BaseAlloc is the method's first line.
  1. The base shares: base := BaseAlloc(F, q). Start a := base and the remainder
     rem := F - Sum(base), declared rem: nat (BaseAlloc's Sum(b) <= F makes that legal; the
     cheatsheet's Traps say what an int rem breaks).
  2. One loop, for i := 0 to |q|, hands out the remainder in time priority. Order i has
     room := q[i] - a[i] and gets give := the smaller of rem and room (an if-then-else);
     declare both nat. They are W2's room and p.                                            W2
  3. Five invariants, in words (the bound i <= |q| comes with the for loop):
       a keeps q's length (first: the indexes in the others need it)
       every entry stays between its base share and its size:  forall k :: 0 <= k < |q| ==> …
       no lot is lost: the lots in a plus rem make F
       nothing is left, or every order before i is full:
         rem == 0 || forall k :: 0 <= k < i ==> …                                            W2
       FIFO so far: an order that got more than its base has only full orders before it
         (shape: forall k, j :: 0 <= k < j < |q| && … ==> …; base is a plain local, so the
         invariant may name it)
     No step for the FIFO invariant: work out from the other invariants why give is 0
     whenever it would break it (at j == i, and at a later j).
  4. In the body: the update lemma on a, BEFORE a changes (M192); then update a and rem. R6, W2
  5. After the loop: when rem > 0 the fourth invariant says every order is full, entry by
     entry. Assert the sequence equality a == q (W2's last step): from it Dafny gets
     Sum(a) == Sum(q) >= F, which with the no-lot-lost invariant contradicts rem > 0. The
     ensures then need no step.                                                             W2
  6. Milestones, after the body (each optional: change or delete it):
       BaseAlloc: the comprehension (R4); a forall statement that gives b[k] <= q[k] at every
         index from FloorLe (R5); then the total, from SumScaleLe and CancelT in that order
         (SumScaleLe's requires needs no step: R4's last probe).                    R4, R5, W1
       FloorLe: one product inequality in a lemma of its own (the guide's MulMono: write it
         next to FloorLe), and one call of it. Which product does F <= T give? (An assert of
         the product works in some orders and not in others: Traps.)                       R1
       SumScaleLe: the recursive call on the tails.                                          R3
       CancelT: by contradiction, with S > F as the branch: one MulMono call whose product
         contradicts S * T <= F * T.                                                         R2
       SumUpdate: M192's proof, one recursive call on the tail.                              R6
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the update-lemma call
  (step 4): "this invariant could not be proved to be maintained by the loop", on the no-lot-
  lost invariant; the call written after the update of a: the same error. Without the
  nothing-left-or-full invariant: that error on the FIFO invariant, plus "assertion might not
  hold" at the after-loop assert. Without the FIFO invariant: "a postcondition could not be
  proved on this return path", on the FIFO ensures. Without step 5: that error on ensures
  Sum(a) == F. Without the length invariant: five "index out of range" errors, in the three
  invariants that index a. Without the between invariant: the postcondition error on the
  base-share ensures, plus "result of operation might violate subset type constraint for
  'nat'" at room's q[i] - a[i]. give := rem (no room cap): the between invariant is "not
  maintained" (q = [1, 1, 2], F = 3: base [0, 0, 1], rem 2, and order 0 would get 2 lots of
  its 1). give := room alone: "value does not satisfy the subset constraints of 'nat'" at
  rem := rem - give (q = [1, 3], F = 1: rem 1, room 1 at order 0, then room 3 at order 1).
  rem declared without : nat: that same message, once, at give (with no room local, give's
  q[i] - a[i] written twice inline, it adds the postcondition error on Sum(a) == F). In
  BaseAlloc: without the FloorLe forall: "Verification out of resource (BaseAlloc)". Without
  CancelT: the same message, or no error: the verifier sometimes finds that step itself. Without SumScaleLe: "a precondition for this call could not be proved" at
  CancelT (related location: S * T <= F * T). The comprehension without
  requires 0 <= k < |q|: "index out of range" at q[k]. FloorLe with no call, or with
  assert F * x <= T * x; in its place: "Verification out of resource (FloorLe)" (the product
  order matters: assert x * F <= x * T; in its place verifies). CancelT with no call: the
  postcondition error on S <= F; with assert (F + 1) * T <= S * T; in place of the call:
  "assertion might not hold" (assert T * (F + 1) <= T * S; verifies); the call outside the
  if: "a precondition for this call could not be proved" (MulMono's y <= z). SumScaleLe
  without its recursive call: the postcondition error on its ensures.
*/

// BEGIN SPEC
function Sum(s: seq<nat>): nat {
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

method ProRata(F: nat, q: seq<nat>) returns (a: seq<nat>)
  requires Sum(q) > 0 && F <= Sum(q)
  ensures |a| == |q|
  ensures Sum(a) == F
  ensures forall i :: 0 <= i < |q| ==> F * q[i] / Sum(q) <= a[i] <= q[i]
  ensures forall i, j :: 0 <= i < j < |q| && a[j] > F * q[j] / Sum(q) ==> a[i] == q[i]
// END SPEC
{
  var base := BaseAlloc(F, q);
  a := base;
  var rem: nat := F - Sum(base);   // WHY: declared nat, so give (at most rem) is a nat too
  for i := 0 to |q|
    invariant |a| == |q|
    invariant forall k :: 0 <= k < |q| ==> base[k] <= a[k] <= q[k]
    invariant Sum(a) + rem == F
    invariant rem == 0 || forall k :: 0 <= k < i ==> a[k] == q[k]
    invariant forall k, j :: 0 <= k < j < |q| && a[j] > base[j] ==> a[k] == q[k]
  {
    var room: nat := q[i] - a[i];
    var give: nat := if rem < room then rem else room;
    SumUpdate(a, i, a[i] + give);   // WHY: before the update, while a is the old sequence
    a := a[i := a[i] + give];
    rem := rem - give;
  }
  if rem > 0 {
    assert a == q;
  }
}

// MILESTONE (optional: change or delete)
// The base shares: floor(F * q[k] / T) for every order, never more than the order's size, and
// together at most F.
method BaseAlloc(F: nat, q: seq<nat>) returns (b: seq<nat>)
  requires Sum(q) > 0 && F <= Sum(q)
  ensures |b| == |q|
  ensures forall k :: 0 <= k < |q| ==> b[k] == F * q[k] / Sum(q) && b[k] <= q[k]
  ensures Sum(b) <= F
{
  var T := Sum(q);
  b := seq(|q|, k requires 0 <= k < |q| => F * q[k] / T);
  forall k | 0 <= k < |q|
    ensures b[k] <= q[k] && b[k] * T <= F * q[k]
  {
    FloorLe(F, T, q[k]);
    // WHY: only for speed. The verifier knows this fact about / by itself, but in this method, which
    // also holds products, it may run out of resource before it uses it.
    FloorDown(F * q[k], T);
  }
  SumScaleLe(F, T, q, b);
  CancelT(Sum(b), F, T);
}

// Helper (not a milestone): one product inequality in a context of its own (guide R1).
lemma MulMono(y: nat, z: nat, c: nat)
  requires y <= z
  ensures y * c <= z * c
{
}

// MILESTONE (optional: change or delete)
// A share of at most the whole is at most the order's size.
lemma FloorLe(F: nat, T: nat, x: nat)
  requires 0 < T && F <= T
  ensures F * x / T <= x
{
  MulMono(F, T, x);
}

// Rounding down: the floor of n / T, times T, is at most n.
lemma FloorDown(n: nat, T: nat)
  requires 0 < T
  ensures n / T * T <= n
{
}

// MILESTONE (optional: change or delete)
// Entry by entry b[k] * T <= F * q[k], so the same holds for the sums.
lemma {:induction false} SumScaleLe(F: nat, T: nat, q: seq<nat>, b: seq<nat>)
  requires |b| == |q|
  requires forall k :: 0 <= k < |q| ==> b[k] * T <= F * q[k]
  ensures Sum(b) * T <= F * Sum(q)
{
  if |q| > 0 {
    SumScaleLe(F, T, q[1..], b[1..]);
  }
}

// MILESTONE (optional: change or delete)
// Cancel a positive factor T from both sides.
lemma CancelT(S: nat, F: nat, T: nat)
  requires T > 0 && S * T <= F * T
  ensures S <= F
{
  if S > F {
    MulMono(F + 1, S, T);
  }
}

// MILESTONE (optional: change or delete)
// M192's update lemma: how Sum changes when one entry changes.
lemma SumUpdate(s: seq<nat>, i: nat, v: nat)
  requires i < |s|
  ensures Sum(s[i := v]) == Sum(s) - s[i] + v
{
  if i > 0 {
    SumUpdate(s[1..], i - 1, v);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two phases: the base shares (BaseAlloc), then one FIFO pass that tops orders up with the
    remainder. Every nonlinear fact (a product inequality, cancelling a factor) goes in its own
    small lemma and is called where needed (R1, R2): the call works however the product is
    written, an assert only in some orders. The sum fact is an induction (R3).
H2. The FIFO pass is W2's pour with two more invariants: the base share as a lower bound, and
    "an order with extra has only full orders before it". After the loop, rem > 0 would mean
    a == q, which is W2's last step. BaseAlloc is W1 with a forall statement (R5) and a
    CancelT call added.
H3. Invariants, after |a| == |q|:
      invariant forall k :: 0 <= k < |q| ==> base[k] <= a[k] <= q[k]
      invariant Sum(a) + rem == F
      invariant rem == 0 || forall k :: 0 <= k < i ==> a[k] == q[k]
      invariant forall k, j :: 0 <= k < j < |q| && a[j] > base[j] ==> a[k] == q[k]
    BaseAlloc: var T := Sum(q); b := seq(|q|, k requires 0 <= k < |q| => F * q[k] / T);
      forall k | 0 <= k < |q| ensures b[k] <= q[k] { FloorLe(F, T, q[k]); }
      SumScaleLe(F, T, q, b); CancelT(Sum(b), F, T);
    FloorLe: MulMono(F, T, x);   CancelT: if S > F { MulMono(F + 1, S, T); }
*/
