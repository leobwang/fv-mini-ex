// M144 | Token bucket output obeys its arrival curve | 10-15 min | recursive spec functions, induction on a window, strengthened induction hypothesis, decreases, helper lemma, {:induction false} [R46]
// GOAL
//   A token-bucket shaper (as in Linux tc's tbf), reduced to one bucket, packets of one size
//   (each costs one token) and integer ticks. The bucket holds tok tokens, at most its depth
//   B = 5, and gains R = 2 tokens per tick; backlog counts the packets waiting. arr[t] packets
//   arrive at tick t. Tick t first refills (Refill = min(B, tok + R): tokens above B are lost),
//   then sends as many packets as it has tokens (Sent = min(backlog + arr[t], Refill)), one
//   token each; the rest wait. At(arr, t) is the bucket before tick t; it starts full with
//   nothing waiting, Bucket(B, 0). Out(arr, t) is what tick t sends, and SumOut(arr, i, j) the
//   total sent in the window of ticks [i, j). There is no state machine (Init/Next) and no
//   network channel here: the shaper is a deterministic function of arr, and only what
//   arrives is arbitrary.
//   Prove Conforms: whatever arrives, every window of n = j - i ticks sends at most B + R * n
//   packets. In network calculus (the theory of worst-case delay bounds), B + R * n is the
//   arrival curve with burst sigma = B and rate rho = R: the promise a shaper makes to the
//   next hop. It is the standard form, not the tightest one: a tick refills before it sends,
//   so a window of n >= 1 ticks sends at most B + R * (n - 1), and arr = [9, 9, 9] reaches
//   that. Conforms as stated is not proved by an induction on the window; your helper lemma
//   carries more. Mark the helper {:induction false}: it stops Dafny from finding the
//   induction on its own, so the recursive call you write is visibly the step.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const R := 2
const B := 5

datatype Bucket = Bucket(tok: nat, backlog: nat)

ghost function Refill(b: Bucket): nat
{
  if b.tok + R <= B then b.tok + R else B
}

ghost function Sent(b: Bucket, a: nat): nat
{
  if b.backlog + a <= Refill(b) then b.backlog + a else Refill(b)
}

ghost function Tick(b: Bucket, a: nat): Bucket
{
  Bucket(Refill(b) - Sent(b, a), b.backlog + a - Sent(b, a))
}

ghost function At(arr: seq<nat>, t: nat): Bucket
  requires t <= |arr|
{
  if t == 0 then Bucket(B, 0) else Tick(At(arr, t - 1), arr[t - 1])
}

ghost function Out(arr: seq<nat>, t: nat): nat
  requires t < |arr|
{
  Sent(At(arr, t), arr[t])
}

ghost function SumOut(arr: seq<nat>, i: nat, j: nat): nat
  requires i <= j <= |arr|
  decreases j - i
{
  if i == j then 0 else Out(arr, i) + SumOut(arr, i + 1, j)
}
// END SPEC

/* SKELETON · Conforms
  1. Why the direct route fails: an induction on the window gives at most B + R * (n - 1) for
     the ticks after the first, and the first tick alone may send up to B. The bound B is what
     a full bucket allows; the real limit at the window's start is what the bucket holds then.
                                                                                              R3
  2. Write a helper lemma outside the spec (here, above Conforms), `lemma {:induction false}`,
     with Conforms's requires. Its ensures is Conforms's with the burst allowance B replaced
     by a fact about the bucket's state at the start of the window, so that the statement
     for [i + 1, j) gives the statement for [i, j). Choosing that fact is the exercise.       R3
  3. Its body: an induction from the left end, as SumOut is defined: when i < j, one
     recursive call on the window [i + 1, j).                                                 R1
  4. The call moves i up, so the default measure does not shrink: give the helper a
     decreases clause, the window's length.                                                   R2
  5. Conforms calls the helper on [i, j). What remains is a bound on the bucket at tick i.
     Probe with an assert whether Dafny already knows it; if not, prove it as W1 does.        W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Empty Conforms (the stub):
  "a postcondition could not be proved on this return path", related location its ensures,
  1 error. The helper without its recursive call: the same message at its `if i < j {`,
  related location the helper's ensures, 1 error. Without step 4: "cannot prove termination;
  try supplying a decreases clause" at the recursive call, 1 error. A helper that keeps B
  (Conforms's own ensures): the same error as without the recursive call. Steps 2-4 without
  the call in Conforms: the stub's error.
*/

// WHY: Conforms itself is not inductive (the first tick may send the whole burst B). With the
// tokens at the window's start in place of B, one tick's step is Out + tok' == Refill <= tok + R.
lemma {:induction false} Window(arr: seq<nat>, i: nat, j: nat)
  requires i <= j <= |arr|
  ensures SumOut(arr, i, j) <= At(arr, i).tok + R * (j - i)
  decreases j - i  // WHY: the call moves i up; the default measure (arr, i, j) does not shrink
{
  if i < j {
    Window(arr, i + 1, j);
  }
}

// BEGIN SPEC
lemma Conforms(arr: seq<nat>, i: nat, j: nat)
  requires i <= j <= |arr|
  ensures SumOut(arr, i, j) <= B + R * (j - i)
// END SPEC
{
  // WHY: At(arr, i).tok <= B needs no lemma: one unfolding of At, and Refill is capped at B.
  Window(arr, i, j);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inducting on Conforms itself fails: the first tick can spend the whole burst B. Prove a
    stronger statement about every window by induction from its left end (R1, R2), the way
    R3_left does for the jar, then finish as W1_window does.
H2. Replace B by the tokens the bucket holds before the window starts. The step is one tick:
    what tick i sends plus what it leaves is Refill, at most tok + R. The bound at tick i
    itself comes from the cap in Refill, with no induction (unlike W1_full).
H3. lemma {:induction false} Window(arr: seq<nat>, i: nat, j: nat) requires i <= j <= |arr|
      ensures SumOut(arr, i, j) <= At(arr, i).tok + R * (j - i)  decreases j - i
    Body: the recursive call on [i + 1, j) when i < j. Conforms: one call Window(arr, i, j).
*/
