// H039 | Maximum subarray | 30-60 min | Kadane, optimality spec, witness indices [R24]
// GOAL
//   Find a contiguous slice a[lo..hi) of maximum sum (the empty slice, sum 0, is allowed) in one
//   pass. Return the sum AND the witness indices; prove no slice has a larger sum.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · MaxSubarray
  Kadane, in two layers. cur is the best sum of a slice ENDING at i (never below 0: the empty
  slice counts); best is the best sum of any slice seen so far. Each layer is a witness plus a
  bound, and each has its own invariants.
  1. Start with the empty slice in both layers: best, lo, hi := 0, 0, 0 and cur, curLo := 0, 0. R3
  2. One loop: for i := 0 to a.Length.
  3. Layer 1 invariants (the best slice ending at i):
       witness: curLo is a start with 0 <= curLo <= i, and cur is the sum of a[curLo..i)       R2
       bound:   cur bounds every slice that ends at i, one quantifier over the start:
                forall p … ==> … <= cur (the exact formula is H3)                             R1, R4
  4. Layer 2 invariants (the best slice so far): the two postconditions with the bound a.Length
     replaced by i.
       witness: 0 <= lo <= hi <= i, and best is the sum of a[lo..hi)                           R2
       bound:   over every pair p <= q <= i                                                    R1, R5
  5. In the body, layer 1 first: extend the slice ending at i by a[i] if that keeps cur
     positive; otherwise restart with the empty slice at i + 1, moving cur AND curLo.          R3
     Sum unfolds at its upper end by itself, for every start p at once, and the empty slice
     to 0, so no lemma call is needed.                                                         R4
  6. Then layer 2: if cur beats best, copy the value and both witness indices in one line.     R3
     The new pairs (p, i + 1) are covered by the layer-1 bound, the old ones by the invariant. R5
  7. After the loop, the layer-2 invariants at i = a.Length are the postconditions.
  The milestones below restate layer 1 (BestEndingAt) and the unfolding (ExtendAll). In
  guide.dfy, W1 is layer 1 and W2 both layers, on other objects.
  Checkpoints. Without the layer-1 bound: one error, "this invariant could not be proved to be
  maintained by the loop", on the pairs invariant of step 4. Resetting only cur (cur := 0;):
  the same error, on the layer-1 witness. Without the layer-1 witness: two such errors, both
  on the layer-2 witness. Witness range 0 <= curLo <= i left out: "function precondition
  could not be proved" (Sum has a requires), plus two "not maintained" errors.
*/

// BEGIN SPEC
function Sum(s: seq<int>, lo: int, hi: int): int
  requires 0 <= lo <= hi <= |s|
  decreases hi - lo
{
  if lo == hi then 0 else Sum(s, lo, hi - 1) + s[hi - 1]
}

method MaxSubarray(a: array<int>) returns (best: int, lo: int, hi: int)
  ensures 0 <= lo <= hi <= a.Length && best == Sum(a[..], lo, hi)
  ensures forall p, q :: 0 <= p <= q <= a.Length ==> Sum(a[..], p, q) <= best
// END SPEC
{
  best, lo, hi := 0, 0, 0;
  var cur, curLo := 0, 0;
  for i := 0 to a.Length
    invariant 0 <= curLo <= i && cur == Sum(a[..], curLo, i)
    invariant forall p :: 0 <= p <= i ==> Sum(a[..], p, i) <= cur
    invariant 0 <= lo <= hi <= i && best == Sum(a[..], lo, hi)
    invariant forall p, q :: 0 <= p <= q <= i ==> Sum(a[..], p, q) <= best
  {
    if cur + a[i] > 0 {
      cur := cur + a[i];
    } else {
      cur, curLo := 0, i + 1;
    }
    if cur > best {
      best, lo, hi := cur, curLo, i + 1;
    }
  }
}

// MILESTONE (optional: change or delete)
// Best sum of a slice ending exactly at i, as a spec: a witness start and an upper bound.
ghost predicate BestEndingAt(s: seq<int>, i: int, cur: int, curLo: int)
  requires 0 <= i <= |s|
{
  0 <= curLo <= i && cur == Sum(s, curLo, i) &&
  forall p :: 0 <= p <= i ==> Sum(s, p, i) <= cur
}

// MILESTONE (optional: change or delete)
// Extending every slice that ends at i by s[i].
lemma ExtendAll(s: seq<int>, i: int)
  requires 0 <= i < |s|
  ensures forall p :: 0 <= p <= i ==> Sum(s, p, i + 1) == Sum(s, p, i) + s[i]
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Kadane: keep cur, the best sum of a slice ending at the current index (never below 0,
    since the empty slice is allowed), and best, the best seen anywhere. Each layer needs a
    witness invariant (R2) and a bound invariant (R4 for slices ending at i, R5 for all slices
    so far). W2 in guide.dfy has the same two layers on prices.
H2. Step: cur becomes the larger of cur + a[i] and 0 (Dafny has no built-in max: write an
    if). If you reset to 0, the witness start becomes i + 1 (as W1 restarts its run). Every
    slice ending at i + 1 is a slice ending at i extended by a[i], or empty; Dafny unfolds
    Sum(a[..], p, i + 1) for every p by itself (R4). When cur beats best, copy cur, curLo and
    i + 1 into best, lo, hi in one multiple assignment (R3).
H3. invariant 0 <= curLo <= i && cur == Sum(a[..], curLo, i)
    invariant forall p :: 0 <= p <= i ==> Sum(a[..], p, i) <= cur
    invariant 0 <= lo <= hi <= i && best == Sum(a[..], lo, hi)
    invariant forall p, q :: 0 <= p <= q <= i ==> Sum(a[..], p, q) <= best
*/
