// M242 | CFS tick and monotone min_vruntime | 15-20 min | argmin loop, tie-break invariant, one cell write, recursive ghost minimum, slice extensionality, window invariant, scheduling
// GOAL
//   Linux's CFS (Completely Fair Scheduler) gives each runnable task a vruntime, the CPU time it
//   has received, and runs the task with the smallest one. Here vr: array<int> is the run queue
//   (vr[t] is task t's vruntime, vr.Length > 0) and minv is its min_vruntime, a floor that never
//   decreases. Write Tick(vr, minv, d): pick the task k with the smallest vruntime (the lowest
//   index on a tie); run it for d time units, 0 <= d <= SLICE = 4, so vr[k] grows by d and
//   nothing else changes; return k and the new floor, the larger of minv and the smallest new
//   vruntime. Also show the queue stays InWindow: every vruntime lies between the floor and
//   floor + SLICE (a modeling invariant, not a Linux guarantee). Tick is one atomic step under
//   the kernel lock: nothing else runs meanwhile. Subset: pick_next_entity, update_curr,
//   update_min_vruntime, every task at weight NICE_0 (vruntime is plain time); no other weights,
//   no sleeper credit, no EEVDF lag. The helpers Min, Max, MinSeq (ghost: specs and invariants
//   only, never code) and InWindow are defined, one comment each, in the spec region below.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const SLICE: int := 4

// The smaller and the larger of two ints (compiled: code may call them).
function Min(x: int, y: int): int { if x <= y then x else y }
function Max(x: int, y: int): int { if x >= y then x else y }

// The smallest element of a nonempty sequence; it peels off the last element.
ghost function MinSeq(s: seq<int>): int
  requires |s| > 0
{
  if |s| == 1 then s[0] else Min(MinSeq(s[..|s| - 1]), s[|s| - 1])
}

// Every element of s lies between m and m + SLICE.
ghost predicate InWindow(s: seq<int>, m: int)
{
  forall i :: 0 <= i < |s| ==> m <= s[i] <= m + SLICE
}
// END SPEC

/* SKELETON · Tick
  1. Pick. k := 0, then one loop for i := 1 to vr.Length that moves k to i when vr[i] is
     lower. This loop does not write vr. Three invariants, in words: k is a visited index
     (so vr[k] is in range); vr[k] is at most every visited vruntime; and every visited
     index before k holds a strictly larger one. R1 keeps the LAST best of a tie; here the
     lowest index must win, which decides both the test and the third invariant.            R1
  2. Charge. One write: vr[k] grows by d. The vr[..] postcondition then needs no step, and
     what step 1 proved about vr[j] is now known about old(vr[j]).                          R2
  3. Recompute. A second loop over the NEW vruntimes keeps a compiled running minimum m:
     start at vr[0], loop i from 1, update with Min. Code cannot call MinSeq.                R4
     Its invariants, in words:
       m is MinSeq of the visited part (the R3 step first in the body);                  R3, R4
       m is at most every visited vruntime (that ordering fact about MinSeq is not
         known by itself);                                                                  R5
       and one more, for the window. At slot k the new vruntime is old(vr[k]) + d, and
       InWindow needs it to be at most the new floor + SLICE. d <= SLICE, so what must be
       true of m? Prove it as an invariant (an invariant may mention old). It is in H3.
  4. After the loop: the R4 extensionality step that turns vr[..vr.Length] into vr[..],
     then the floor is Max(minv, m). The window postcondition then needs no step: the other
     slots keep their old vruntimes, which were in the window of minv.
  Checkpoints. Without the bound on k: five errors, "index out of range", on the two other
  invariants of step 1 (three), the loop's test and the write. Without "vr[k] is at most
  every visited vruntime": two errors, "this invariant could not be proved to be maintained
  by the loop", on the strict invariant of step 1 and on the window invariant of step 3.
  Without the strict invariant: one error, "a postcondition could not be proved on this
  return path", at forall j :: 0 <= j < k ==> old(vr[k]) < old(vr[j]). The test
  vr[i] <= vr[k] in place of vr[i] < vr[k]: one error, "not maintained" on the strict
  invariant. Without the MinSeq invariant of step 3, or without the step after the loop: one
  error, the postcondition newMin == Max(minv, MinSeq(vr[..])). Without the R3 step in the
  body: one error, "not maintained" on the MinSeq invariant. Without "m is at most every
  visited vruntime", or without the window invariant: one error each, the postcondition
  InWindow(vr[..], newMin). The second loop placed before the write: one error, the
  postcondition newMin == Max(minv, MinSeq(vr[..])). newMin := Max(minv, MinSeq(vr[..]));
  in code: rejected before verification, "a call to a ghost function is allowed only in
  specification contexts".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Tick(vr: array<int>, minv: int, d: int) returns (k: int, newMin: int)
  requires vr.Length > 0
  requires 0 <= d <= SLICE
  requires InWindow(vr[..], minv)
  modifies vr
  ensures 0 <= k < vr.Length
  ensures forall j :: 0 <= j < vr.Length ==> old(vr[k]) <= old(vr[j])
  ensures forall j :: 0 <= j < k ==> old(vr[k]) < old(vr[j])
  ensures vr[..] == old(vr[..])[k := old(vr[k]) + d]
  ensures newMin == Max(minv, MinSeq(vr[..]))
  ensures InWindow(vr[..], newMin)
// END SPEC
{
  k := 0;
  for i := 1 to vr.Length
    invariant 0 <= k < i
    invariant forall j :: 0 <= j < i ==> vr[k] <= vr[j]
    invariant forall j :: 0 <= j < k ==> vr[k] < vr[j]   // WHY: strict test below keeps the lowest index of a tie
  {
    if vr[i] < vr[k] {
      k := i;
    }
  }
  vr[k] := vr[k] + d;
  var m := vr[0];
  for i := 1 to vr.Length
    invariant m == MinSeq(vr[..i])
    invariant forall j :: 0 <= j < i ==> m <= vr[j]      // WHY: MinSeq's ordering needs an induction; the loop carries it
    invariant old(vr[k]) <= m                            // WHY: every new vruntime is >= the picked one's old value; the window at slot k needs it
  {
    assert vr[..i + 1][..i] == vr[..i];                  // WHY: lets MinSeq(vr[..i + 1]) unfold one element
    m := Min(m, vr[i]);
  }
  assert vr[..vr.Length] == vr[..];                      // WHY: the invariant at i = vr.Length is about vr[..vr.Length]
  newMin := Max(minv, m);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops with the one write between them. The first picks k (R1, turned round: the
    minimum, and the lowest index on a tie). The second recomputes the minimum of the new
    vruntimes with a compiled m (R3, R4, R5). Then the floor is Max(minv, m).
H2. Pick: if vr[i] < vr[k] { k := i; } (strict, so a tie keeps the earlier index), with the
    bound, "vr[k] is a minimum so far" and "everything before k is strictly larger". Charge:
    vr[k] := vr[k] + d;. Recompute: m := vr[0]; then m := Min(m, vr[i]); with the R3 step
    first in the body, and invariants m == MinSeq(vr[..i]) and "m is at most every visited
    vruntime". The window at slot k needs old(vr[k]) + d <= newMin + SLICE: the new minimum
    must not drop below the picked task's old vruntime.
H3. invariant 0 <= k < i
    invariant forall j :: 0 <= j < i ==> vr[k] <= vr[j]
    invariant forall j :: 0 <= j < k ==> vr[k] < vr[j]
    ... and in the second loop:
    invariant m == MinSeq(vr[..i])
    invariant forall j :: 0 <= j < i ==> m <= vr[j]
    invariant old(vr[k]) <= m
    (steps: assert vr[..i + 1][..i] == vr[..i]; in the body, assert vr[..vr.Length] == vr[..];
    after the loop)
*/
