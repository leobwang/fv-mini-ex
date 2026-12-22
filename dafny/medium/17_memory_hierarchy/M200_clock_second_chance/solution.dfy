// M200 | CLOCK eviction | 15-20 min | old and a frame invariant, modular index, ghost out-parameter, forall statement with a witness, memory hierarchy
// GOAL
//   When physical memory is full, the operating system evicts the page held in one page frame (a
//   page-sized slot of physical memory). It picks the frame with CLOCK ("second chance"), a cheap
//   approximation of least-recently-used. FRAMES = 8 frames sit in a circle. Each frame f has a
//   reference bit ref[f]: it models the x86 page-table entry's Accessed bit, which the MMU (the
//   address-translation hardware) sets on every access to the page and only software clears. The
//   hand points at one frame. Fwd(h, e) is the frame e steps clockwise from frame h (it wraps
//   round past frame 7 to frame 0; it is written as a case split, which equals (h + e) % FRAMES
//   for 0 <= h < FRAMES and 0 <= e <= FRAMES). Write Evict: sweep clockwise from the hand; while
//   the frame under the sweep has its bit set, clear the bit (that frame's second chance) and move
//   on. The first frame with a clear bit is the victim. If all 8 bits are set, the sweep clears
//   them all, comes back to the hand, and the hand's frame is the victim. The ghost out-parameter
//   d says how far the sweep went: the victim is Fwd(hand, d). Code cannot read a ghost variable,
//   so count the steps in a compiled variable and assign d at the end. old(ref[f]) is the bit on
//   entry. There is no timing here (no cycle counts).
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const FRAMES: int := 8

// The frame e steps clockwise from frame h, for 0 <= h < FRAMES and 0 <= e <= FRAMES: it wraps
// round at most once, so it equals (h + e) % FRAMES there.
function Fwd(h: int, e: int): int
{
  if h + e < FRAMES then h + e else h + e - FRAMES
}
// END SPEC

/* SKELETON · Evict
  1. Two compiled locals: the step count k (start 0) and the frame under the sweep i (start at
     the hand). d is ghost, so it cannot be the loop's counter: the guard reads k.               R3
  2. One while loop: go on while k < FRAMES and the bit at i is set. Body: clear ref[i], move i
     one frame on, wrapping from 7 to 0 (% FRAMES), add one to k. Dafny guesses the measure
     decreases FRAMES - k by itself.                                                             R2
  3. Four invariants, one per line. Offsets e count from the hand, so offset e is frame
     Fwd(hand, e):
       the counter:         0 <= k <= FRAMES
       where the sweep is:  i is the frame k steps from the hand                                 R2
       the swept part:      every offset e < k had its bit set on entry and has it clear now     R1
       and one more, about the frames the sweep has not reached yet. The loop writes ref, so
       at the loop head Dafny forgets every cell: find the line from the ensures that fails
       without it.                                                                               R1
  4. After the loop: victim := i; d := k;. If the loop stopped early, the bit at i is clear
     now, and the step 3 line about frames not reached says it was clear on entry too.       R3, W1
  5. The last ensures is about every frame j; the invariants are about offsets from the hand.
     Under if k == FRAMES, a forall statement over j (0 <= j < FRAMES) with one assert inside
     that names j's offset from the hand, so the swept-part invariant fires there.           R4, W2
  Checkpoints. Steps 1–4 without step 5: one error, "a postcondition could not be proved on this
  return path", related location the last ensures (d == FRAMES ==> …). Step 5 without its
  assert: one error, "possible violation of postcondition of forall statement", at the forall
  statement's ensures !ref[j]. Without the step 3 line about frames not reached: two errors,
  the postcondition message (related location: ensures forall e :: d <= e < FRAMES ==> …) and
  "this invariant could not be proved to be maintained by the loop" at the swept-part line: the
  loop must know that the bit it clears was set on entry. Without the "where the sweep is"
  line: four errors, among them "index out of range" at ref[i] in the guard. Without the
  counter line: three errors, a postcondition error (related location: the d <= FRAMES of the
  first ensures) and two "index out of range" in the swept-part line. Moving i with i := i + 1
  (no wrap): one error, "this invariant could not be proved to be maintained by the loop", at
  i == Fwd(hand, k). Without d := k;: five errors, four postcondition errors and "out-parameter
  'd', which is subject to definite-assignment rules, might be uninitialized at this return
  point". The guard d < FRAMES (d as the counter) is rejected before verification: "assignment
  to array element is not allowed in this context, because the statement is in a ghost
  context" at ref[i] := false, and "assignment to non-ghost variable is not allowed in this
  context, because the statement is in a ghost context" at the assignments to i and k.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Evict(ref: array<bool>, hand: int) returns (victim: int, ghost d: int)
  requires ref.Length == FRAMES && 0 <= hand < FRAMES
  modifies ref
  ensures 0 <= d <= FRAMES && victim == Fwd(hand, d)
  ensures forall e :: 0 <= e < d ==> old(ref[Fwd(hand, e)]) && !ref[Fwd(hand, e)]
  ensures forall e :: d <= e < FRAMES ==> ref[Fwd(hand, e)] == old(ref[Fwd(hand, e)])
  ensures d < FRAMES ==> !old(ref[victim])
  ensures d == FRAMES ==> forall j :: 0 <= j < FRAMES ==> !ref[j]
// END SPEC
{
  var k := 0;
  var i := hand;
  while k < FRAMES && ref[i]
    invariant 0 <= k <= FRAMES
    invariant i == Fwd(hand, k)
    invariant forall e :: 0 <= e < k ==> old(ref[Fwd(hand, e)]) && !ref[Fwd(hand, e)]
    // WHY: the loop writes ref, so every cell it has not reached needs this line to keep its bit.
    invariant forall e :: k <= e < FRAMES ==> ref[Fwd(hand, e)] == old(ref[Fwd(hand, e)])
  {
    ref[i] := false;
    i := (i + 1) % FRAMES;
    k := k + 1;
  }
  victim := i;
  d := k;
  if k == FRAMES {
    forall j | 0 <= j < FRAMES
      ensures !ref[j]
    {
      // WHY: the invariant is about Fwd(hand, e); this names the offset e at which it gives j.
      assert j == Fwd(hand, (j - hand) % FRAMES);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The loop is W1's search with W2's writes: a compiled counter k for the ghost d (R3), an index
    that wraps with % (R2), and invariants over offsets from the hand. The last ensures needs a
    forall statement after the loop (R4).
H2. Invariants: the counter's bounds; i == Fwd(hand, k); the swept offsets (set on entry, clear
    now); and the frame line for offsets k..FRAMES - 1 with old (R1). Inside the forall statement,
    give the verifier the offset of j from the hand as a term, as in R4.
H3. The line for cells not reached:
      invariant forall e :: k <= e < FRAMES ==> ref[Fwd(hand, e)] == old(ref[Fwd(hand, e)])
    The assert inside the forall statement: assert j == Fwd(hand, (j - hand) % FRAMES);
    Dafny's % is Euclidean (E020): (j - hand) % FRAMES is in 0 .. FRAMES - 1 even when j < hand.
*/
