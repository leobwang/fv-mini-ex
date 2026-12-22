// M256 | fsck pass 5: rebuild and compare the bitmap | 15-20 min | new array, nested loops, exists invariant, slice invariant, flag loop, ghost predicate, block bitmap, fsck, file systems
// GOAL
//   A disk has NB = 16 blocks, numbered 0 .. NB - 1. The inode table is tbl: seq<seq<nat>>, where
//   tbl[i] is the list of block numbers that inode i points to; every entry is below NB (the
//   second requires). Owned(tbl, b) holds when some inode lists block b. The on-disk block
//   bitmap bm, an array<bool> of length NB, should have bm[b] true exactly for the owned blocks,
//   but after a crash it may be wrong. Write Pass5, the bitmap check that e2fsck splits over
//   passes 1 and 5: rebuild the correct bitmap into a new array fixed (fresh, of length NB,
//   fixed[b] <==> Owned(tbl, b)), reading each inode's list with nested loops, then compare it
//   with bm and return ok == true exactly when bm was already right. bm is only read (there is
//   no modifies clause). Owned is a ghost predicate: specs, invariants and asserts may use it,
//   code may not.
//   Model: one block group of 16 blocks, inodes numbered by their position in tbl; no free-block
//   counts, no repair of bm itself (e2fsck would then write fixed back). Real ext2 also marks its
//   metadata blocks in use (superblock, group descriptors, the bitmaps, the inode table); here
//   there are none, so a block is in use exactly when an inode lists it.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes; R1 has no step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Pass5
  1. Allocate fixed with NB cells, all false: no block is marked before any inode is read.
     It is fresh, so writing it never changes bm.                                             R1
  2. Outer loop over the inodes: for i := 0 to |tbl|. Its invariant: fixed marks exactly the
     blocks listed by the inodes already read. For every block b < NB,
       fixed[b] <==> exists <an inode k before i> whose list holds b                          R2
  3. Inner loop over inode i's list: for j := 0 to |tbl[i]|. It writes fixed, so it forgets
     the outer invariant; its own invariant is the outer one with the part of tbl[i] read so
     far added, as a slice.                                                               R5, R3
  4. In the inner body, mark the block tbl[i][j] in fixed. It is a valid index because of the
     second requires.                                                                         R4
  5. After both loops, fixed is the rebuilt bitmap. A comparison loop over the NB blocks keeps
     a flag ok that starts true and becomes false at a block where bm and fixed differ; its
     invariant says what ok means for the blocks compared so far.                             R6
  Checkpoints (try them on a copy with tools/check-file <copy>). fixed allocated without the
  initializer (new bool[NB]): "this loop invariant could not be proved on entry" on the outer
  invariant. The inner invariant with only the slice of tbl[i] (no earlier inodes): the same
  error, on the inner invariant. No inner invariant: "this invariant could not be proved to be
  maintained by the loop" on the outer invariant. The outer invariant copied unchanged into the
  inner loop next to forall b: nat :: b in tbl[i][..j] ==> fixed[b]: the same error, on the
  copy (with the slice one written as an iff, fixed[b] <==> b in tbl[i][..j], that one also
  fails on entry). Without the comparison loop's invariant: "a postcondition could not be
  proved on this return path", related location the ensures about ok. An untyped binder,
  exists k :: k < i && b in tbl[k], in the outer invariant: "index out of range" at tbl[k],
  the error that names the cause (k is an int, so k = -1 is allowed), plus "could not be proved
  on entry" and "... maintained by the loop" on that invariant and the postcondition error with
  related location the ensures about fixed (untyped in both invariants: "index out of range" at
  both tbl[k], on entry, and the postcondition error). Comparing bm with Owned in the code
  instead of fixed: rejected before verification, "assignment to non-ghost variable is not
  allowed in this context, because the statement is in a ghost context".
*/

// BEGIN SPEC
const NB: nat := 16

ghost predicate Owned(tbl: seq<seq<nat>>, b: nat)
{
  exists i: nat :: i < |tbl| && b in tbl[i]
}

method Pass5(tbl: seq<seq<nat>>, bm: array<bool>) returns (ok: bool, fixed: array<bool>)
  requires bm.Length == NB
  requires forall i: nat, j: nat :: i < |tbl| && j < |tbl[i]| ==> tbl[i][j] < NB
  ensures fresh(fixed) && fixed.Length == NB
  ensures forall b: nat :: b < NB ==> (fixed[b] <==> Owned(tbl, b))
  ensures ok <==> forall b: nat :: b < NB ==> (bm[b] <==> Owned(tbl, b))
// END SPEC
{
  fixed := new bool[NB](_ => false);
  for i := 0 to |tbl|
    invariant forall b: nat :: b < NB ==> (fixed[b] <==> exists k: nat :: k < i && b in tbl[k])
  {
    for j := 0 to |tbl[i]|
      invariant forall b: nat :: b < NB ==>
                  (fixed[b] <==> (exists k: nat :: k < i && b in tbl[k]) || b in tbl[i][..j])
    {
      fixed[tbl[i][j]] := true;
    }
  }
  ok := true;
  for b := 0 to NB
    invariant ok <==> forall c: nat :: c < b ==> (bm[c] <==> fixed[c])
  {
    if bm[b] != fixed[b] { ok := false; }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Owned is ghost, so the code cannot ask it; it rebuilds the bitmap by marking every block it
    meets in tbl (R1, R4), and Owned appears only in invariants. The outer invariant is R2's
    exists over the inodes already read; the inner one carries it forward as in R5.
H2. Outer: fixed[b] <==> (some inode k < i lists b), for every b < NB. Inner: the same, OR b is
    in the slice tbl[i][..j] (R3, R5). Compare loop: ok <==> bm and fixed agree on every block
    before the counter (R6); after the build loops fixed[c] is Owned(tbl, c).
H3. invariant forall b: nat :: b < NB ==> (fixed[b] <==> exists k: nat :: k < i && b in tbl[k])
    invariant forall b: nat :: b < NB ==>
                (fixed[b] <==> (exists k: nat :: k < i && b in tbl[k]) || b in tbl[i][..j])
    invariant ok <==> forall c: nat :: c < b ==> (bm[c] <==> fixed[c])
*/
