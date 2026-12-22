// E138 | Block bitmap as a set | 1-2 min | ghost function, set comprehension, modifies, old, set + and -, block bitmap, file systems
// GOAL
//   A disk has NB = 16 blocks, numbered 0 .. NB - 1. Its block bitmap bm, an array<bool> of
//   length NB, records which blocks are allocated: bm[b] is true when block b is in use. The
//   ghost function Used(s) is the bitmap's meaning, the set of allocated block numbers; ghost
//   means specs may use it and code may not. Write the bodies of MarkUsed (allocate the free
//   block b) and MarkFree (release the allocated block b). Each ensures says what the call does
//   to the set (old(e) is the value of e when the method started) and to its size, the number
//   of allocated blocks, which goes up or down by exactly one.
//   Model: ext2/ext4 keep one such bitmap per block group; here one fixed group of 16 blocks.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const NB: nat := 16

ghost function Used(bm: seq<bool>): set<nat>
  requires |bm| == NB
{
  set b: nat | b < NB && bm[b]
}
// END SPEC

/* SKELETON · MarkUsed
  1. Read the ensures through Used (R1): block c is in Used(bm[..]) exactly when c < NB and
     bm[c]. Used is ghost, so the code cannot compute or assign the set: it changes the
     bitmap, and the verifier works out what that does to the set.                       R1, R2
  2. One assignment to one entry of bm. Afterwards bm[..] is old(bm[..]) with entry b
     changed (R2), and both ensures hold with no step: the set equation member by member,
     the count because b was free before (that is what `!bm[b]` in the requires is for).  R2, R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path",
  related location the first ensures (the set equation). Writing the wrong value into bm[b]:
  the same error. Reading Used in the code: rejected before verification, "a call to a ghost
  function is allowed only in specification contexts".
*/

// BEGIN SPEC
method MarkUsed(bm: array<bool>, b: nat)
  requires bm.Length == NB && b < NB && !bm[b]
  modifies bm
  ensures Used(bm[..]) == Used(old(bm[..])) + {b}
  ensures |Used(bm[..])| == |Used(old(bm[..]))| + 1
// END SPEC
{
  bm[b] := true;
}

/* SKELETON · MarkFree
  1. The mirror image of MarkUsed: one assignment to entry b. The set loses b (R2, R3 with
     `-`), and the count goes down by one because b was allocated before (`bm[b]` in the
     requires).                                                                            R2, R3
  Checkpoints. The empty body, or the value MarkUsed writes: "a postcondition could not be
  proved on this return path", related location the first ensures.
*/

// BEGIN SPEC
method MarkFree(bm: array<bool>, b: nat)
  requires bm.Length == NB && b < NB && bm[b]
  modifies bm
  ensures Used(bm[..]) == Used(old(bm[..])) - {b}
  ensures |Used(bm[..])| == |Used(old(bm[..]))| - 1
// END SPEC
{
  bm[b] := false;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You cannot assign Used: it is ghost (R1, R2). Change the one bitmap entry that the ensures
    talks about, and let the verifier recompute the set.
H2. In MarkUsed block b goes from free to allocated, in MarkFree from allocated to free. One
    assignment each; the set equation and the count need no step (R3, as in W1 and W2).
H3. MarkUsed: bm[b] := true;    MarkFree: bm[b] := false;
*/
