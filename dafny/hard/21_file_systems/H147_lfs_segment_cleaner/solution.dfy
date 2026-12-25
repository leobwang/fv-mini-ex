// H147 | LFS segment cleaner | 30-60 min | loop invariants, two cursors, case-split invariant, set comprehension, set cardinality, witness, forall statement, nested seq update, milestones, log-structured file system, file systems
// GOAL
//   A log-structured file system (LFS) never overwrites a block in place: it writes the new copy
//   at the head of its log, so the old copy becomes garbage, and a cleaner must evacuate a segment
//   before the log can reuse it. The disk (a Disk, a seq of int blocks) has NSEG = 8 segments of
//   SEG = 4 blocks. Address a lies in segment Seg(a) = a / SEG at slot Slot(a) = a % SEG, and
//   Addr(s, j) = s * SEG + j is slot j of segment s. files[i][k] is the address of block k of
//   inode i: the inode map, reduced to a seq in memory (no inode-map blocks on disk);
//   IsPtr(files, i, k) says that pointer exists. Each segment carries a summary: sum[s][j] is the
//   owner (ino, off) written with slot j. A slot is live when its owner still points at it
//   (files[ino][off] == Addr(s, j)); otherwise the entry is stale, left over from an older copy.
//   SumOK(files, sum) fixes the summary's shape (NSEG rows of SEG entries, so every sum[s][j]
//   is in range) and says every pointer is on the disk and recorded as the owner of its slot.
//   LiveIn(files, s) is the set of pointers (i, k) into segment s. Write Clean: with segment t
//   free (LiveIn(files, t) == {}), copy every live block of segment s into t, packed from slot
//   0, repoint its owner and record it in t's summary; return in live the number of blocks
//   moved. Use ONE loop over the SEG slots of s's summary: no scan of the inodes and no
//   recursion (the checker cannot enforce this). The three milestones are optional lemmas.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes; R6 has no step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short SKELETON.

// BEGIN SPEC
const SEG: nat := 4    // blocks per segment
const NSEG: nat := 8   // segments; the disk has NSEG * SEG blocks
type Blk = int
type Disk = seq<Blk>
type Files = seq<seq<nat>>            // files[i][k]: the address of block k of inode i
type Summary = seq<seq<(nat, nat)>>   // sum[s][j]: the owner (ino, off) written with slot j of s

function Seg(a: nat): nat { a / SEG }               // the segment of address a
function Slot(a: nat): nat { a % SEG }              // its slot inside that segment
function Addr(s: nat, j: nat): nat { s * SEG + j }  // the address of slot j of segment s

ghost predicate IsPtr(files: Files, i: nat, k: nat) { i < |files| && k < |files[i]| }

// Every pointer is on the disk and recorded as the owner of its slot. Entries that no pointer
// claims (stale ones) are unconstrained.
ghost predicate SumOK(files: Files, sum: Summary) {
  |sum| == NSEG
  && (forall s: nat :: s < NSEG ==> |sum[s]| == SEG)
  && (forall i: nat, k: nat :: IsPtr(files, i, k) ==>
        files[i][k] < NSEG * SEG && sum[Seg(files[i][k])][Slot(files[i][k])] == (i, k))
}

// The live blocks of segment s, as the pointers (i, k) that land in s.
ghost function LiveIn(files: Files, s: nat): set<(nat, nat)> {
  set i: nat, k: nat | i < |files| && k < |files[i]| && Seg(files[i][k]) == s :: (i, k)
}
// END SPEC

// MILESTONE (optional: change or delete)
// A free segment has no pointer into it: LiveIn(files, t) == {} as a fact about every pointer.
/* SKELETON · NoneIn (milestone)
  1. A forall statement over the pointers (i, k) with IsPtr(files, i, k), ensuring
     Seg(files[i][k]) != t.                                                                    R1
  2. In its body, suppose the opposite (if Seg(files[i][k]) == t) and point at the witness:
     assert that (i, k) is in LiveIn(files, t). The requires says that set is empty, so this
     case is impossible.                                                                        R1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty
  body: "a postcondition could not be proved on this return path" at the body's `{` (related
  location: the ensures). The forall statement without the witness assert: "possible
  violation of postcondition of forall statement", at its ensures. The witness assert
  without the if around it: "assertion might not hold" on the assert (it is false when
  Seg(files[i][k]) != t).
*/
lemma NoneIn(files: Files, t: nat)
  requires LiveIn(files, t) == {}
  ensures forall i: nat, k: nat :: IsPtr(files, i, k) ==> Seg(files[i][k]) != t
{
  forall i: nat, k: nat | IsPtr(files, i, k) ensures Seg(files[i][k]) != t {
    if Seg(files[i][k]) == t {
      assert (i, k) in LiveIn(files, t);
    }
  }
}

// MILESTONE (optional: change or delete; CountStep and CountAll use Done)
// Done(files, s, j): the pointers into segment s at a slot below j, the ones a scan of slots
// 0 .. j - 1 has handled. LiveAt(files, sum, s, j): slot j of segment s is live.
ghost function Done(files: Files, s: nat, j: nat): set<(nat, nat)> {
  set i: nat, k: nat | i < |files| && k < |files[i]| && Seg(files[i][k]) == s && Slot(files[i][k]) < j
    :: (i, k)
}

ghost predicate LiveAt(files: Files, sum: Summary, s: nat, j: nat)
  requires |sum| == NSEG && (forall x: nat :: x < NSEG ==> |sum[x]| == SEG) && s < NSEG && j < SEG
{
  IsPtr(files, sum[s][j].0, sum[s][j].1) && files[sum[s][j].0][sum[s][j].1] == Addr(s, j)
}

/* SKELETON · CountStep (milestone)
  Scanning slot j adds to Done exactly the pointers whose slot is j. SumOK says each of them is
  the owner sum[s][j], so there is one when the slot is live and none when it is not.
  1. Split on LiveAt(files, sum, s, j).
  2. Live: assert that Done at j + 1 is Done at j plus {sum[s][j]}. The size then grows by one
     with no further step: sum[s][j] is at slot j, so it is not in Done at j.                  R2
  3. Not live: assert that Done at j + 1 equals Done at j.                                      R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the body's `{` (related location: the ensures). Without the assert of step 2: the same
  error, at the `if LiveAt(...) {` branch. Without the assert of step 3: the same error, at
  `} else {`.
*/
lemma CountStep(files: Files, sum: Summary, s: nat, j: nat)
  requires SumOK(files, sum) && s < NSEG && j < SEG
  ensures |Done(files, s, j + 1)| == |Done(files, s, j)| + (if LiveAt(files, sum, s, j) then 1 else 0)
{
  if LiveAt(files, sum, s, j) {
    assert Done(files, s, j + 1) == Done(files, s, j) + {sum[s][j]};
  } else {
    assert Done(files, s, j + 1) == Done(files, s, j);
  }
}

// MILESTONE (optional: change or delete)
// After the last slot, Done is every pointer into s.
/* SKELETON · CountAll (milestone)
  1. Every slot is below SEG, so Done(files, s, SEG) and LiveIn(files, s) have the same
     members. Assert that the two sets are equal; their sizes are then equal with no step.      R3
  Checkpoints. The empty body: "a postcondition could not be proved on this return path" at
  the body's `{` (related location: the ensures).
*/
lemma CountAll(files: Files, s: nat)
  ensures |Done(files, s, SEG)| == |LiveIn(files, s)|
{
  assert Done(files, s, SEG) == LiveIn(files, s);
}

/* SKELETON · Clean
  1. Start from the inputs (files2, disk2, sum2 := files, disk, sum) with the write cursor
     live := 0, the next free slot of t. Call NoneIn on t: no pointer lands in t yet.           R1
  2. One loop over s's summary, j the read cursor: for j := 0 to SEG.                          R4
  3. Invariants, by role:
       the write cursor never passes the read cursor, so slot live of t exists            R4
       the shapes stay: files2 has the rows and row lengths of files; disk2 the length of disk
       the summary stays correct: SumOK of files2 and sum2
       relocation, a case split per pointer (i, k) of files: if it pointed into s at a slot
         already scanned, it now points into t, below live; otherwise it is unchanged       R5
       every pointer still reads, through files2 and disk2, what it read through files and disk
       disk2 agrees with disk outside segment t
       live counts the pointers handled so far, in the terms of the milestones          R2, W1
  4. In the body, call CountStep at j first. Then read the owner, var (ino, off) := sum[s][j];
     and test liveness in code against the input map files (files2 verifies too): bound checks
     on ino and off, then the address check. When live: copy disk2 at Addr(s, j) to
     Addr(t, live); repoint files2[ino][off] to that address (a nested update whose new value
     is a call: the row first, in a typed local); record (ino, off) at slot live of sum2[t]
     (one line is fine here: the new value is a pair of typed locals, not a call); then
     live := live + 1. A stale slot changes nothing.                                         R6
  5. After the loop, CountAll turns the count invariant at j = SEG into live == |LiveIn(files, s)|.
     The other postconditions are the invariants at j = SEG; LiveIn(files2, s) == {} needs no
     witness, it follows from the relocation invariant by itself.                               R3
  No step is needed to use SumOK's pointer clause (from a pointer into slot j to
  sum[s][j] == (i, k)): the verifier applies it by itself, in CountStep and in the loop.
  Milestones: NoneIn, CountStep, CountAll.
  Checkpoints, each on a copy of the finished method. The empty body: "a postcondition could
  not be proved on this return path" plus "out-parameter … might be uninitialized". Without the
  NoneIn call: "this invariant could not be proved to be maintained by the loop" on the SumOK
  invariant (related location: the pointer clause of SumOK; the new address might already be
  taken). Without the CountStep call: the same error on the count invariant. Without the
  CountAll call: the postcondition error, related location `ensures live == |LiveIn(files, s)|`.
  Without the cursor invariant: "index out of range" at the disk2 and sum2 updates. Without the
  shape invariant of files2: "index out of range" inside the relocation and contents
  invariants. Without the relocation invariant, or with only "it points into t" (no "below
  live"): the postcondition error on the relocation ensures, and "not maintained" on the SumOK
  invariant. Without the contents, the frame or the count invariant: the postcondition error,
  related location the matching ensures. Without the SumOK invariant: the postcondition error
  on SumOK(files2, sum2), and "index out of range" at the sum2 update. Forgetting
  live := live + 1: "not maintained" on the relocation invariant. The
  count stated as live == |LiveIn(files, s)| instead: "could not be proved on entry" and "not
  maintained" on it. The liveness test without its bound checks: "index out of range" at the
  test. The test written with LiveAt: rejected before verification ("assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context").
*/

// BEGIN SPEC
method Clean(files: Files, disk: Disk, sum: Summary, s: nat, t: nat)
    returns (files2: Files, disk2: Disk, sum2: Summary, live: nat)
  requires SumOK(files, sum) && |disk| == NSEG * SEG
  requires s < NSEG && t < NSEG && s != t
  requires LiveIn(files, t) == {}
  ensures |files2| == |files| && forall i: nat :: i < |files| ==> |files2[i]| == |files[i]|
  ensures |disk2| == |disk|
  ensures SumOK(files2, sum2)
  ensures forall i: nat, k: nat :: IsPtr(files, i, k) ==> disk2[files2[i][k]] == disk[files[i][k]]
  ensures forall i: nat, k: nat :: IsPtr(files, i, k) ==>
            if Seg(files[i][k]) == s then Seg(files2[i][k]) == t && Slot(files2[i][k]) < live
            else files2[i][k] == files[i][k]
  ensures forall a: nat :: a < |disk| && Seg(a) != t ==> disk2[a] == disk[a]
  ensures live == |LiveIn(files, s)|
  ensures LiveIn(files2, s) == {}
// END SPEC
{
  files2, disk2, sum2 := files, disk, sum;
  live := 0;
  NoneIn(files, t);
  for j := 0 to SEG
    invariant live <= j
    invariant |files2| == |files| && forall i: nat :: i < |files| ==> |files2[i]| == |files[i]|
    invariant |disk2| == |disk|
    invariant SumOK(files2, sum2)
    invariant forall i: nat, k: nat :: IsPtr(files, i, k) ==>
      if Seg(files[i][k]) == s && Slot(files[i][k]) < j
      then Seg(files2[i][k]) == t && Slot(files2[i][k]) < live
      else files2[i][k] == files[i][k]
    invariant forall i: nat, k: nat :: IsPtr(files, i, k) ==> disk2[files2[i][k]] == disk[files[i][k]]
    invariant forall a: nat :: a < |disk| && Seg(a) != t ==> disk2[a] == disk[a]
    invariant live == |Done(files, s, j)|
  {
    CountStep(files, sum, s, j);
    var (ino, off) := sum[s][j];
    if ino < |files| && off < |files[ino]| && files[ino][off] == Addr(s, j) {
      disk2 := disk2[Addr(t, live) := disk2[Addr(s, j)]];
      // WHY: a typed row. files2[ino := files2[ino][off := Addr(t, live)]] in one line is a
      // type error ("got seq<int>"): with a call as the new value, Dafny types the inner
      // update as seq<int>.
      var row: seq<nat> := files2[ino][off := Addr(t, live)];
      files2 := files2[ino := row];
      sum2 := sum2[t := sum2[t][live := (ino, off)]];
      live := live + 1;
    }
  }
  CountAll(files, s);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is in the loop invariants, one per postcondition plus the cursor bound (R4), with
    the relocation invariant as a per-pointer case split (R5). Three facts about sets need
    help: a free t has no pointer (R1, NoneIn), scanning one slot adds one pointer or none
    (R2/R3, CountStep), and Done at SEG is LiveIn (R3, CountAll). W1 is a count kept the
    same way; W2 a case-split invariant across nested updates.
H2. Invariants: live <= j; the shapes; SumOK(files2, sum2); relocation; contents; disk2 equal
    to disk outside t; live == |Done(files, s, j)|. NoneIn before the loop, CountStep first in
    the body, CountAll after it. In the body, the address is Addr(t, live), and files2 is
    updated through a typed row, since the new value is a call (R6, Traps).
H3. The relocation and contents invariants:
      invariant forall i: nat, k: nat :: IsPtr(files, i, k) ==>
        if Seg(files[i][k]) == s && Slot(files[i][k]) < j
        then Seg(files2[i][k]) == t && Slot(files2[i][k]) < live
        else files2[i][k] == files[i][k]
      invariant forall i: nat, k: nat :: IsPtr(files, i, k) ==> disk2[files2[i][k]] == disk[files[i][k]]
    The live case of the body:
      disk2 := disk2[Addr(t, live) := disk2[Addr(s, j)]];
      var row: seq<nat> := files2[ino][off := Addr(t, live)];
      files2 := files2[ino := row];
      sum2 := sum2[t := sum2[t][live := (ino, off)]];
      live := live + 1;
    The milestones' key lines: assert (i, k) in LiveIn(files, t);
      assert Done(files, s, j + 1) == Done(files, s, j) + {sum[s][j]};
      assert Done(files, s, SEG) == LiveIn(files, s);
*/
