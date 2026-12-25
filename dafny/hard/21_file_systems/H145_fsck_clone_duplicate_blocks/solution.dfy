// H145 | fsck: clone multiply-claimed blocks | 45-75 min | nested loops, invariant predicate, scan order, method as proof boundary, datatype state, datatype update, set as a record, exists predicate, pool cursor, front recursion on a suffix, pairwise distinct, nested seq update, milestones, fsck, file systems
// GOAL
//   e2fsck passes 1B-1D: blocks claimed twice. The inode table is tbl: seq<seq<nat>>, where
//   tbl[i] is inode i's list of block pointers, and the disk is data: seq<int>, where data[b] is
//   the contents of block b. Every pointer is below |data|. Two pointers may name the same block
//   (a crash or a bug left it multiply claimed). pool is a list of distinct free blocks, each
//   below |data|, that no pointer names, at least Pointers(tbl) of them (Pointers(tbl) is the
//   number of pointers).
//   The pointers are scanned in order, inode by inode and front to back within an inode:
//   Before(i1, k1, i, k) says (i1, k1) comes before (i, k). ClaimedBefore(tbl, x, i, k) says some
//   pointer before (i, k) names block x. Here the FIRST pointer to a block keeps it. Every later
//   pointer to that block is moved to an unused pool block, after the block's contents are
//   copied there. Write CloneDups. It returns the new table tbl2 and the new disk data2, with:
//     the same shape; every pointer reads its old contents; no two pointers share a block;
//     a first claimant is unchanged; a changed pointer names a pool block; no block outside
//     the pool is written.
//   Pointers and ClaimedBefore are ghost: specs, invariants and asserts may use them, code may
//   not.
//   Model: one block group; contents are ints; the disk is a value (a seq), not an array; the
//   first claimant keeps the block, and cloning goes pointer by pointer (e2fsck itself clones
//   inode by inode and lets the last remaining sharer keep the original); no bitmap update
//   (that is pass 5, M256) and no report of which inodes shared a block.
//
// GUIDE
//   Entries R1–R6 and W1, each an experiment (toggle its step, see the error it fixes; R5 has no
//   step, only probes: uncomment one, see what the verifier knows).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CloneDups
  The milestones after CloneDups's body split the work by loop level. CheckBlock handles one
  pointer. ScanInode handles one inode (the inner loop) and calls CheckBlock. CloneDups loops
  over the inodes and calls ScanInode. A caller sees only the contract of the method it calls,
  so each proof stays small. Keep that split: all of it in one method runs out of resources.  R2
  1. The scan state is a Scan: the table so far, the disk so far, the set seen of blocks
     already claimed, and the pool cursor p (pool[..p] is used up). It starts as
     Scan(tbl, data, {}, 0).
  2. Inv(tbl, data, pool, s, i, k) says "the scan is right up to position (i, k)". One predicate
     serves both loops: the outer invariant is Inv at (i, 0), the inner one is Inv at (i, k).
     The end of a row, (i, |tbl[i]|), and the start of the next, (i + 1, 0), cover the same
     pointers, so the row change needs no step.                                               R1
     Its conjuncts, by role (each one is needed):
       a. CloneDups's first four requires, restated so that the methods below know them;
       b. the row bound i <= |tbl| (so that tbl[i..] is defined);
       c. the cursor bound s.p <= |pool|, and the pool budget. It counts what is LEFT,
          because Pointers recurses on the front:
            s.p + Pointers(<the rows from i on>) <= |pool| + k                                R4
          Neither the row step nor CloneDups's loop entry (Pointers(tbl[0..]) against the
          requires' Pointers(tbl)) needs an assert;
       d. shapes: |s.tbl2|, the length of each row of s.tbl2, and |s.data2|;
       e. what seen records: x is in s.seen exactly when x is claimed before (i, k) or is a
          used pool block (in pool[..s.p])                                                    R3
       f. every pointer before (i, k) is below |data| and reads its old contents;
       g. the pointers before (i, k) are pairwise distinct                                    R6
       h. every changed pointer, anywhere in the table, names a block claimed before it. This
          is the spec's "not claimed before ==> unchanged" turned around, so that the exists
          inside ClaimedBefore is on the positive side: the proof is then fast and stable
          (see the checkpoints). It has a second job: with e it shows that pointer (i, k) is
          still unchanged when b is not in s.seen (were it changed, h would make b claimed
          before (i, k), and e would put b in s.seen). CheckBlock's claim branch needs that,
          so Inv needs no extra "pointers not yet scanned are unchanged" conjunct;
       i. every changed pointer, anywhere in the table, names a used pool block;
       j. every block outside the pool holds its old contents.
  3. CheckBlock at (i, k): let b = tbl[i][k]. If b is in s.seen, it is already claimed, so
     clone it: take c = pool[s.p], copy the contents of b into c, point (i, k) at c, add c to
     seen and advance the cursor (one new Scan; R5 for the table). Otherwise claim b: add it to
     seen and change nothing else (a datatype update, s.(seen := …)).                    R5, R3
  4. ScanInode: s' := s, then for k := 0 to |tbl[i]| with the invariant Inv at (i, k); the
     body is one CheckBlock call.                                                       R1, R2
  5. CloneDups: start the Scan (step 1), then for i := 0 to |tbl| with the invariant Inv at
     (i, 0); the body is one ScanInode call. Return the table and the disk of the Scan.  R1, R2
  Checkpoints (try them on a copy with tools/check-file <copy>). CheckBlock's body pasted into
  ScanInode's loop: "Verification out of resource (ScanInode)". h in the spec's form,
  !ClaimedBefore(…) ==> s.tbl2[i1][k1] == tbl[i1][k1], next to the true but unneeded bound
  (i < |tbl| ==> k <= |tbl[i]|): "Verification out of resource (CheckBlock)"; with h turned
  around, the same Inv verifies. Without e, or a clone that does not copy (s.data2 unchanged) or
  does not advance the cursor: "a postcondition could not be proved on this return path" in
  CheckBlock, at ensures Inv(…, s', i, k + 1). Without f (or g): the same error in CloneDups,
  related location the contents ensures (or the pairwise ensures). Without b: "lower bound out
  of range" at tbl[i..] in Inv. Without the cursor bound: "upper bound below lower bound or
  above length of sequence" at pool[..s.p] in Inv. Without the budget: "index out of range" at
  pool[s.p] in CheckBlock. Testing if ClaimedBefore(tbl, b, i, k) in CheckBlock: rejected before
  verification, "assignment to non-ghost variable is not allowed in this context, because the
  statement is in a ghost context".
  Layout: ./check fails on a warning, so a proof with "9 verified, 0 errors" can still be TODO.
  A forall whose body starts on the :: line, runs on below it, and ends a line with ==> gives
  "Warning: unusual indentation in left-hand operand of ==> … do you perhaps need
  parentheses?" and "Compilation failed because warnings were found and --allow-warnings is
  false". Put ==> at the start of its own line, start the body on a new line after ::, or
  put the left side in parentheses.
*/

// BEGIN SPEC
// (i1, k1) comes before (i, k) in the scan order: inode by inode, front to back within one.
predicate Before(i1: nat, k1: nat, i: nat, k: nat)
{
  i1 < i || (i1 == i && k1 < k)
}

// Some pointer before (i, k) names block x.
ghost predicate ClaimedBefore(tbl: seq<seq<nat>>, x: nat, i: nat, k: nat)
{
  exists i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| && Before(i1, k1, i, k) && tbl[i1][k1] == x
}

// The number of block pointers in tbl.
ghost function Pointers(tbl: seq<seq<nat>>): nat
{
  if |tbl| == 0 then 0 else |tbl[0]| + Pointers(tbl[1..])
}

method CloneDups(tbl: seq<seq<nat>>, data: seq<int>, pool: seq<nat>)
  returns (tbl2: seq<seq<nat>>, data2: seq<int>)
  requires forall i: nat, k: nat :: i < |tbl| && k < |tbl[i]| ==> tbl[i][k] < |data|
  requires forall q: nat :: q < |pool| ==> pool[q] < |data|
  requires forall q: nat, r: nat :: q < r < |pool| ==> pool[q] != pool[r]
  requires forall q: nat, i: nat, k: nat :: q < |pool| && i < |tbl| && k < |tbl[i]| ==> pool[q] != tbl[i][k]
  requires Pointers(tbl) <= |pool|
  ensures |data2| == |data|
  ensures |tbl2| == |tbl| && forall i: nat :: i < |tbl| ==> |tbl2[i]| == |tbl[i]|
  ensures forall i: nat, k: nat :: i < |tbl| && k < |tbl[i]| ==>
            tbl2[i][k] < |data| && data2[tbl2[i][k]] == data[tbl[i][k]]
  ensures forall i1: nat, k1: nat, i2: nat, k2: nat ::
            i1 < |tbl| && k1 < |tbl[i1]| && i2 < |tbl| && k2 < |tbl[i2]| && Before(i1, k1, i2, k2)
            ==> tbl2[i1][k1] != tbl2[i2][k2]
  ensures forall i: nat, k: nat :: i < |tbl| && k < |tbl[i]| && !ClaimedBefore(tbl, tbl[i][k], i, k)
            ==> tbl2[i][k] == tbl[i][k]
  ensures forall i: nat, k: nat :: i < |tbl| && k < |tbl[i]| && tbl2[i][k] != tbl[i][k]
            ==> tbl2[i][k] in pool
  ensures forall b: nat :: b < |data| && b !in pool ==> data2[b] == data[b]
// END SPEC
{
  var s := Scan(tbl, data, {}, 0);
  for i := 0 to |tbl|
    invariant Inv(tbl, data, pool, s, i, 0)
  {
    s := ScanInode(tbl, data, pool, s, i);
  }
  tbl2, data2 := s.tbl2, s.data2;
}

// MILESTONE (optional: change or delete; Inv, ScanInode and CheckBlock use Scan)
// The state of the scan: the table and the disk so far, the set of blocks claimed so far, and
// the pool cursor (pool[..p] is used up). Inv says the scan is right up to position (i, k):
// the outer loop keeps Inv at (i, 0), the inner loop Inv at (i, k). Its conjuncts' roles are in
// the SKELETON, step 2.
datatype Scan = Scan(tbl2: seq<seq<nat>>, data2: seq<int>, seen: set<nat>, p: nat)

ghost predicate Inv(tbl: seq<seq<nat>>, data: seq<int>, pool: seq<nat>, s: Scan, i: nat, k: nat)
{
  // a. the requires
  && (forall i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| ==> tbl[i1][k1] < |data|)
  && (forall q: nat :: q < |pool| ==> pool[q] < |data|)
  && (forall q: nat, r: nat :: q < r < |pool| ==> pool[q] != pool[r])
  && (forall q: nat, i1: nat, k1: nat :: q < |pool| && i1 < |tbl| && k1 < |tbl[i1]| ==> pool[q] != tbl[i1][k1])
  // b. the row bound (tbl[i..] below needs it)
  && i <= |tbl|
  // c. the cursor bound, and the pool budget: what is left
  && s.p <= |pool| && s.p + Pointers(tbl[i..]) <= |pool| + k
  // d. shapes
  && |s.tbl2| == |tbl| && (forall i1: nat :: i1 < |tbl| ==> |s.tbl2[i1]| == |tbl[i1]|)
  && |s.data2| == |data|
  // e. seen = the blocks claimed so far + the used pool blocks
  && (forall x: nat :: x in s.seen <==> ClaimedBefore(tbl, x, i, k) || x in pool[..s.p])
  // f. contents of the pointers done so far
  && (forall i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| && Before(i1, k1, i, k) ==>
        s.tbl2[i1][k1] < |data| && s.data2[s.tbl2[i1][k1]] == data[tbl[i1][k1]])
  // g. the pointers done so far are pairwise distinct
  && (forall i1: nat, k1: nat, i2: nat, k2: nat ::
        i1 < |tbl| && k1 < |tbl[i1]| && i2 < |tbl| && k2 < |tbl[i2]| &&
        Before(i1, k1, i2, k2) && Before(i2, k2, i, k)
        ==> s.tbl2[i1][k1] != s.tbl2[i2][k2])
  // h. a changed pointer was claimed before (WHY: the spec's "not claimed before ==> unchanged"
  //    turned around, so that the exists is on the positive side)
  && (forall i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| && s.tbl2[i1][k1] != tbl[i1][k1]
        ==> ClaimedBefore(tbl, tbl[i1][k1], i1, k1))
  // i. a changed pointer names a used pool block
  && (forall i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| && s.tbl2[i1][k1] != tbl[i1][k1]
        ==> s.tbl2[i1][k1] in pool[..s.p])
  // j. no collateral writes
  && (forall b: nat :: b < |data| && b !in pool ==> s.data2[b] == data[b])
}

// MILESTONE (optional: change or delete)
// One inode: check each of its pointers in turn. From "right up to (i, 0)" to "right up to
// (i + 1, 0)".
method ScanInode(tbl: seq<seq<nat>>, data: seq<int>, pool: seq<nat>, s: Scan, i: nat) returns (s': Scan)
  requires i < |tbl| && Inv(tbl, data, pool, s, i, 0)
  ensures Inv(tbl, data, pool, s', i + 1, 0)
{
  s' := s;
  for k := 0 to |tbl[i]|
    invariant Inv(tbl, data, pool, s', i, k)
  {
    s' := CheckBlock(tbl, data, pool, s', i, k);
  }
}

// MILESTONE (optional: change or delete)
// One pointer, (i, k): claim its block, or clone it if it is already claimed. From "right up to
// (i, k)" to "right up to (i, k + 1)".
method CheckBlock(tbl: seq<seq<nat>>, data: seq<int>, pool: seq<nat>, s: Scan, i: nat, k: nat)
  returns (s': Scan)
  requires i < |tbl| && k < |tbl[i]| && Inv(tbl, data, pool, s, i, k)
  ensures Inv(tbl, data, pool, s', i, k + 1)
{
  var b := tbl[i][k];
  if b in s.seen {
    // WHY: b is claimed. pool[s.p] is in no list and not yet used (Inv's budget gives s.p < |pool|),
    // so writing it changes no block that a pointer done so far reads.
    var c := pool[s.p];
    s' := Scan(s.tbl2[i := s.tbl2[i][k := c]], s.data2[c := s.data2[b]], s.seen + {c}, s.p + 1);
  } else {
    s' := s.(seen := s.seen + {b});
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three small methods instead of one big one (R2): CheckBlock does one pointer, ScanInode
    loops over one inode's pointers, CloneDups loops over the inodes. One predicate Inv(…, i, k)
    is the invariant of both loops (R1). The code is short; the work is Inv. seen records the
    claimed blocks AND the used pool blocks (R3, W1); the budget counts what is left (R4).
H2. Inv, by role: the requires; i <= |tbl|; s.p <= |pool| and the budget on tbl[i..]; the
    shapes; x in s.seen <==> claimed before (i, k) or in pool[..s.p]. For the pointers before
    (i, k), that is with Before(i1, k1, i, k): old contents, and pairwise distinct (R6). For
    every pointer: changed ==> its old block was ClaimedBefore it, and changed ==> it is in
    pool[..s.p]. Blocks outside the pool unchanged. CheckBlock clones with a new Scan (R5), or
    claims with s.(seen := s.seen + {b}).
H3. Inv's key lines (the others restate the requires, shapes and ensures with Before(…, i, k)):
      s.p <= |pool| && s.p + Pointers(tbl[i..]) <= |pool| + k
      forall x: nat :: x in s.seen <==> ClaimedBefore(tbl, x, i, k) || x in pool[..s.p]
      forall i1: nat, k1: nat :: i1 < |tbl| && k1 < |tbl[i1]| && s.tbl2[i1][k1] != tbl[i1][k1]
        ==> ClaimedBefore(tbl, tbl[i1][k1], i1, k1)
    CheckBlock:
      var b := tbl[i][k];
      if b in s.seen {
        var c := pool[s.p];
        s' := Scan(s.tbl2[i := s.tbl2[i][k := c]], s.data2[c := s.data2[b]], s.seen + {c}, s.p + 1);
      } else { s' := s.(seen := s.seen + {b}); }
*/
