// M261 | Ordered mode never exposes stale data | 15-20 min | prefix-step lemma, seq induction, {:induction false}, decreases, slice extensionality, stepping-stone assert, lemma calls at every crash point, lemma returning a witness, crash model, journaling, file systems
// GOAL
//   Crash model (as in E140): a disk d: Disk is a sequence of int blocks. Write(addr, val)
//   overwrites block addr with val. An operation is a planned sequence ws of writes; InBounds(d, ws)
//   says every write addresses a block of d, and Apply(d, ws) performs the writes in order, front to
//   back. Each write is atomic and writes reach the disk in program order, so a crash after k
//   writes (0 <= k <= |ws|) leaves exactly Crash(d, ws, k) = Apply(d, ws[..k]).
//   The model is ext4's data=ordered mode against data=writeback, reduced to one inode and one data
//   block on a 4-block disk. Block 0 is the inode's block pointer (-1 = no block, 1 = points at
//   block 1). Block 1 is the data block, which still holds a previous owner's (stale) contents.
//   Block 2 is the journal copy of block 0, and block 3 the commit flag. Giving the file the new
//   data v journals the pointer: write the journal copy, set the commit flag, write the pointer in
//   place, clear the flag. Ordered(v) writes the data block FIRST; Writeback(v) does the same
//   pointer writes with the data write LAST. Recover(d), run after a crash, replays the journal copy
//   into block 0 if the commit flag is set. NoStale(r, v): if the pointer in r is set, the data
//   block holds v, so no previous owner's data can be read through the file.
//   Prove three lemmas. CrashStep: a crash after k + 1 writes leaves the disk of a crash after k
//   writes with write k done on it. OrderedSafe: from a disk with no pointer and no commit, EVERY
//   crash point of Ordered(v) recovers to a disk satisfying NoStale. WritebackUnsafe: if the data
//   block held something other than v, return a crash point of Writeback(v) whose recovered disk
//   breaks NoStale. CrashStep carries {:induction false}, which turns off Dafny's automatic
//   induction: the induction hypothesis is known only where your proof calls CrashStep itself.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Blk = int
type Disk = seq<Blk>
datatype Write = Write(addr: nat, val: Blk)

ghost predicate InBounds(d: Disk, ws: seq<Write>) {
  forall i: nat :: i < |ws| ==> ws[i].addr < |d|
}

function Apply(d: Disk, ws: seq<Write>): Disk
  requires InBounds(d, ws)
  ensures |Apply(d, ws)| == |d|
  decreases ws
{
  if |ws| == 0 then d else Apply(d[ws[0].addr := ws[0].val], ws[1..])
}

function Crash(d: Disk, ws: seq<Write>, k: nat): Disk
  requires InBounds(d, ws) && k <= |ws|
{
  Apply(d, ws[..k])
}

// Block 0: the inode's block pointer (-1 = none, 1 = block 1). Block 1: the data block.
// Block 2: the journal copy of block 0. Block 3: the commit flag (1 = committed).
function Ordered(v: Blk): seq<Write> {
  [Write(1, v), Write(2, 1), Write(3, 1), Write(0, 1), Write(3, 0)]
}

function Writeback(v: Blk): seq<Write> {
  [Write(2, 1), Write(3, 1), Write(0, 1), Write(3, 0), Write(1, v)]
}

function Recover(d: Disk): Disk
  requires |d| == 4
{
  if d[3] == 1 then d[0 := d[2]][3 := 0] else d
}

predicate NoStale(r: Disk, v: Blk)
  requires |r| == 4
{
  r[0] == 1 ==> r[1] == v
}
// END SPEC

/* SKELETON · CrashStep
  1. Induction on k: split on k == 0. Apply peels the plan from the FRONT, while CrashStep adds a
     write at the BACK, so the step case peels the first write off both prefixes and lets the
     induction hypothesis handle the back.                                                     R1
  2. k == 0: Crash(d, ws, 1) is d with the single write ws[0] done. Crash unfolds by itself, but
     Apply on the one-write prefix ws[..1] must unfold twice: state that one-write fact as a
     stepping-stone assert about Apply itself (not about Crash).                                R3
  3. k > 0: Apply does ws[0] first, on d, giving the disk d[ws[0].addr := ws[0].val]. Peeling ws[0]
     off ws[..k + 1] leaves the first k writes of ws[1..], and peeling it off ws[..k] leaves the
     first k - 1: say both with extensionality asserts. Then call CrashStep on the new disk,
     ws[1..] and k - 1: the induction hypothesis. Its preconditions hold by themselves.     R2, R1
  4. In that call the disk argument is a new disk, not a smaller one, so Dafny's default
     termination measure (the parameters in order, d first) fails. Add a decreases clause on
     what does get smaller, on its own line after `// END SPEC` and before the body.            R1
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a postcondition
  could not be proved on this return path", related location the ensures. Steps 1-3 without
  step 4: one error, "cannot prove termination; try supplying a decreases clause", at the
  recursive call. Without the step-2 assert, or without either assert of step 3, or without the
  call: the postcondition error, at the branch that lost its step. The step-2 fact stated about
  Crash, assert Crash(d, ws, 1) == d[ws[0].addr := ws[0].val];, gives "assertion might not hold".
  Another route, if you solved M260: copy its ApplySnoc (one write added at the back with `+`,
  proved as in W1), signature and proof, above CrashStep as a helper. Then CrashStep needs no
  induction of its own: rewrite the prefix of k + 1 writes as the prefix of k writes followed by
  write k (an extensionality assert), and call the helper on those two.                W1, R2
  Checkpoint for this route: without the rewrite assert, the postcondition error.
*/

// BEGIN SPEC
lemma {:induction false} CrashStep(d: Disk, ws: seq<Write>, k: nat)
  requires InBounds(d, ws) && k < |ws|
  ensures Crash(d, ws, k + 1) == Crash(d, ws, k)[ws[k].addr := ws[k].val]
// END SPEC
  decreases k
{
  if k == 0 {
    // WHY: Apply on a one-write prefix must unfold twice; reached through Crash it unfolds once.
    assert Apply(d, ws[..1]) == d[ws[0].addr := ws[0].val];
  } else {
    assert ws[..k + 1][1..] == ws[1..][..k];
    assert ws[..k][1..] == ws[1..][..k - 1];
    CrashStep(d[ws[0].addr := ws[0].val], ws[1..], k - 1);
  }
}

/* SKELETON · OrderedSafe
  1. Crash point 0 needs nothing: Crash(d, Ordered(v), 0) is d itself, which has no pointer and no
     commit, so Recover leaves it alone and NoStale holds.                                      R4
  2. Pin down every other crash point with CrashStep: one call for each write j = 0, 1, 2, 3, 4
     of the plan, each at a literal j. The call at j gives the disk after j + 1 writes from the
     disk after j, so together they give all six disks.                                         R4
  3. Nothing else. The ordering argument is now the verifier's: the pointer reads 1 (by replay
     at points 3 and 4, in place at 4 and 5) only after write 0 has put v in the data block. It
     also splits k <= 5 into the six cases by itself: no if-chain on k is needed.               R4
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path", related
  locations the ensures and `r[1] == v` inside NoStale. Leaving out any one of the five calls:
  the same error. One call at the symbolic point, CrashStep(d, Ordered(v), k), instead of the
  five: the same error, plus "a precondition for this call could not be proved" (k may be 5,
  and CrashStep needs k < |ws|).
*/

// BEGIN SPEC
lemma OrderedSafe(d: Disk, v: Blk, k: nat)
  requires |d| == 4 && d[0] == -1 && d[3] == 0 && k <= 5
  ensures NoStale(Recover(Crash(d, Ordered(v), k)), v)
// END SPEC
{
  CrashStep(d, Ordered(v), 0);
  CrashStep(d, Ordered(v), 1);
  CrashStep(d, Ordered(v), 2);
  CrashStep(d, Ordered(v), 3);
  CrashStep(d, Ordered(v), 4);
}

/* SKELETON · WritebackUnsafe
  1. Choose the crash point and return it, k := <a literal>: the first point at which recovery
     sets the pointer while the data write (the last write of the plan) has not happened. That
     is right after the commit flag lands: recovery replays the journal copy into block 0.     R5
  2. Pin down the disk at that point with CrashStep calls, one for each write before it, as in
     OrderedSafe.                                                                               R4
  Checkpoints. The stub (k := 0, the disk before any write): "a postcondition could not be proved
  on this return path", related location `!NoStale(…)` in the ensures. The right k without the
  calls: the same error. k := 1 (only the journal copy written, no commit yet) with the calls:
  the same error.
*/

// BEGIN SPEC
lemma WritebackUnsafe(d: Disk, v: Blk) returns (k: nat)
  requires |d| == 4 && d[0] == -1 && d[3] == 0 && d[1] != v
  ensures k <= 5 && !NoStale(Recover(Crash(d, Writeback(v), k)), v)
// END SPEC
{
  k := 2;
  CrashStep(d, Writeback(v), 0);
  CrashStep(d, Writeback(v), 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CrashStep is an induction on k that peels the FIRST write off both prefixes (R1), with two
    extensionality steps (R2) and a stepping stone in the base case (R3); W1 does the same for a
    move added with `+`. OrderedSafe and WritebackUnsafe call CrashStep at fixed points (R4);
    WritebackUnsafe also picks its crash point (R5). W2 is both on the elevator.
H2. CrashStep: `decreases k`; base case: assert what Apply does with ws[..1]; step case: assert
    that ws[..k + 1][1..] and ws[..k][1..] are prefixes of ws[1..], then call CrashStep with the
    disk after ws[0], ws[1..] and k - 1. OrderedSafe: CrashStep(d, Ordered(v), j) for j = 0 .. 4.
    WritebackUnsafe: k := 2, and CrashStep for the two writes before it.
H3. CrashStep:  decreases k  then
      if k == 0 { assert Apply(d, ws[..1]) == d[ws[0].addr := ws[0].val]; }
      else { assert ws[..k + 1][1..] == ws[1..][..k];  assert ws[..k][1..] == ws[1..][..k - 1];
             CrashStep(d[ws[0].addr := ws[0].val], ws[1..], k - 1); }
    OrderedSafe:  CrashStep(d, Ordered(v), 0); … CrashStep(d, Ordered(v), 4);
    WritebackUnsafe:  k := 2; CrashStep(d, Writeback(v), 0); CrashStep(d, Writeback(v), 1);
    CrashStep by the other route (M260's ApplySnoc copied above it as a helper):
      { assert ws[..k + 1] == ws[..k] + [ws[k]];  ApplySnoc(d, ws[..k], ws[k]); }
*/
