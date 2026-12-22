// M260 | Two-block journaled transaction | 15-20 min | seq extensionality, decreases, ghost loop, per-phase invariants, exists witness, crash model, journaling, file systems
// GOAL
//   Crash model: a disk d: Disk is a sequence of int blocks. Write(addr, val) overwrites block
//   addr with val; InBounds(d, ws) says every write of the plan ws addresses a block of d; and
//   Apply(d, ws) performs the writes front to back. Each write is atomic and writes land in
//   program order, so a crash after k writes (0 <= k <= |ws|) leaves Crash(d, ws, k) =
//   Apply(d, ws[..k]). A physical journal (ext4's jbd2, reduced to one transaction) updates
//   two blocks A and B on a 5-block disk: blocks 0 and 1 hold A and B (their home copies),
//   blocks 2 and 3 their journal copies, block 4 the commit flag (1 = committed). TX(a, b)
//   writes both journal copies, sets the flag, writes both homes, then clears the flag.
//   Recover(r) copies the journal copies home and clears the flag when the flag is 1, and
//   returns r unchanged otherwise. Home(r, x, y) says blocks 0 and 1 of r hold x and y;
//   AllOrNothing(r, d, a, b) says they hold the old pair (d[0], d[1]) or the new pair (a, b).
//   Prove ApplySnoc: one write added at the back of a plan is one update after the rest. Then
//   AtomicDurable: from a disk whose flag is clear, every crash point of TX recovers to
//   AllOrNothing: to the old pair before k = 3 (the commit write has not landed, so the
//   transaction is invisible) and to the new pair from k = 3 on (it is durable). Then
//   NoJournalBreaks: Direct(a, b), which writes the two homes in place with no journal and no
//   recovery, has a crash point that is neither pair. ApplySnoc carries {:induction false},
//   which turns off Dafny's automatic induction: the recursive call is yours to write.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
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

// Blocks: 0 = A (home), 1 = B (home), 2 = A (journal), 3 = B (journal), 4 = commit flag.
function TX(a: Blk, b: Blk): seq<Write>
{
  [Write(2, a), Write(3, b), Write(4, 1), Write(0, a), Write(1, b), Write(4, 0)]
}

function Recover(r: Disk): Disk
  requires |r| == 5
{
  if r[4] == 1 then r[0 := r[2]][1 := r[3]][4 := 0] else r
}

ghost predicate Home(r: Disk, x: Blk, y: Blk)
{
  |r| >= 2 && r[0] == x && r[1] == y
}

ghost predicate AllOrNothing(r: Disk, d: Disk, a: Blk, b: Blk)
  requires |d| >= 2
{
  Home(r, d[0], d[1]) || Home(r, a, b)
}

function Direct(a: Blk, b: Blk): seq<Write>
{
  [Write(0, a), Write(1, b)]
}
// END SPEC

/* SKELETON · ApplySnoc
  1. Induction on ws, the plan that Apply peels from the front: split on |ws| > 0. The base
     case (ws empty, so the plan is the one write w) needs no step.                         R1
  2. |ws| > 0: Apply(d, ws + [w]) unfolds by itself to Apply of the disk after ws[0], on the
     tail (ws + [w])[1..]. The verifier does not see that this tail is ws[1..] followed by w:
     say so with an extensionality assert. Then call ApplySnoc on the disk after ws[0], the
     rest of ws and w: the induction hypothesis.                                            R1
  3. That call's first argument is a new disk, not a smaller one, so Dafny's default
     termination measure fails. Add a decreases clause on the plan, on its own line after
     `// END SPEC` and before the body, as Apply has.                                       R2
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a
  postcondition could not be proved on this return path", related location the ensures.
  Steps 1-3 without the assert: the same error, at the `if`. Steps 1-2 without step 3:
  "cannot prove termination; try supplying a decreases clause" at the recursive call.
*/

// BEGIN SPEC
lemma {:induction false} ApplySnoc(d: Disk, ws: seq<Write>, w: Write)
  requires InBounds(d, ws) && w.addr < |d|
  ensures Apply(d, ws + [w]) == Apply(d, ws)[w.addr := w.val]
// END SPEC
  decreases ws
{
  if |ws| > 0 {
    assert (ws + [w])[1..] == ws[1..] + [w];
    ApplySnoc(d[ws[0].addr := ws[0].val], ws[1..], w);
  }
}

/* SKELETON · AtomicDurable
  1. Name the plan, t := TX(a, b), and keep a variable cur for the disk at the current crash
     point, starting at d. One loop over the crash points: for k := 0 to 6. A lemma's body
     is ghost, so a loop is allowed there; like any loop it needs invariants.               R4
  2. Invariants, in three groups:
       cur is the disk at crash point k:   cur == Crash(…, k)                               R4
       one per block, saying what it holds at crash point k. Each block is written by known
       writes of the plan (block 2 by write 0, block 3 by write 1, block 4 by writes 2 and
       5, block 0 by write 3, block 1 by write 4): before such a write it holds its old
       value, after it the written one.   cur[i] == (if <k is past the write> then … else …)
       Nothing depends on the old contents of blocks 2 and 3, so `k >= … ==> …` is enough
       for those two.                                                                       R5
       the crash points already passed are fine: the old-pair ensures and the new-pair
       ensures, each with j < k added to its range. AllOrNothing follows from those two
       with no invariant of its own.                                                        R4
  3. In the body, advance one write: cur becomes cur with t[k] applied. To keep the first
     invariant, show that the crash at k + 1 is the crash at k plus that write: rewrite
     t[..k + 1] as t[..k] + [t[k]] and call ApplySnoc on t[..k] and t[k]. The verifier checks
     Recover at the point k being passed by itself, from the block invariants.              R3
  4. After the loop (k = 6), the passed points cover k < 6 and the block invariants at k = 6
     cover the last one, so all three ensures hold with no step.                        R4, R5
  Checkpoints. Without the ApplySnoc call, or without the rewrite of t[..k + 1]: "this
  invariant could not be proved to be maintained by the loop" on cur == Crash(…). Without
  the invariant for block 2 (or block 3): that error on the new-pair invariant only
  (Recover reads the journal copies only once the flag is set). Without the one for block
  4: that error on both passed-points invariants. Without the old-pair (or the new-pair)
  invariant: "a postcondition could not be proved on this return path", at the `for`, twice:
  related locations AllOrNothing's ensures and that pair's. Without cur == Crash(…): "index
  out of range" on every block invariant (the loop forgets that cur has 5 blocks).
*/

// BEGIN SPEC
lemma AtomicDurable(d: Disk, a: Blk, b: Blk)
  requires |d| == 5 && d[4] == 0
  ensures forall k: nat :: k <= 6 ==> AllOrNothing(Recover(Crash(d, TX(a, b), k)), d, a, b)
  ensures forall k: nat :: k < 3 ==> Home(Recover(Crash(d, TX(a, b), k)), d[0], d[1])
  ensures forall k: nat :: 3 <= k <= 6 ==> Home(Recover(Crash(d, TX(a, b), k)), a, b)
// END SPEC
{
  var t := TX(a, b);
  var cur := d;
  for k := 0 to 6
    invariant cur == Crash(d, t, k)
    invariant cur[0] == (if k >= 4 then a else d[0])
    invariant cur[1] == (if k >= 5 then b else d[1])
    invariant k >= 1 ==> cur[2] == a
    invariant k >= 2 ==> cur[3] == b
    invariant cur[4] == (if 3 <= k < 6 then 1 else 0)
    invariant forall j: nat :: j < k && j < 3 ==> Home(Recover(Crash(d, t, j)), d[0], d[1])
    invariant forall j: nat :: 3 <= j < k ==> Home(Recover(Crash(d, t, j)), a, b)
  {
    ApplySnoc(d, t[..k], t[k]);
    assert t[..k + 1] == t[..k] + [t[k]];
    cur := cur[t[k].addr := t[k].val];
  }
}

/* SKELETON · NoJournalBreaks
  1. The crash point to use is k = 1: block 0 already holds a, block 1 still holds d[1].
     Name the plan, p := Direct(a, b).
  2. Get the disk at k = 1 as one write after the disk at k = 0, which is d: the ApplySnoc
     call and the prefix assert of AtomicDurable's loop body, at k = 0.                     R3
  3. The verifier never invents a witness for an exists goal: assert the negation of
     AllOrNothing at Crash(…, 1), and the exists follows.                                   R6
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Steps 1-2 without step 3: the same error. Step 3 without
  step 2: "assertion might not hold" on the assert of step 3.
*/

// BEGIN SPEC
lemma NoJournalBreaks(d: Disk, a: Blk, b: Blk)
  requires |d| == 5 && a != d[0] && b != d[1]
  ensures exists k: nat :: k <= 2 && !AllOrNothing(Crash(d, Direct(a, b), k), d, a, b)
// END SPEC
{
  var p := Direct(a, b);
  ApplySnoc(d, p[..0], p[0]);
  assert p[..1] == p[..0] + [p[0]];
  assert !AllOrNothing(Crash(d, p, 1), d, a, b);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ApplySnoc is an induction on the plan whose tail needs an extensionality step (R1) and a
    termination measure (R2). AtomicDurable is one ghost loop over the crash points (R4) whose
    invariants track every block (R5); each pass is one ApplySnoc step (R3). W1 combines the
    three on another object. NoJournalBreaks is one ApplySnoc step and a witness (R3, R6).
H2. ApplySnoc: if |ws| > 0, assert what (ws + [w])[1..] is, then call ApplySnoc on the disk
    after ws[0] and ws[1..]; decreases ws after `// END SPEC`. AtomicDurable: invariants
    cur == Crash(d, t, k), one per block (if-then-else on k, or k >= i ==> …), and the two
    single-pair ensures over j < k. Body: ApplySnoc on t[..k] and t[k], the prefix rewrite,
    then update cur.
    NoJournalBreaks: that body at k = 0, then assert the witness at k = 1.
H3. ApplySnoc:  decreases ws  then
      if |ws| > 0 { assert (ws + [w])[1..] == ws[1..] + [w];
                    ApplySnoc(d[ws[0].addr := ws[0].val], ws[1..], w); }
    AtomicDurable:  invariant cur[0] == (if k >= 4 then a else d[0])
      invariant cur[1] == (if k >= 5 then b else d[1])
      invariant k >= 1 ==> cur[2] == a      invariant k >= 2 ==> cur[3] == b
      invariant cur[4] == (if 3 <= k < 6 then 1 else 0)
      invariant forall j: nat :: j < k && j < 3 ==> Home(Recover(Crash(d, t, j)), d[0], d[1])
      invariant forall j: nat :: 3 <= j < k ==> Home(Recover(Crash(d, t, j)), a, b)
      body: ApplySnoc(d, t[..k], t[k]); assert t[..k + 1] == t[..k] + [t[k]];
            cur := cur[t[k].addr := t[k].val];
    NoJournalBreaks:  ApplySnoc(d, p[..0], p[0]); assert p[..1] == p[..0] + [p[0]];
      assert !AllOrNothing(Crash(d, p, 1), d, a, b);
*/
