// M259 | Physical journal replay is idempotent | 15-20 min | induction from the back, bridge lemma between recursion orders, slice identities, decreases, forall statement, sequence extensionality, existential witness, crash model, file systems
// GOAL
//   A disk d: Disk is a sequence of blocks; block a (0 <= a < |d|) holds the int d[a]. A write
//   Write(addr, val) overwrites block addr with val. InBounds(d, ws) says every write of the plan
//   ws addresses a block of d. Apply(d, ws) performs the writes front to back. Crash model: each
//   write is atomic and writes reach the disk in program order, so a crash after k writes
//   (0 <= k <= |ws|) leaves exactly Crash(d, ws, k) = Apply(d, ws[..k]). A physical journal (as in
//   ext4's jbd2) logs whole blocks with their absolute new contents; recovery replays the logged
//   writes ws onto their home blocks. LastWrite(ws, a, dflt) is the value of the LAST write to
//   block a in ws, or dflt if ws never writes a; it reads ws from the end. LastWriteFront, already
//   proved, peels the FIRST write off LastWrite instead. Prove, in order: ApplyAt (block a after
//   Apply(d, ws) holds LastWrite(ws, a, d[a])); LastWriteAbsorb (taking the last write to a over
//   all of ws, starting from the value LastWrite(ws[..k], a, x) that the prefix ws[..k] left,
//   gives the same as starting from x); ReplayAfterCrash: if recovery crashes after k writes of
//   its replay and then replays ws again from the start, the disk is the one a single clean
//   replay gives, Apply(Crash(d, ws, k), ws) == Apply(d, ws). Finally LogicalNotIdempotent: a
//   LOGICAL record Incr(addr) (add 1 to block addr) replayed twice gives a different disk than
//   replayed once. The two induction lemmas carry {:induction false}, which turns off Dafny's
//   automatic induction: without it, Dafny would supply some induction hypotheses itself and
//   some of the recursive calls you write would not be needed.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below with a hole has a SKELETON: the order in which those entries are used.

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

function LastWrite(ws: seq<Write>, a: nat, dflt: Blk): Blk
{
  if |ws| == 0 then dflt
  else if ws[|ws| - 1].addr == a then ws[|ws| - 1].val
  else LastWrite(ws[..|ws| - 1], a, dflt)
}

// Already proved: LastWrite with the first write peeled off. The bridge between Apply, which
// peels ws from the front, and LastWrite, which peels it from the back.
lemma LastWriteFront(ws: seq<Write>, a: nat, x: Blk)
  requires |ws| > 0
  ensures LastWrite(ws, a, x) == LastWrite(ws[1..], a, if ws[0].addr == a then ws[0].val else x)
{
  if |ws| > 1 {
    assert ws[..|ws| - 1][1..] == ws[1..][..|ws| - 2];
    LastWriteFront(ws[..|ws| - 1], a, x);
  }
}
// END SPEC

/* SKELETON · ApplyAt
  1. Induction from the front, the way Apply peels the plan: split on |ws| > 0. The base case
     (no writes: both sides are d[a]) needs no step.                                          R2
  2. |ws| > 0: Apply(d, ws) unfolds by itself to Apply of the disk after the first write, with
     ws[1..]. Call ApplyAt on that disk, ws[1..] and a: the induction hypothesis gives
     LastWrite(ws[1..], a, <block a after the first write>).                                  R2
  3. The goal's right side LastWrite(ws, a, d[a]) peels from the back, so it does not match
     the hypothesis. A call of LastWriteFront at (ws, a, d[a]) rewrites it into the hypothesis's
     form: block a after the first write is exactly `if ws[0].addr == a then … else d[a]`.    W1
  4. The disk argument of the recursive call is a new disk, not a smaller one, so the default
     termination measure (d first) fails. Add a decreases clause on the plan, on its own line
     after `// END SPEC` and before the body, as Apply has.                                   R2
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a
  postcondition could not be proved on this return path", related location the ensures.
  Without the LastWriteFront call, or without the recursive call: the same error, at the
  `if`. Without step 4: "cannot prove termination; try supplying a decreases clause", at the
  recursive call.
*/

// BEGIN SPEC
lemma {:induction false} ApplyAt(d: Disk, ws: seq<Write>, a: nat)
  requires InBounds(d, ws) && a < |d|
  ensures Apply(d, ws)[a] == LastWrite(ws, a, d[a])
// END SPEC
  decreases ws
{
  if |ws| > 0 {
    LastWriteFront(ws, a, d[a]);
    ApplyAt(d[ws[0].addr := ws[0].val], ws[1..], a);
  }
}

/* SKELETON · LastWriteAbsorb
  1. Induction from the back, because LastWrite reads ws from its end; let n = |ws| - 1. If
     ws is empty (then k == 0 and both sides are x) or its last write is to block a (both
     sides are that write's value), no step.                                                  R1
  2. Otherwise the outer LastWrite on both sides drops the last write. Split on k.            W2
  3. k <= n: the crash prefix ws[..k] is also a prefix of ws[..n]. Call LastWriteAbsorb on
     ws[..n] with the same k, and assert that ws[..n][..k] is ws[..k].                    W2, R3
  4. k == |ws| (the crash came after every write): assert that ws[..k] is ws, so the inner
     LastWrite drops the last write too. Call LastWriteAbsorb on ws[..n] with n for k, and
     assert that ws[..n][..n] is ws[..n].                                                     R3
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Leaving out any one assert or call of step 3: the same error,
  at the `if` of the k <= n case; of step 4: the same error, at its `else`.
*/

// BEGIN SPEC
lemma {:induction false} LastWriteAbsorb(ws: seq<Write>, k: nat, a: nat, x: Blk)
  requires k <= |ws|
  ensures LastWrite(ws, a, LastWrite(ws[..k], a, x)) == LastWrite(ws, a, x)
// END SPEC
{
  if |ws| > 0 && ws[|ws| - 1].addr != a {
    var n := |ws| - 1;
    if k <= n {
      assert ws[..n][..k] == ws[..k];
      LastWriteAbsorb(ws[..n], k, a, x);
    } else {
      // WHY: k == |ws|: the crash came after the last write, so the prefix is all of ws.
      assert ws[..k] == ws;
      assert ws[..n][..n] == ws[..n];
      LastWriteAbsorb(ws[..n], n, a, x);
    }
  }
}

/* SKELETON · ReplayAfterCrash
  1. Both sides have length |d| (Apply keeps the length), so they are equal when they agree at
     every block. Prove that with a forall statement over a: nat with a < |d|, whose ensures
     is "the two disks agree at block a". The equality of the sequences then follows by
     itself.                                                                                  R4
  2. In its body, four lemma calls at a. ApplyAt three times: for the second replay (the
     crashed disk Crash(d, ws, k) with ws), for the crashed disk itself (Crash unfolds by
     itself to Apply(d, ws[..k])), and for the clean replay (d with ws). Then LastWriteAbsorb
     at (ws, k, a, d[a]), which links the three LastWrite values.                             R4
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Leaving out any one of the four calls (or calling ApplyAt
  on all of ws where the crash prefix ws[..k] is meant): "possible violation of postcondition
  of forall statement", at the forall's ensures.
*/

// BEGIN SPEC
lemma ReplayAfterCrash(d: Disk, ws: seq<Write>, k: nat)
  requires InBounds(d, ws) && k <= |ws|
  ensures Apply(Crash(d, ws, k), ws) == Apply(d, ws)
// END SPEC
{
  forall a: nat | a < |d|
    ensures Apply(Crash(d, ws, k), ws)[a] == Apply(d, ws)[a]
  {
    ApplyAt(Crash(d, ws, k), ws, a);
    ApplyAt(d, ws[..k], a);
    ApplyAt(d, ws, a);
    LastWriteAbsorb(ws, k, a, d[a]);
  }
}

// BEGIN SPEC
datatype Rec = Incr(addr: nat)

ghost predicate InBoundsL(d: Disk, log: seq<Rec>) {
  forall i: nat :: i < |log| ==> log[i].addr < |d|
}

function ApplyL(d: Disk, log: seq<Rec>): Disk
  requires InBoundsL(d, log)
  ensures |ApplyL(d, log)| == |d|
  decreases log
{
  if |log| == 0 then d else ApplyL(d[log[0].addr := d[log[0].addr] + 1], log[1..])
}

ghost predicate DoubleReplayDiffers(d: Disk, log: seq<Rec>) {
  InBoundsL(d, log) && ApplyL(ApplyL(d, log), log) != ApplyL(d, log)
}
// END SPEC

/* SKELETON · LogicalNotIdempotent
  1. The verifier never invents a witness. Pick a small disk and log, and assert
     DoubleReplayDiffers at them: a one-block disk whose block is 0 and a log with one Incr
     of that block (one replay gives 1, a second gives 2). ApplyL peels the front, so the
     verifier computes it on literal sequences by itself.                                     R5
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures.
*/

// BEGIN SPEC
lemma LogicalNotIdempotent()
  ensures exists d: Disk, log: seq<Rec> :: DoubleReplayDiffers(d, log)
// END SPEC
{
  assert DoubleReplayDiffers([0], [Incr(0)]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ApplyAt is an induction from the front, like Apply, with a decreases clause (R2) and the
    given LastWriteFront as the bridge between the two orders (W1). LastWriteAbsorb is an
    induction from the back, because LastWrite reads ws from its end (R1, W2); its prefixes of
    prefixes need equality asserts (R3). ReplayAfterCrash works block by block (R4).
    LogicalNotIdempotent needs a witness (R5).
H2. ApplyAt: if |ws| > 0, call LastWriteFront(ws, a, d[a]) and ApplyAt on the disk after the
    first write with ws[1..]. LastWriteAbsorb: if the last write is not to a, recurse on
    ws[..|ws| - 1] with k, or with |ws| - 1 when k == |ws|. ReplayAfterCrash: a forall over
    a: nat | a < |d| with four lemma calls.
H3. ApplyAt: decreases ws, then if |ws| > 0 { LastWriteFront(ws, a, d[a]);
      ApplyAt(d[ws[0].addr := ws[0].val], ws[1..], a); }
    LastWriteAbsorb: if |ws| > 0 && ws[|ws| - 1].addr != a { var n := |ws| - 1;
      if k <= n { assert ws[..n][..k] == ws[..k]; LastWriteAbsorb(ws[..n], k, a, x); }
      else { assert ws[..k] == ws; assert ws[..n][..n] == ws[..n];
             LastWriteAbsorb(ws[..n], n, a, x); } }
    ReplayAfterCrash: forall a: nat | a < |d|
      ensures Apply(Crash(d, ws, k), ws)[a] == Apply(d, ws)[a]
      { ApplyAt(Crash(d, ws, k), ws, a); ApplyAt(d, ws[..k], a); ApplyAt(d, ws, a);
        LastWriteAbsorb(ws, k, a, d[a]); }
    LogicalNotIdempotent: assert DoubleReplayDiffers([0], [Incr(0)]);
*/
