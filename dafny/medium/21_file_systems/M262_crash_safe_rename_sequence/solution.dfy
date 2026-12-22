// M262 | Crash-safe rename | 15-20 min | seq induction, {:induction false}, decreases, concatenation and prefix identities, {:fuel} on a helper lemma, crash point split, intent journal, crash model, file systems
// GOAL
//   A disk d: Disk is a sequence of blocks, and a block is a Blk. Block JRNL = 0 is the journal:
//   NoIntent, or one rename intent Intent(src, dst, ino). Every other block is a directory block
//   with one slot: Free, or Entry(ino), a name for inode number ino (an Ino, a nat). A write
//   Write(addr, val) overwrites block addr with val. InBounds(d, ws) says every write of the plan
//   ws addresses a block of d, and Apply(d, ws) performs the writes front to back. Crash model:
//   each write is atomic and writes reach the disk in program order, so a crash after k writes
//   (0 <= k <= |ws|) leaves exactly Crash(d, ws, k) = Apply(d, ws[..k]).
//   RenameOp(src, dst) moves the entry in slot src to slot dst. CanRename(d, o) says it can run
//   (two different directory blocks, src holds an entry, dst is free), and Rename(d, o) is the
//   disk after it, done at once. ValidOps(d, ops) says each op of ops can run in its turn, and
//   Renames(d, ops) runs them all. The two slots are in different blocks, so one atomic write
//   cannot move the entry. On disk a rename takes the 4 writes of RenamePlan(d, o): the intent
//   into the journal, the entry into dst, Free into src, NoIntent into the journal. Plan(d, ops)
//   is the plans of ops back to back. Recover(d), run at mount after a crash, redoes a journaled
//   intent (the entry into dst, Free into src, the journal cleared) and otherwise returns d.
//   (1) Prove ApplyConcat: applying p + q is applying p, then q.
//   (2) Prove CrashSafe: a crash after any k <= 4 * |ops| writes of Plan(d, ops), then Recover,
//   gives Renames of the first (k + 3) / 4 ops (and that prefix of ops is valid, the first
//   ensures). So the intent write is each rename's commit point (k = 1 already counts the first
//   rename), and no half-done rename is ever visible.
//   Both lemmas carry {:induction false}, which turns off Dafny's automatic induction: the
//   induction hypothesis is known only where your proof calls the lemma itself.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
datatype Blk = Free | Entry(ino: Ino) | NoIntent | Intent(src: nat, dst: nat, ino: Ino)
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

const JRNL: nat := 0

datatype RenameOp = RenameOp(src: nat, dst: nat)

ghost predicate CanRename(d: Disk, o: RenameOp) {
  0 < o.src < |d| && 0 < o.dst < |d| && o.src != o.dst && d[o.src].Entry? && d[o.dst].Free?
}

function Rename(d: Disk, o: RenameOp): Disk
  requires CanRename(d, o)
{
  d[o.dst := d[o.src]][o.src := Free]
}

ghost predicate ValidOps(d: Disk, ops: seq<RenameOp>)
  decreases |ops|
{
  |ops| == 0 || (CanRename(d, ops[0]) && ValidOps(Rename(d, ops[0]), ops[1..]))
}

function Renames(d: Disk, ops: seq<RenameOp>): Disk
  requires ValidOps(d, ops)
  decreases |ops|
{
  if |ops| == 0 then d else Renames(Rename(d, ops[0]), ops[1..])
}

function RenamePlan(d: Disk, o: RenameOp): seq<Write>
  requires CanRename(d, o)
  ensures InBounds(d, RenamePlan(d, o))
{
  [Write(JRNL, Intent(o.src, o.dst, d[o.src].ino)), Write(o.dst, d[o.src]),
   Write(o.src, Free), Write(JRNL, NoIntent)]
}

function Plan(d: Disk, ops: seq<RenameOp>): seq<Write>
  requires ValidOps(d, ops)
  ensures |Plan(d, ops)| == 4 * |ops|
  ensures InBounds(d, Plan(d, ops))
  decreases |ops|
{
  if |ops| == 0 then [] else RenamePlan(d, ops[0]) + Plan(Rename(d, ops[0]), ops[1..])
}

function Recover(d: Disk): Disk
{
  if |d| > JRNL && d[JRNL].Intent? && d[JRNL].src < |d| && d[JRNL].dst < |d| then
    d[d[JRNL].dst := Entry(d[JRNL].ino)][d[JRNL].src := Free][JRNL := NoIntent]
  else d
}
// END SPEC

/* SKELETON · ApplyConcat
  1. Induction on p, the plan Apply peels from the front: split on |p| == 0.                 R2
  2. |p| == 0: Apply(d, p) is d, but the verifier does not see that p + q is q (p is a
     variable, not the literal []). Assert it.                                               R2
  3. |p| > 0: Apply(d, p + q) unfolds by itself to the disk after the first write, with the
     rest (p + q)[1..]. That is p[1..] + q, the same writes but different text to the
     verifier: assert that the two are equal. Then call ApplyConcat on the disk after the
     first write, p[1..] and q: the induction hypothesis.                                R2, R1
  4. The disk argument of that call is a new disk, not a smaller one, so Dafny's default
     termination measure (the parameters in order, d first) fails. Add a decreases clause on
     the plan, on its own line after `// END SPEC` and before the body, as Apply has.         R1
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a
  postcondition could not be proved on this return path", related location the second
  ensures. Without the step-2 assert: that error at the `if`. Without the step-3 assert, or
  without the call: that error at the `else`. Without step 4: "cannot prove termination; try
  supplying a decreases clause", at the recursive call.
*/

// BEGIN SPEC
lemma {:induction false} ApplyConcat(d: Disk, p: seq<Write>, q: seq<Write>)
  requires InBounds(d, p) && InBounds(d, q)
  ensures InBounds(d, p + q)
  ensures Apply(d, p + q) == Apply(Apply(d, p), q)
// END SPEC
  decreases p
{
  if |p| == 0 {
    assert p + q == q;
  } else {
    assert (p + q)[1..] == p[1..] + q;
    ApplyConcat(d[p[0].addr := p[0].val], p[1..], q);
  }
}

// One rename on its own: after its first write (or later), Recover gives the renamed disk.
lemma {:fuel Apply, 5} RenameSteps(d: Disk, o: RenameOp, k: nat)
  requires CanRename(d, o) && d[JRNL] == NoIntent && 1 <= k <= 4
  ensures Recover(Crash(d, RenamePlan(d, o), k)) == Rename(d, o)
  ensures Apply(d, RenamePlan(d, o)) == Rename(d, o)
{
}

/* SKELETON · CrashSafe
  1. First write a helper lemma of your own, above CrashSafe: the crash table of ONE rename.
     For an op o with CanRename(d, o), an empty journal (d[JRNL] == NoIntent) and 1 <= k <= 4,
     it ensures two facts, in one lemma: Recover after the first k writes of RenamePlan(d, o)
     gives Rename(d, o), and Apply of the whole plan gives Rename(d, o). Apply has to unfold
     through four writes, more than the verifier does by itself: put {:fuel Apply, 5} on the
     helper (5, one more than the guide's Ride needs, measured), and its body can stay empty.
     The attribute cannot go on CrashSafe, whose header is frozen.                          R4
  2. Induction on ops. k == 0 needs no step: no write reached the disk and no rename counts.
     For k > 0, give names to the first op, its plan (RenamePlan on d) and the plan of the
     other ops (Plan, from the disk after the first rename). Plan(d, ops) unfolds by itself to
     the first plan followed by the second. Split on whether k is at most 4.                R3
  3. k <= 4, the crash came inside the first rename: the first k writes of p1 + rest are the
     first k writes of p1. Assert that, then call the helper at k.                       R3, W1
  4. k > 4, the first rename finished: the first k writes of p1 + rest are p1 followed by the
     first k - 4 writes of rest. Assert that. Call ApplyConcat on that split, the helper at 4
     (Apply of all of p1 is Rename(d, o)), and CrashSafe on Rename(d, o), ops[1..] and k - 4:
     the induction hypothesis.                                                       R3, R2, W2
  5. The hypothesis talks about ops[1..][..(k - 1) / 4], the goal about ops[..(k + 3) / 4].
     Assert that the goal's prefix is [o] + the hypothesis's prefix, so that Renames and
     ValidOps unfold one op. The division arithmetic needs no step.                      R5, W2
  6. The recursive call's first argument is a new disk: add a decreases clause on the op
     sequence, on its own line after `// END SPEC`, as in ApplyConcat.                        R1
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path" twice,
  related locations the two ensures. Without the helper call or the slice assert of step 3:
  that error at the `if k <= 4`, for the second ensures. Without the slice assert, the
  ApplyConcat call or the helper call of step 4: that error at the `else`, for the second
  ensures; without the CrashSafe call or the step-5 assert: at the `else`, for both ensures.
  ApplyConcat called on all of rest where the crash prefix rest[..k - 4] is meant: the same as
  leaving that call out. Without step 6: "cannot prove termination; try supplying a decreases
  clause", at the recursive call. The helper without its attribute: the same postcondition
  error for both of its ensures; with {:fuel Apply, 4}: for its first ensures. With the first
  ensures alone: for that ensures, and also at the `else` of CrashSafe, for its second ensures
  (step 4 uses the whole-plan fact). Asserting the helper's first fact inside CrashSafe instead
  of calling it: "assertion might not hold".
*/

// BEGIN SPEC
lemma {:induction false} CrashSafe(d: Disk, ops: seq<RenameOp>, k: nat)
  requires |d| > JRNL && d[JRNL] == NoIntent && ValidOps(d, ops) && k <= 4 * |ops|
  ensures ValidOps(d, ops[..(k + 3) / 4])
  ensures Recover(Crash(d, Plan(d, ops), k)) == Renames(d, ops[..(k + 3) / 4])
// END SPEC
  decreases |ops|
{
  if k > 0 {
    var o := ops[0];
    var p1 := RenamePlan(d, o);
    var rest := Plan(Rename(d, o), ops[1..]);
    if k <= 4 {
      assert (p1 + rest)[..k] == p1[..k];
      RenameSteps(d, o, k);
    } else {
      // WHY: the first rename finished; the crash hit the plan of the others.
      assert (p1 + rest)[..k] == p1 + rest[..k - 4];
      ApplyConcat(d, p1, rest[..k - 4]);
      RenameSteps(d, o, 4);
      CrashSafe(Rename(d, o), ops[1..], k - 4);
      assert ops[..(k + 3) / 4] == [o] + ops[1..][..(k - 1) / 4];
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ApplyConcat is an induction from the front, like Apply: two sequence identities (R2) and a
    decreases clause (R1). CrashSafe splits the crash point k against the first rename's 4
    writes (R3): inside it (W1) or after it (W2). The 4 writes of one rename go into a helper
    lemma with {:fuel} (R4); the op prefix needs R5.
H2. ApplyConcat: assert p + q == q in the base case; otherwise assert
    (p + q)[1..] == p[1..] + q and recurse on the disk after p[0]. Helper: a lemma with
    {:fuel Apply, 5}, requires CanRename(d, o) && d[JRNL] == NoIntent && 1 <= k <= 4, the two
    ensures of SKELETON step 1, and an empty body. CrashSafe: if k > 0, let p1 be the first
    op's plan and rest the others' plan: k <= 4 cuts p1 + rest at k; k > 4 cuts it after p1,
    then ApplyConcat, the helper at 4, CrashSafe at (Rename(d, o), ops[1..], k - 4) and the
    op-prefix assert.
H3. ApplyConcat: decreases p, then if |p| == 0 { assert p + q == q; } else {
      assert (p + q)[1..] == p[1..] + q; ApplyConcat(d[p[0].addr := p[0].val], p[1..], q); }
    lemma {:fuel Apply, 5} RenameSteps(d: Disk, o: RenameOp, k: nat)
      requires CanRename(d, o) && d[JRNL] == NoIntent && 1 <= k <= 4
      ensures Recover(Crash(d, RenamePlan(d, o), k)) == Rename(d, o)
      ensures Apply(d, RenamePlan(d, o)) == Rename(d, o)
    { }
    CrashSafe: decreases |ops|, then if k > 0 { var o := ops[0]; var p1 := RenamePlan(d, o);
      var rest := Plan(Rename(d, o), ops[1..]);
      if k <= 4 { assert (p1 + rest)[..k] == p1[..k]; RenameSteps(d, o, k); }
      else { assert (p1 + rest)[..k] == p1 + rest[..k - 4]; ApplyConcat(d, p1, rest[..k - 4]);
        RenameSteps(d, o, 4); CrashSafe(Rename(d, o), ops[1..], k - 4);
        assert ops[..(k + 3) / 4] == [o] + ops[1..][..(k - 1) / 4]; } }
*/
