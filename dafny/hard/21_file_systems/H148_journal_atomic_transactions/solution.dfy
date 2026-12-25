// H148 | Journaled transactions are atomic and durable | 2 h | induction from the back, accumulator generalization, prefix of a concatenation, forall statement, sequence extensionality, case split on an existential, mentioning a term, crash model, journaling, milestones, file systems
// GOAL
//   Crash model: a disk d: Disk is a sequence of blocks. Write(addr, val) overwrites block addr
//   with val; InBounds(d, ws) says every write of the plan ws addresses a block of d; Apply(d, ws)
//   performs the writes front to back. Each write is atomic and writes land in program order, so
//   a crash after k writes (0 <= k <= |ws|) leaves Crash(d, ws, k) = Apply(d, ws[..k]).
//   A physical block journal (ext4's jbd2, reduced: no checksums, no wrap-around, no revoke
//   records, one commit block per transaction). Blocks 0 .. H-1 are the HOME region, Home(d) =
//   d[..H], with H = 4 (no step of the proof uses the value: the solution also verifies with H
//   left without one); blocks H .. |d|-1 are the JOURNAL, all JEmpty at the start. A block is
//   Data(v), a journal record JRec(home, v) ("home block `home` gets Data(v)"), a commit mark
//   JCommit, or JEmpty. A transaction tx is a seq of writes with HomeWrites(tx): addresses below
//   H, Data values. TxPlan(tx, p) writes tx's records at blocks p, p+1, ... (Records), then
//   JCommit at p + |tx|, then tx itself to the home blocks (the CHECKPOINT). LogSize(txs) is the
//   number of journal blocks txs use (|tx| + 1 each), and Plan(txs) runs the transactions in
//   order, each one's records at the journal tail H + LogSize(the earlier ones). Recover(d) reads
//   the journal from block H (Parse): records collect in cur until a JCommit closes the group; any
//   other block (JEmpty, or a Data block), a record whose home is not below H, or the end of the
//   disk ends the log, and a group not closed by then is dropped. It then replays every closed
//   group, in order, onto the disk (Flatten concatenates the groups). Commits(ws) counts the
//   JCommit writes in ws.
//   Prove Atomic: at every crash point k of Plan(txs), with m = Commits(Plan(txs)[..k]) the commit
//   marks that reached the disk, recovery leaves the home region holding the first m transactions
//   applied in order, and nothing of the rest: Apply(Home(d0), Flatten(txs[..m])). That is
//   atomicity (a transaction is all or nothing) and durability (once its commit mark is on disk it
//   survives every later crash). Given after the spec, already proved: three lemmas about Apply,
//   four about Commits (CommitsTx and CommitsPlan count the commit marks of a plan prefix),
//   RecoverHome (recovery's replay over a partly checkpointed home region; it calls the milestone
//   ReplayAbsorbs, so keep that statement), and three definitions the milestones use. The other
//   milestones are optional. Atomic and the recursive milestones carry {:induction false}, which
//   turns off Dafny's automatic induction, so their only induction hypothesis is your recursive
//   call.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Blk = Data(v: int) | JRec(home: nat, v: int) | JCommit | JEmpty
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

// Home blocks are 0 .. H-1; the journal starts at block H.
const H: nat := 4

function Home(d: Disk): Disk
  requires H <= |d|
{
  d[..H]
}

ghost predicate HomeWrites(tx: seq<Write>) {
  forall i: nat :: i < |tx| ==> tx[i].addr < H && tx[i].val.Data?
}

ghost predicate AllHomeWrites(txs: seq<seq<Write>>) {
  forall t: nat :: t < |txs| ==> HomeWrites(txs[t])
}

// The journal record of write i of tx goes to block p + i.
function Records(tx: seq<Write>, p: nat): seq<Write>
  requires HomeWrites(tx)
{
  seq(|tx|, i requires 0 <= i < |tx| => Write(p + i, JRec(tx[i].addr, tx[i].val.v)))
}

// Records, then the commit mark, then the checkpoint (tx itself, to the home blocks).
function TxPlan(tx: seq<Write>, p: nat): seq<Write>
  requires HomeWrites(tx)
{
  Records(tx, p) + [Write(p + |tx|, JCommit)] + tx
}

function LogSize(txs: seq<seq<Write>>): nat
{
  if |txs| == 0 then 0 else LogSize(txs[..|txs| - 1]) + |txs[|txs| - 1]| + 1
}

function Plan(txs: seq<seq<Write>>): seq<Write>
  requires AllHomeWrites(txs)
{
  if |txs| == 0 then []
  else Plan(txs[..|txs| - 1]) + TxPlan(txs[|txs| - 1], H + LogSize(txs[..|txs| - 1]))
}

function Flatten(txs: seq<seq<Write>>): seq<Write>
  ensures AllHomeWrites(txs) ==> HomeWrites(Flatten(txs))
{
  if |txs| == 0 then [] else Flatten(txs[..|txs| - 1]) + txs[|txs| - 1]
}

function Commits(ws: seq<Write>): nat
{
  if |ws| == 0 then 0 else Commits(ws[..|ws| - 1]) + (if ws[|ws| - 1].val.JCommit? then 1 else 0)
}

// The closed groups of the journal from block pos on; cur is the group being read.
function Parse(d: Disk, pos: nat, cur: seq<Write>): seq<seq<Write>>
  requires HomeWrites(cur)
  ensures AllHomeWrites(Parse(d, pos, cur))
  decreases |d| - pos
{
  if pos >= |d| then []
  else match d[pos]
    case JRec(a, v) => if a < H then Parse(d, pos + 1, cur + [Write(a, Data(v))]) else []
    case JCommit => [cur] + Parse(d, pos + 1, [])
    case _ => []
}

function Recover(d: Disk): Disk
  requires H <= |d|
{
  Apply(d, Flatten(Parse(d, H, [])))
}
// END SPEC

// GIVEN (complete): Apply over a concatenation is Apply of the first part, then of the second.
lemma {:induction false} ApplyAppend(d: Disk, a: seq<Write>, b: seq<Write>)
  requires InBounds(d, a + b)
  ensures InBounds(d, a) && InBounds(Apply(d, a), b)
  ensures Apply(d, a + b) == Apply(Apply(d, a), b)
  decreases a
{
  assert forall i: nat :: i < |a| ==> a[i] == (a + b)[i];
  assert forall i: nat :: i < |b| ==> b[i] == (a + b)[|a| + i];
  if |a| > 0 {
    assert (a + b)[1..] == a[1..] + b;
    ApplyAppend(d[a[0].addr := a[0].val], a[1..], b);
  } else {
    assert a + b == b;
  }
}

// GIVEN (complete): home writes act on the home region alone and leave the journal unchanged.
lemma {:induction false} HomeApply(d: Disk, ws: seq<Write>)
  requires H <= |d| && HomeWrites(ws)
  ensures InBounds(d, ws) && InBounds(Home(d), ws)
  ensures Home(Apply(d, ws)) == Apply(Home(d), ws)
  ensures forall i: nat :: H <= i < |d| ==> Apply(d, ws)[i] == d[i]
  decreases ws
{
  if |ws| > 0 {
    var d' := d[ws[0].addr := ws[0].val];
    assert Home(d') == Home(d)[ws[0].addr := ws[0].val];
    HomeApply(d', ws[1..]);
  }
}

// GIVEN (complete): writes to the consecutive blocks p, p+1, ... put their values there.
lemma {:induction false} ApplyConsecutive(e: Disk, ws: seq<Write>, p: nat)
  requires p + |ws| <= |e| && forall i: nat :: i < |ws| ==> ws[i].addr == p + i
  ensures InBounds(e, ws)
  ensures forall i: nat :: i < |e| ==> Apply(e, ws)[i] == if p <= i < p + |ws| then ws[i - p].val else e[i]
  decreases ws
{
  if |ws| > 0 {
    ApplyConsecutive(e[p := ws[0].val], ws[1..], p + 1);
  }
}

// GIVEN (complete): Commits over a concatenation adds up.
lemma {:induction false} CommitsAppend(a: seq<Write>, b: seq<Write>)
  ensures Commits(a + b) == Commits(a) + Commits(b)
  decreases |b|
{
  if |b| > 0 {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    CommitsAppend(a, b[..|b| - 1]);
  } else {
    assert a + b == a;
  }
}

// GIVEN (complete): a plan with no commit write counts 0.
lemma {:induction false} NoCommits(ws: seq<Write>)
  requires forall i: nat :: i < |ws| ==> !ws[i].val.JCommit?
  ensures Commits(ws) == 0
  decreases |ws|
{
  if |ws| > 0 {
    NoCommits(ws[..|ws| - 1]);
  }
}

// GIVEN (complete): the first r writes of one transaction's plan hold its commit mark iff
// r > |tx|.
lemma CommitsTx(tx: seq<Write>, p: nat, r: nat)
  requires HomeWrites(tx) && r <= |TxPlan(tx, p)|
  ensures Commits(TxPlan(tx, p)[..r]) == if r > |tx| then 1 else 0
{
  var T := TxPlan(tx, p);
  if r <= |tx| {
    NoCommits(T[..r]);
  } else {
    var c := r - |tx| - 1;
    assert T[..r] == T[..|tx|] + [T[|tx|]] + tx[..c];
    NoCommits(T[..|tx|]);
    NoCommits(tx[..c]);
    CommitsAppend(T[..|tx|] + [T[|tx|]], tx[..c]);
  }
}

// GIVEN (complete): the whole plan of I holds |I| commit marks.
lemma {:induction false} CommitsPlan(I: seq<seq<Write>>)
  requires AllHomeWrites(I)
  ensures Commits(Plan(I)) == |I|
  decreases |I|
{
  if |I| > 0 {
    var I' := I[..|I| - 1];
    var T := TxPlan(I[|I| - 1], H + LogSize(I'));
    CommitsPlan(I');
    CommitsAppend(Plan(I'), T);
    CommitsTx(I[|I| - 1], H + LogSize(I'), |T|);
    assert T[..|T|] == T;
  }
}

// GIVEN (complete): if the journal of f parses to D and home already holds h after the first
// c writes of Flatten(D), recovery's full replay leaves h after all of them (ReplayAbsorbs).
lemma RecoverHome(f: Disk, h: Disk, D: seq<seq<Write>>, c: nat)
  requires H <= |f| && |h| == H && AllHomeWrites(D) && Parse(f, H, []) == D
  requires c <= |Flatten(D)| && Home(f) == Apply(h, Flatten(D)[..c])
  ensures Home(Recover(f)) == Apply(h, Flatten(D))
{
  HomeApply(f, Flatten(D));
  ReplayAbsorbs(h, Flatten(D), c);
}

// GIVEN definitions that the milestones use (you may change them).
// RecBlks(tx): the blocks tx's records leave in the journal. Log(txs): the journal blocks of the
// transactions txs, each one's records followed by its commit mark.
function RecBlks(tx: seq<Write>): seq<Blk>
  requires HomeWrites(tx)
{
  seq(|tx|, i requires 0 <= i < |tx| => JRec(tx[i].addr, tx[i].val.v))
}

function Log(txs: seq<seq<Write>>): seq<Blk>
  requires AllHomeWrites(txs)
  ensures |Log(txs)| == LogSize(txs)
{
  if |txs| == 0 then [] else Log(txs[..|txs| - 1]) + RecBlks(txs[|txs| - 1]) + [JCommit]
}

// JournalIs(e, img): the journal of e holds img from block H on, and JEmpty after it.
ghost predicate JournalIs(e: Disk, img: seq<Blk>) {
  H + |img| <= |e| &&
  forall i: nat :: H <= i < |e| ==> e[i] == if i < H + |img| then img[i - H] else JEmpty
}

/* SKELETON · Atomic
  The proof follows Plan: induction from the back on txs. A crash point lies either in the plan
  of all but the last transaction (the induction hypothesis) or inside the last transaction's
  own writes (milestone CrashInLast). Prove the milestones (after the body) in order. The
  helpers marked "of your own" go after END SPEC too (./check accepts your own declarations
  outside the spec regions); give the recursive ones {:induction false} and decreases, as the
  milestones have. The given CommitsTx, CommitsPlan and RecoverHome do the commit counting and
  the final replay step. Write I for txs without its last transaction, tx for that last one, p
  for the journal tail H + LogSize(I) and T for TxPlan(tx, p).
  1. ReplayAbsorbs (milestone): a crash during the checkpoint, then a full replay. Two helpers
     of your own, each an induction on ws with one recursive call on the disk(s) after ws[0]:
     Untouched (a block that no write of ws addresses keeps its value) and Agree (two disks of
     the same length agree at block a after the same writes if they agreed at a before, or some
     write of ws addresses a). Then prove ReplayAbsorbs block by block: a forall statement over
     a < |h| whose ensures says the two disks agree at a; the sequence equality follows by
     itself. In its body, split on whether some write of ws addresses a: if none does,
     Untouched on the crash prefix gives the "agreed before" half; then Agree.          R6, R7, W2
  2. A helper of your own, ParseRecs(f, p, cur, tx): if blocks p, p+1, ... of f hold tx's
     records, Parse from p with group cur equals Parse from p + |tx| with group cur + tx.
     Induction on tx from the front: Parse moves the first record into the group, so the
     recursive call is at p + 1 with the NEW group cur + [tx[0]]; a regrouping assert makes
     its ensures match (and in the base case, that cur + tx is cur). The records fact for
     tx[1..], which the call requires, needs no step.                                      R3
  3. ParseLog (milestone): induction from the back on D, with I for D without its last group
     and tx for that group. The hypothesis about f must be restated for I (a forall statement
     whose body says what element i of Log(D) is) before the recursive call applies; then the
     same for tx's records at q + |Log(I)| before ParseRecs (cur = []) applies; then say which
     block closes the group, and that [] + tx is tx.                                   R2, R4, R5
  4. TxCrash (milestone): the disk after r writes of one transaction. Name J, the journal part
     of the plan (the records and the commit write); ApplyConsecutive on J. If r <= |tx| the
     crash prefix is a prefix of J (assert it) and ApplyConsecutive on that prefix gives both
     ensures. Otherwise, with c := r - |tx| - 1, the crash prefix is J + tx[..c] (assert it):
     ApplyAppend on J and tx[..c], HomeApply on the disk after J with tx[..c], and assert that
     the disk after J has the home region of e. JournalIs then needs no step.               R1
  5. AfterPlan (milestone): induction from the back on I, with the same names one level down
     (I' and its last transaction tx). ApplyAppend on Plan(I') and T, the recursive call, and
     TxCrash at r = |T|. TxCrash needs the commit block inside the disk, which InBounds(d0,
     Plan(I)) holds at one index only: assert what write |Plan(I')| + |tx| of Plan(I) is. Then
     assert that T[..|T|] is T and tx[..|tx|] is tx, and ApplyAppend on Home(d0), Flatten(I')
     and tx.                                                                       R1, R2, R4
  6. A helper of your own, CrashTx(d0, e, I, tx, r): from a disk e that has done I (Home(e) is
     Home(d0) after Flatten(I), and JournalIs(e, Log(I))), recovery after r writes of T gives
     Flatten(I) if r <= |tx| (records only: the open group is dropped) and Flatten(I + [tx])
     otherwise. It also requires AllHomeWrites(I), HomeWrites(tx), |e| == |d0|, H <= |e|, the
     commit block inside the disk (H + LogSize(I) + |tx| < |e|) and r <= |T|. Make its first
     ensures InBounds(e, T[..r]): the lemma verifies without it, but costs the verifier about
     four times as much. AllHomeWrites(I + [tx]) needs no clause. TxCrash first. Records phase:
     ParseLog for I, ParseRecs on tx[..r], the given RecoverHome with c = |Flatten(I)|.
     Checkpoint phase: ParseLog for I + [tx], ApplyAppend on Home(d0), Flatten(I) and tx[..c],
     RecoverHome at |Flatten(I)| + c. Each RecoverHome call needs a slice identity on Flatten
     asserted first.                                                                        R1
  7. CrashInLast (milestone): with k := |Plan(I)| + r, assert the crash prefix Plan(txs)[..k]
     as a concatenation; CommitsAppend on it, then the given CommitsPlan and CommitsTx; assert
     the count m = Commits(Plan(txs)[..k]) they give: |I| + 1 if r > |tx|, else |I| (the proof
     passes without this assert, but with it a missing Commits call fails at this one line);
     ApplyAppend on the prefix; AfterPlan; the commit block's position (as in step 5);
     CrashTx. In the case r > |tx|, assert what txs[..m] is; the other case needs no step.
                                                                                   R1, R4, W1
  8. Atomic: when txs is empty nothing is needed. Otherwise, if k <= |Plan(I)|, assert that
     the two crash prefixes (of Plan(txs) and of Plan(I)) are equal, call Atomic on I, and
     assert that txs[..m] and I[..m] are equal; else CrashInLast at r = k - |Plan(I)|.  R1, R2, W1
  If CrashTx or CrashInLast runs out of resource although no step is missing, keep the verifier
  from unfolding what the lemmas already describe: write `hide Apply, Recover;` as a line of its
  body (`hide f;` makes the body of f unknown from there on), and put the calls that serve one fact
  only inside `assert … by { … }`. The solution also writes `lemma {:isolate_assertions}` for these
  two: the verifier then checks each assertion on its own, which is cheaper, and one missing step
  can give more errors (CrashTx without TxCrash: 7 instead of 5).
  Checkpoints, measured by deleting one step from a solution. "Post" is "a postcondition could
  not be proved on this return path", "pre" is "a precondition for this call could not be
  proved", "slice" is "upper bound below lower bound or above length of sequence", "assert" is
  "assertion might not hold". Every error a deletion causes in that solution is listed; in a
  body written differently a post can move to an inner `if` of yours, and other errors can come
  or go; a call missing inside an `assert … by { … }` gives assert at that line. For CrashInLast,
  where that happens most, only the errors to look for are listed.
  The stub: post on Atomic (both ensures, at the `{`) and on every milestone.
  Atomic. Without the prefix assert (5 errors): post at `if k <= |Plan(I)|` (first ensures),
  pre at the recursive call (related: InBounds), and slice twice plus assert at the txs[..m]
  assert. Without the recursive call (5): post at `if k <= |Plan(I)|` for both ensures, and the
  same three at the txs[..m] assert. Without the txs[..m] assert: post at `if k <= |Plan(I)|`,
  second ensures only. Without CrashInLast: post at `} else {` (both ensures).
  ReplayAbsorbs. Without the case split: pre at the Agree call (related: Agree's "agreed
  before, or written" requires). Without Agree: "possible violation of postcondition of forall
  statement". Untouched or Agree without its recursive call: post at `if |ws| > 0`.
  ParseRecs. Without the regrouping assert or the recursive call: post at `if |tx| > 0`;
  without the base-case assert: post at `} else {`.
  ParseLog. Without either element assert: the forall-statement error; without the recursive
  call, ParseRecs, the commit-block assert or [] + tx == tx: post at `if |D| > 0`.
  TxCrash. Without the first ApplyConsecutive: assert at the home assert, and post (JournalIs)
  at `} else {`. Without a prefix assert, the ApplyConsecutive on the prefix, ApplyAppend or
  HomeApply: post on that branch (both its ensures); without the home assert: post at
  `} else {`, its Home ensures only.
  AfterPlan. Without ApplyAppend on Plan(I') (3 errors): post at `if |I| > 0` for both ensures,
  and pre at the recursive call (related: InBounds). Without the recursive call (2): post at
  `if |I| > 0` (first ensures) and pre at TxCrash (related: JournalIs). Without the
  commit-block assert: pre at TxCrash (related: H + |img| + |tx| < |e|), nothing else. Without
  TxCrash or T[..|T|] == T: post at `if |I| > 0` for both ensures; without tx[..|tx|] == tx or
  the last ApplyAppend: post for the first ensures only.
  CrashTx. Without TxCrash (5 errors): pre at both ParseLog calls and at ParseRecs (related:
  their forall requires), and twice at one of the RecoverHome calls. Without ParseLog or
  ParseRecs: pre at that branch's RecoverHome call (related: Parse(f, H, []) == D). Without the
  slice identity, or ApplyAppend in the checkpoint phase: pre at RecoverHome (related: Home(f)
  == Apply(h, Flatten(D)[..c])). Without a RecoverHome call: post at that branch's
  `if r <= |tx|` or `} else {`.
  CrashInLast (measured, with the count assert, on seven bodies that differ in names, in the
  final assert and in the CrashTx contract). Without CommitsAppend, CommitsPlan or CommitsTx:
  assert at the count assert, nothing else. Without the crash-prefix assert: assert at the count
  assert and pre at ApplyAppend (related: InBounds(d, a + b)); a post may follow. Without
  ApplyAppend: pre at AfterPlan (related: InBounds); a post may follow. Without AfterPlan: pre
  at CrashTx (related: Home(e) == … && JournalIs(e, Log(I))), once or twice. Without the
  commit-block assert: pre at CrashTx (related: H + LogSize(I) + |tx| < |e| && …), nothing else.
  Without CrashTx: post at `if r > |tx|` (related: the Home(Recover(…)) line), or, with the
  `hide` line, "Verification out of resource (CrashInLast)". Without the txs[..m] assert: the
  same post, or "Verification out of resource (CrashInLast)". Without the count assert: no error.
  The given RecoverHome without its ReplayAbsorbs call: "Verification out of resource
  (RecoverHome)": the verifier hunts for a proof that needs induction until the limit.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Atomic(d0: Disk, txs: seq<seq<Write>>, k: nat)
  requires H <= |d0| && forall i: nat :: H <= i < |d0| ==> d0[i] == JEmpty
  requires AllHomeWrites(txs) && InBounds(d0, Plan(txs))
  requires k <= |Plan(txs)|
  ensures Commits(Plan(txs)[..k]) <= |txs|
  ensures Home(Recover(Crash(d0, Plan(txs), k))) == Apply(Home(d0), Flatten(txs[..Commits(Plan(txs)[..k])]))
// END SPEC
{
  if |txs| > 0 {
    var I := txs[..|txs| - 1];
    if k <= |Plan(I)| {
      assert Plan(txs)[..k] == Plan(I)[..k];
      // WHY: Plan(I) is the front of Plan(txs), so InBounds passes from one to the other. The verifier
      // often finds this by itself, but not always.
      assert Plan(txs) == Plan(I) + TxPlan(txs[|txs| - 1], H + LogSize(I));
      assert forall i: nat :: i < |Plan(I)| ==> Plan(I)[i] == Plan(txs)[i];
      Atomic(d0, I, k);
      assert txs[..Commits(Plan(txs)[..k])] == I[..Commits(Plan(txs)[..k])];
    } else {
      CrashInLast(d0, txs, k - |Plan(I)|);
    }
  }
}

// MILESTONE (keep this statement: the given RecoverHome above calls it; the proof is yours)
// A crash during the checkpoint, then a full replay: the replay absorbs what already landed.
// If you do replace it, change the call in RecoverHome's body too: that body is not frozen.
lemma ReplayAbsorbs(h: Disk, ws: seq<Write>, c: nat)
  requires InBounds(h, ws) && c <= |ws|
  ensures InBounds(h, ws[..c])
  ensures Apply(Apply(h, ws[..c]), ws) == Apply(h, ws)
{
  var e := Apply(h, ws[..c]);
  forall a: nat | a < |h|
    ensures Apply(e, ws)[a] == Apply(h, ws)[a]
  {
    if !exists i: nat :: i < |ws| && ws[i].addr == a {
      Untouched(h, ws[..c], a);
    }
    Agree(e, h, ws, a);
  }
}

// MILESTONE (optional: change or delete)
// A journal that holds the log of D parses to D, followed by whatever comes after it.
lemma {:induction false} ParseLog(f: Disk, q: nat, D: seq<seq<Write>>)
  requires AllHomeWrites(D) && q + |Log(D)| <= |f|
  requires forall i: nat :: i < |Log(D)| ==> f[q + i] == Log(D)[i]
  ensures Parse(f, q, []) == D + Parse(f, q + |Log(D)|, [])
  decreases |D|
{
  if |D| > 0 {
    var I := D[..|D| - 1];
    var tx := D[|D| - 1];
    forall i: nat | i < |Log(I)|
      ensures f[q + i] == Log(I)[i]
    {
      assert Log(D)[i] == Log(I)[i];
    }
    ParseLog(f, q, I);
    var p := q + |Log(I)|;
    forall i: nat | i < |tx|
      ensures f[p + i] == JRec(tx[i].addr, tx[i].val.v)
    {
      assert Log(D)[|Log(I)| + i] == RecBlks(tx)[i];
    }
    ParseRecs(f, p, [], tx);
    assert Log(D)[|Log(I)| + |tx|] == JCommit;
    assert [] + tx == tx;
  }
}

// MILESTONE (optional: change or delete)
// The disk after r writes of one transaction whose records start at the journal tail.
lemma TxCrash(e: Disk, img: seq<Blk>, tx: seq<Write>, r: nat)
  requires JournalIs(e, img) && HomeWrites(tx)
  requires H + |img| + |tx| < |e|
  requires r <= |TxPlan(tx, H + |img|)|
  ensures InBounds(e, TxPlan(tx, H + |img|))
  ensures r <= |tx| ==> Home(Apply(e, TxPlan(tx, H + |img|)[..r])) == Home(e)
  ensures r <= |tx| ==> JournalIs(Apply(e, TxPlan(tx, H + |img|)[..r]), img + RecBlks(tx[..r]))
  ensures r > |tx| ==> Home(Apply(e, TxPlan(tx, H + |img|)[..r])) == Apply(Home(e), tx[..r - |tx| - 1])
  ensures r > |tx| ==> JournalIs(Apply(e, TxPlan(tx, H + |img|)[..r]), img + RecBlks(tx) + [JCommit])
{
  var p := H + |img|;
  var J := Records(tx, p) + [Write(p + |tx|, JCommit)];
  ApplyConsecutive(e, J, p);
  if r <= |tx| {
    assert TxPlan(tx, p)[..r] == J[..r];
    ApplyConsecutive(e, J[..r], p);
  } else {
    var c := r - |tx| - 1;
    assert TxPlan(tx, p)[..r] == J + tx[..c];
    ApplyAppend(e, J, tx[..c]);
    HomeApply(Apply(e, J), tx[..c]);
    assert Home(Apply(e, J)) == Home(e);
  }
}

// MILESTONE (optional: change or delete)
// After the whole plan of I: home holds Flatten(I) applied, the journal holds Log(I).
lemma {:induction false} AfterPlan(d0: Disk, I: seq<seq<Write>>)
  requires H <= |d0| && forall i: nat :: H <= i < |d0| ==> d0[i] == JEmpty
  requires AllHomeWrites(I) && InBounds(d0, Plan(I))
  ensures Home(Apply(d0, Plan(I))) == Apply(Home(d0), Flatten(I))
  ensures JournalIs(Apply(d0, Plan(I)), Log(I))
  decreases |I|
{
  if |I| > 0 {
    var I' := I[..|I| - 1];
    var tx := I[|I| - 1];
    var p := H + LogSize(I');
    var T := TxPlan(tx, p);
    ApplyAppend(d0, Plan(I'), T);
    AfterPlan(d0, I');
    assert Plan(I)[|Plan(I')| + |tx|] == Write(p + |tx|, JCommit);
    TxCrash(Apply(d0, Plan(I')), Log(I'), tx, |T|);
    assert T[..|T|] == T;
    assert tx[..|tx|] == tx;
    ApplyAppend(Home(d0), Flatten(I'), tx);
  }
}

// MILESTONE (optional: change or delete)
// A crash after r > 0 writes of the last transaction's plan.
// WHY {:isolate_assertions}: only for speed. The verifier checks each assertion on its own.
lemma {:isolate_assertions} CrashInLast(d0: Disk, txs: seq<seq<Write>>, r: nat)
  requires H <= |d0| && forall i: nat :: H <= i < |d0| ==> d0[i] == JEmpty
  requires AllHomeWrites(txs) && InBounds(d0, Plan(txs)) && |txs| > 0
  requires 0 < r <= |TxPlan(txs[|txs| - 1], H + LogSize(txs[..|txs| - 1]))|
  ensures var k := |Plan(txs[..|txs| - 1])| + r;
    k <= |Plan(txs)| && Commits(Plan(txs)[..k]) <= |txs| &&
    Home(Recover(Crash(d0, Plan(txs), k))) == Apply(Home(d0), Flatten(txs[..Commits(Plan(txs)[..k])]))
{
  var I := txs[..|txs| - 1];
  var tx := txs[|txs| - 1];
  var p := H + LogSize(I);
  var T := TxPlan(tx, p);
  var k := |Plan(I)| + r;
  assert txs == I + [tx];
  // WHY: only for speed. The lemmas called below say all that is needed about these functions; with
  // their bodies hidden the verifier does not unfold them.
  hide Apply, Recover, Commits, Flatten;
  var P := Plan(txs);
  assert P == Plan(I) + T;
  assert P[..k] == Plan(I) + T[..r];
  assert Commits(P[..k]) == |I| + (if r > |tx| then 1 else 0) by {
    CommitsAppend(Plan(I), T[..r]);
    CommitsPlan(I);
    CommitsTx(tx, p, r);
  }
  ApplyAppend(d0, Plan(I), T[..r]);
  AfterPlan(d0, I);
  assert T[|tx|] == Write(p + |tx|, JCommit);
  assert P[|Plan(I)| + |tx|] == Write(p + |tx|, JCommit);
  assert p + |tx| < |d0|;
  CrashTx(d0, Apply(d0, Plan(I)), I, tx, r);
  if r > |tx| {
    assert txs[..Commits(P[..k])] == txs;
  }
}

// ---- helpers of my own ----

// A block that no write addresses keeps its value.
lemma {:induction false} Untouched(d: Disk, ws: seq<Write>, a: nat)
  requires InBounds(d, ws) && a < |d| && forall i: nat :: i < |ws| ==> ws[i].addr != a
  ensures Apply(d, ws)[a] == d[a]
  decreases ws
{
  if |ws| > 0 {
    Untouched(d[ws[0].addr := ws[0].val], ws[1..], a);
  }
}

// Two disks agree at block a after the same writes if they agreed before, or a is written.
lemma {:induction false} Agree(d1: Disk, d2: Disk, ws: seq<Write>, a: nat)
  requires |d1| == |d2| && InBounds(d1, ws) && a < |d1|
  requires d1[a] == d2[a] || exists i: nat :: i < |ws| && ws[i].addr == a
  ensures Apply(d1, ws)[a] == Apply(d2, ws)[a]
  decreases ws
{
  if |ws| > 0 {
    Agree(d1[ws[0].addr := ws[0].val], d2[ws[0].addr := ws[0].val], ws[1..], a);
  }
}

lemma {:induction false} ParseRecs(f: Disk, p: nat, cur: seq<Write>, tx: seq<Write>)
  requires HomeWrites(cur) && HomeWrites(tx) && p + |tx| <= |f|
  requires forall i: nat :: i < |tx| ==> f[p + i] == JRec(tx[i].addr, tx[i].val.v)
  ensures Parse(f, p, cur) == Parse(f, p + |tx|, cur + tx)
  decreases |tx|
{
  if |tx| > 0 {
    assert cur + [tx[0]] + tx[1..] == cur + tx;
    ParseRecs(f, p + 1, cur + [tx[0]], tx[1..]);
  } else {
    assert cur + tx == cur;
  }
}

// WHY {:isolate_assertions}: only for speed, as in CrashInLast.
lemma {:isolate_assertions} CrashTx(d0: Disk, e: Disk, I: seq<seq<Write>>, tx: seq<Write>, r: nat)
  requires AllHomeWrites(I) && HomeWrites(tx) && |e| == |d0| && H <= |e|
  requires Home(e) == Apply(Home(d0), Flatten(I)) && JournalIs(e, Log(I))
  requires H + LogSize(I) + |tx| < |e| && r <= |TxPlan(tx, H + LogSize(I))|
  ensures InBounds(e, TxPlan(tx, H + LogSize(I))[..r])
  ensures r <= |tx| ==> Home(Recover(Apply(e, TxPlan(tx, H + LogSize(I))[..r]))) == Apply(Home(d0), Flatten(I))
  ensures r > |tx| ==> Home(Recover(Apply(e, TxPlan(tx, H + LogSize(I))[..r]))) == Apply(Home(d0), Flatten(I + [tx]))
{
  var p := H + LogSize(I);
  hide Apply, Recover;   // WHY: only for speed, as in CrashInLast
  TxCrash(e, Log(I), tx, r);
  var f := Apply(e, TxPlan(tx, p)[..r]);
  if r <= |tx| {
    assert Parse(f, H, []) == I by {
      ParseLog(f, H, I);
      ParseRecs(f, p, [], tx[..r]);
    }
    assert Flatten(I)[..|Flatten(I)|] == Flatten(I);
    RecoverHome(f, Home(d0), I, |Flatten(I)|);
  } else {
    var c := r - |tx| - 1;
    var D := I + [tx];
    assert Parse(f, H, []) == D by { ParseLog(f, H, D); }
    ApplyAppend(Home(d0), Flatten(I), tx[..c]);
    assert Flatten(D)[..|Flatten(I)| + c] == Flatten(I) + tx[..c];
    RecoverHome(f, Home(d0), D, |Flatten(I)| + c);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split the crash points as Plan is built: inside the earlier transactions (the induction
    hypothesis, R2, after a prefix identity, R1) or inside the last one (CrashInLast, W1). For
    the last one, describe the disk (AfterPlan, TxCrash), parse its journal (ParseLog with the
    accumulator lemma ParseRecs, R3, R5), count its commit marks (the given CommitsTx and
    CommitsPlan), and let recovery's replay absorb the checkpoint writes that already landed
    (ReplayAbsorbs: a pointwise proof with a case split, R6, R7, W2).
H2. Every "the crash prefix is …" step is an assert of a slice of a concatenation (R1):
    Plan(txs)[..k] == Plan(I)[..k], Plan(txs)[..k] == Plan(I) + T[..r], TxPlan(tx, p)[..r] ==
    J[..r] or J + tx[..c], T[..|T|] == T. The commit block's index is the one place InBounds
    must be instantiated (R4): assert Plan(I)[|Plan(I')| + |tx|] == Write(p + |tx|, JCommit).
    The count in CrashInLast: Commits(Plan(txs)[..k]) == |I| + (if r > |tx| then 1 else 0).
    Untouched and Agree are inductions on ws with one recursive call each; Agree's existential
    requires passes to ws[1..] by itself.
H3. lemma {:induction false} Untouched(d: Disk, ws: seq<Write>, a: nat)
      requires InBounds(d, ws) && a < |d| && forall i: nat :: i < |ws| ==> ws[i].addr != a
      ensures Apply(d, ws)[a] == d[a]  decreases ws
    lemma {:induction false} Agree(d1: Disk, d2: Disk, ws: seq<Write>, a: nat)
      requires |d1| == |d2| && InBounds(d1, ws) && a < |d1|
      requires d1[a] == d2[a] || exists i: nat :: i < |ws| && ws[i].addr == a
      ensures Apply(d1, ws)[a] == Apply(d2, ws)[a]  decreases ws
    lemma {:induction false} ParseRecs(f: Disk, p: nat, cur: seq<Write>, tx: seq<Write>)
      requires HomeWrites(cur) && HomeWrites(tx) && p + |tx| <= |f|
      requires forall i: nat :: i < |tx| ==> f[p + i] == JRec(tx[i].addr, tx[i].val.v)
      ensures Parse(f, p, cur) == Parse(f, p + |tx|, cur + tx)  decreases |tx|
      step: assert cur + [tx[0]] + tx[1..] == cur + tx; ParseRecs(f, p + 1, cur + [tx[0]], tx[1..]);
    lemma CrashTx(d0: Disk, e: Disk, I: seq<seq<Write>>, tx: seq<Write>, r: nat)
      requires AllHomeWrites(I) && HomeWrites(tx) && |e| == |d0| && H <= |e|
      requires Home(e) == Apply(Home(d0), Flatten(I)) && JournalIs(e, Log(I))
      requires H + LogSize(I) + |tx| < |e| && r <= |TxPlan(tx, H + LogSize(I))|
      ensures InBounds(e, TxPlan(tx, H + LogSize(I))[..r])
      ensures r <= |tx| ==> Home(Recover(Apply(e, TxPlan(tx, H + LogSize(I))[..r]))) == Apply(Home(d0), Flatten(I))
      ensures r > |tx| ==> Home(Recover(Apply(e, TxPlan(tx, H + LogSize(I))[..r]))) == Apply(Home(d0), Flatten(I + [tx]))
      slice identities: Flatten(I)[..|Flatten(I)|] == Flatten(I) and
      Flatten(I + [tx])[..|Flatten(I)| + c] == Flatten(I) + tx[..c]
*/
