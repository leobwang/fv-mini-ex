// M170 | Redo-only recovery (no-steal) | 15-20 min | datatypes, maps, sets, set comprehension, ghost function, sequential loops, seq extensionality, write-ahead log, crash recovery, transactions and recovery
// GOAL
//   A database keeps pages p: nat holding int values; transactions t: nat change them. Every
//   change is first appended to a log as a record (record L[i] has log sequence number, LSN, i):
//   Upd(t, p, after) says t set page p to the value after (its after-image: the page's value
//   after the change), and Commit(t) says t committed. A State s holds the log, flushed
//   (log[..flushed] is on stable storage, the rest is not yet), the cache (pages in memory), the
//   disk, and acked (the transactions already told "committed"). A crash, Crash(s), keeps the
//   durable log prefix, the disk and acked, and loses the cache and the unflushed log tail, so in
//   the crashed state c every log record is durable (c.flushed == |c.log|). The buffer pool is
//   NO-STEAL (a page holding an uncommitted change is never written to disk), and no page has
//   been written since the last checkpoint (the moment the disk was last made consistent), so
//   the disk at the crash IS D0, the disk as it was at that checkpoint; the log L starts at that
//   checkpoint. Recovery must rebuild CommittedState(D0, L): D0 with the after-images of exactly
//   the transactions whose Commit is in the durable log L (the set CommittedSet(L)) applied in
//   log order (Replay, which recurses on the LAST record). Write Recover(c). It receives only the
//   crashed state: the frozen CrashThenRecover makes the call Recover(Crash(s)), and "recovers"
//   means that call returns the committed state. Recover works in two passes over L = c.log:
//   ANALYSIS builds the committed set, then REDO applies the committed transactions' updates to
//   a copy of c.disk. No undo pass is needed: under no-steal no uncommitted change ever reached
//   the disk. This is redo-only (NO-UNDO/REDO) recovery. CommittedSet, Replay and CommittedState
//   are ghost: specs may use them, code may not. The spec does not require a well-formed log: a
//   Commit(t) placed before some Upd(t, ...) still makes those updates count. The usual WAL order
//   (a Commit after all of t's updates) is why a real recovery manager needs two passes; the
//   spec only fixes the result. cache and acked are part of the topic's crash model; Recover
//   reads neither.
//   REVIEW RULE (./check cannot enforce it): a compiled copy of CommittedSet's comprehension (the
//   one-line set i | ... :: h[i].t of E116's H3), or a compiled copy of Replay together with a
//   lemma or an ensures equating it to Replay (proved by automatic induction with an empty
//   body), also verifies (cheatsheet Traps); that is not a solution. Write the two loops.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Recover
  1. Name L := c.log, the durable log. Recover never sees the pre-crash state: c is already
     Crash(s), with an empty cache and no unflushed tail.
  2. Pass 1, ANALYSIS. C starts empty; a loop for i := 0 to |L| adds L[i].t when L[i] is a
     Commit. Invariant: C is the committed set of the part scanned,
       C == CommittedSet(L[..i])                                                              R1
  3. Pass 2, REDO. d starts as c.disk; a second loop for i := 0 to |L| applies L[i] when it is
     an Upd of a committed transaction: d := d[p := after] (test .Upd? before reading .p).
     Invariant: d is the replay of the part scanned,
       d == Replay(c.disk, L[..i], …)                                                         W1
     Which committed set goes in the last slot is the one decision of this problem: think of a
     transaction whose Commit comes after its updates (W1's probe; H3).
     Pass 2 does not assign C, so pass 1's result C == CommittedSet(L) is still known there.  R4
  4. First line of the redo body: the extensionality step that lets Replay(…, L[..i + 1], …)
     unfold to Replay(…, L[..i], …) and the record L[i].                                      R2
  5. After the redo loop: the step that turns L[..|L|] into L.                                R3
  Checkpoints. Without step 4: "this invariant could not be proved to be maintained by the loop"
  on the redo invariant. Without step 5: "a postcondition could not be proved on this return
  path". A last slot that grows with i: "maintained" on the redo invariant. Without the analysis
  invariant: the postcondition error. Writing var C := CommittedSet(L); in code: C becomes
  ghost, and the update of d is rejected before verification, "assignment to non-ghost variable
  is not allowed in this context, because the statement is in a ghost context". Testing only
  L[i].t in C before the update: "destructor 'p' can only be applied to datatype values
  constructed by 'Upd'". L := c.log[..c.flushed] in step 1 (the same sequence, since
  c.flushed == |c.log|): the postcondition error and "maintained" on the redo invariant, until
  assert L == c.log; follows it.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Rec = Upd(t: nat, p: nat, after: int) | Commit(t: nat)

datatype State = State(log: seq<Rec>, flushed: nat, cache: map<nat, int>, disk: map<nat, int>, acked: set<nat>)

// Fail-stop crash: the durable log prefix, the disk and acked survive; the cache and the unflushed tail are lost.
function Crash(s: State): State
  requires s.flushed <= |s.log|
{
  State(s.log[..s.flushed], s.flushed, map[], s.disk, s.acked)
}

ghost function CommittedSet(L: seq<Rec>): set<nat> {
  set i | 0 <= i < |L| && L[i].Commit? :: L[i].t
}

ghost function Replay(D0: map<nat, int>, L: seq<Rec>, C: set<nat>): map<nat, int> {
  if |L| == 0 then D0
  else
    var D := Replay(D0, L[..|L| - 1], C);
    var r := L[|L| - 1];
    if r.Upd? && r.t in C then D[r.p := r.after] else D
}

ghost function CommittedState(D0: map<nat, int>, L: seq<Rec>): map<nat, int> {
  Replay(D0, L, CommittedSet(L))
}

// "Recovers": recovery run on what the crash kept returns the committed state.
method CrashThenRecover(s: State) returns (d: map<nat, int>)
  requires s.flushed <= |s.log|
  ensures d == CommittedState(Crash(s).disk, Crash(s).log)
{
  d := Recover(Crash(s));
}

method Recover(c: State) returns (d: map<nat, int>)
  requires c.flushed == |c.log|
  ensures d == CommittedState(c.disk, c.log)
// END SPEC
{
  var L := c.log;
  // Pass 1, analysis: the committed set of the whole durable log.
  var C: set<nat> := {};
  for i := 0 to |L|
    invariant C == CommittedSet(L[..i])
  {
    if L[i].Commit? {
      C := C + {L[i].t};
    }
  }
  // Pass 2, redo, with C fixed.
  d := c.disk;
  for i := 0 to |L|
    // WHY: C, not CommittedSet(L[..i]): a Commit may come after its transaction's updates.
    invariant d == Replay(c.disk, L[..i], C)
  {
    assert L[..i + 1][..i] == L[..i];
    if L[i].Upd? && L[i].t in C {
      d := d[L[i].p := L[i].after];
    }
  }
  // WHY: Replay is recursive, so L[..|L|] is not rewritten to L without this step.
  assert L[..|L|] == L;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops over the durable log c.log. The first collects the committed transactions
    exactly as R1 collects marked numbers; the second is W1's loop, with Replay as Last and a
    set that the loop never changes (R4 says why the first loop's fact about it is still known).
H2. Analysis invariant: C == CommittedSet(L[..i]). The redo invariant is d == Replay(c.disk,
    L[..i], X) for one set X. At an Upd(t, …) at position i, t's Commit may still be ahead, at a
    position > i, so X must already contain t. Replay is recursive, so the redo loop needs the
    two extensionality steps of R2 and R3.
H3. X is C, the committed set of the WHOLE durable log, fixed by pass 1, not CommittedSet(L[..i]).
    var L := c.log;
    pass 1: for i := 0 to |L| invariant C == CommittedSet(L[..i])
              { if L[i].Commit? { C := C + {L[i].t}; } }
    pass 2: for i := 0 to |L| invariant d == Replay(c.disk, L[..i], C)
              { assert L[..i + 1][..i] == L[..i]; if L[i].Upd? && L[i].t in C { … } }
    then:   assert L[..|L|] == L;
*/
