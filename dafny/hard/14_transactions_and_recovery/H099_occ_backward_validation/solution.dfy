// H099 | Optimistic concurrency control | 30-60 min | datatypes, function-typed fields, lambdas, maps, map comprehension, map merge, sequences, nested loops, trigger, ghost predicate, lemmas, induction, induction false, optimistic concurrency control, backward validation, serializability
// GOAL
//   Optimistic concurrency control (OCC): a transaction runs on a snapshot without locks, and is
//   checked only when it commits. A database DB maps keys (nat) to values (int); Get(db, k) reads
//   k, 0 if absent. Restrict(db, rs) keeps only the keys in the set rs; m + w is m overwritten by
//   w on w's keys. A transaction Txn(start, rs, prog) has a read set rs and a program prog (a
//   function value): given its view, its snapshot restricted to rs, prog returns its write set,
//   a map from the keys it writes to their new values. h is a seq of transactions in commit
//   order; start = h[p].start is how many commits p's snapshot saw, so WF(h) says start <= p.
//   OccState(d0, h, n) is the DB after the first n commits from d0: transaction u reads the
//   state after the first h[u].start commits, and its write set Writes(d0, h, u) is merged
//   with +. Every write set is merged: this model never aborts. SerialState(d0, h, n) runs them
//   one after another: each reads the current state instead. Validated(d0, h) is BACKWARD
//   VALIDATION: no u that committed after p's snapshot and before p (start <= u < p) wrote a key
//   in p's read set. OccState, Writes, SerialState and Validated are ghost; Get, Restrict and WF
//   are compiled, and code may call prog.
//   (1) Write RunOcc, a validating replay of h as code: go through h in commit order, keep every
//   snapshot and every write set, run each transaction on its snapshot, check it against the
//   stored write sets, then merge its writes. A real OCC engine would abort a transaction that
//   fails the check; RunOcc instead commits it and reports ok, the verdict on the whole
//   history. ok must be Validated(d0, h) and db the final OccState.
//   (2) Prove OccSerializable: a validated run ends in the serial state. Given: SkewRejected,
//   E119's two doctors under OCC. First-committer-wins (snapshot isolation's check: abort p if
//   some u in start <= u < p wrote a key that p also writes) would let both commit; backward
//   validation rejects them; and their OCC run ends in a state neither serial order reaches.
//   The snapshot invariant needs a {:trigger} (R4): without it the verifier runs out of
//   resources. The milestones Frame and Prefix carry {:induction false}: Dafny would prove Frame
//   by itself (automatic induction) and Prefix from one call, so the attribute keeps the
//   induction for you to write.
//   REVIEW RULE (./check cannot enforce it): compiled copies of OccState and Writes, proved equal
//   to them, also let RunOcc verify without the snapshot loop (cheatsheet Traps); that is not a
//   solution.
//
// GUIDE
//   Entries R1–R7 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and lemma below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
type DB = map<nat, int>

datatype Txn = Txn(start: nat, rs: set<nat>, prog: DB -> DB)

function Get(db: DB, k: nat): int { if k in db then db[k] else 0 }

function Restrict(db: DB, rs: set<nat>): DB { map k | k in db && k in rs :: db[k] }

// Every snapshot was taken before its own commit.
predicate WF(h: seq<Txn>) { forall p :: 0 <= p < |h| ==> h[p].start <= p }

// The OCC run: transaction n - 1 reads its snapshot, its writes are merged at its commit.
ghost function OccState(d0: DB, h: seq<Txn>, n: nat): DB
  requires WF(h) && n <= |h|
  decreases n, 0
{
  if n == 0 then d0 else OccState(d0, h, n - 1) + Writes(d0, h, n - 1)
}

// What transaction u writes in the OCC run.
ghost function Writes(d0: DB, h: seq<Txn>, u: nat): DB
  requires WF(h) && u < |h|
  decreases u, 1
{
  h[u].prog(Restrict(OccState(d0, h, h[u].start), h[u].rs))
}

// The serial run: each transaction reads the current state.
ghost function SerialState(d0: DB, h: seq<Txn>, n: nat): DB
  requires n <= |h|
{
  if n == 0 then d0
  else
    var s := SerialState(d0, h, n - 1);
    s + h[n - 1].prog(Restrict(s, h[n - 1].rs))
}

// Backward validation: p's read set misses the writes of every u in start <= u < p.
ghost predicate Validated(d0: DB, h: seq<Txn>)
  requires WF(h)
{
  forall p, u :: 0 <= p < |h| && h[p].start <= u < p ==> Writes(d0, h, u).Keys !! h[p].rs
}

// The write-skew doctors: key i is "doctor i is on call". Each reads both keys and, if both
// doctors are on call, takes itself off call. Both start from the same snapshot.
function OnCall(i: nat): DB -> DB
{
  (v: DB) => if Get(v, 0) + Get(v, 1) >= 2 then map[i := 0] else map[]
}

function Doctors(): seq<Txn> { [Txn(0, {0, 1}, OnCall(0)), Txn(0, {0, 1}, OnCall(1))] }

// The same two doctors in the other order.
function Swapped(): seq<Txn> { [Txn(0, {0, 1}, OnCall(1)), Txn(0, {0, 1}, OnCall(0))] }

const BothOn: DB := map[0 := 1, 1 := 1]

// Given (the verifier proves it with no steps): first-committer-wins would accept the doctors
// (disjoint write sets), backward validation rejects them, and their unvalidated OCC run ends
// in a state that differs from the serial run in either order, so it is not serializable.
lemma SkewRejected()
  ensures WF(Doctors())
  ensures Writes(BothOn, Doctors(), 0).Keys !! Writes(BothOn, Doctors(), 1).Keys
  ensures !Validated(BothOn, Doctors())
  ensures OccState(BothOn, Doctors(), 2) != SerialState(BothOn, Doctors(), 2)
  ensures OccState(BothOn, Doctors(), 2) != SerialState(BothOn, Swapped(), 2)
{
}
// END SPEC

/* SKELETON · RunOcc
  1. State: snaps, a seq of DBs where snaps[i] is the state after i commits (start [d0]); ws,
     a seq where ws[u] is u's write set (start []); ok := true. One loop for p := 0 to |h|.     R3
  2. Its invariants, one per variable:
       the lengths: |snaps| == p + 1 and |ws| == p                                             R3
       every snapshot is right, snaps[i] is OccState(d0, h, i) for i <= p, WITH the trigger
         {:trigger snaps[i]} on that forall (without it: out of resource)                   R3, R4
       every write set is right, ws[u] is Writes(d0, h, u) for u < p                          R3
       ok says "validated so far": ok == ValidUpTo(d0, h, p), the milestone predicate after
         the lemma: Validated with the bound |h| on p replaced by n (write its body)           R5
  3. Read phase: w := p's program applied to its view, the snapshot at h[p].start
     restricted to p's read set.                                                           R1, R2
  4. Validation phase: an inner loop for u := h[p].start to p. If ws[u]'s keys meet p's
     read set, ok := false. The inner invariant says what ALL of ok is: the outer part
     ValidUpTo(d0, h, p), and the check for the u's scanned so far.                          R5
  5. Write phase: append w to ws and the committed state snaps[p] + w to snaps.                R3
  6. After the loop: db := snaps[|h|]. No assert is needed anywhere: OccState and Writes
     unfold one step by themselves, and so do the seams of both loops.
  Checkpoints. Try a checkpoint on a copy: tools/check-file <copy>. Without the trigger:
  "Verification out of resource (RunOcc)". Without the snapshot invariant: "a postcondition
  could not be proved on this return path" on the db ensures, and "this invariant could not be
  proved to be maintained by the loop" on the write-set invariant. Without the write-set
  invariant: "maintained" on the ok invariant. Without the inner invariant: the same. Without
  the ok invariant: the postcondition error on the ok ensures, and "this loop invariant could
  not be proved on entry" on the inner invariant. The inner invariant without its ValidUpTo
  part: "this loop invariant could not be proved on entry" on it. Reading the latest state snaps[p] in place of the snapshot: "maintained" on the
  snapshot and the write-set invariants. Without the length invariant: five "index out of
  range" errors. ValidUpTo still `false`: "could not be proved on entry" on the ok invariant.
*/

// BEGIN SPEC
method RunOcc(d0: DB, h: seq<Txn>) returns (ok: bool, db: DB)
  requires WF(h)
  ensures ok == Validated(d0, h)
  ensures db == OccState(d0, h, |h|)
// END SPEC
{
  var snaps: seq<DB> := [d0];
  var ws: seq<DB> := [];
  ok := true;
  for p := 0 to |h|
    invariant |snaps| == p + 1 && |ws| == p
    // WHY: the default trigger OccState(d0, h, i) fires on every term the unfolding makes.
    invariant forall i {:trigger snaps[i]} :: 0 <= i <= p ==> snaps[i] == OccState(d0, h, i)
    invariant forall u :: 0 <= u < p ==> ws[u] == Writes(d0, h, u)
    invariant ok == ValidUpTo(d0, h, p)
  {
    var w := h[p].prog(Restrict(snaps[h[p].start], h[p].rs));
    for u := h[p].start to p
      invariant ok == (ValidUpTo(d0, h, p) && forall v :: h[p].start <= v < u ==> ws[v].Keys !! h[p].rs)
    {
      if !(ws[u].Keys !! h[p].rs) {
        ok := false;
      }
    }
    ws := ws + [w];
    snaps := snaps + [snaps[p] + w];
  }
  db := snaps[|h|];
}

/* SKELETON · OccSerializable
  Prove the milestones first. They sit after this lemma, outside the spec, in this order
  (./check accepts your own declarations after END SPEC, so add helpers there if you like).
  1. Frame: from p's snapshot (n = h[p].start) up to n = p, the state restricted to p's read
     set never changes. Induction on n, from h[p].start rather than 0: if n > h[p].start, call
     Frame at n - 1. The step from n - 1 to n is the frame fact of R2: Validated says
     Writes(d0, h, n - 1) misses p's read set; the verifier finds that by itself.           R6, R2
  2. Prefix: the two runs agree after every n commits. Induction on n: call Prefix at n - 1,
     and call Frame at the one instance that turns the snapshot view of the transaction
     committing at step n into its view of the state just before it (pick p and n yourself).
     Then prog gets equal arguments in both runs.                                     R6, R7, R1, W1
  3. OccSerializable: Prefix at n = |h|.                                                       R7
  Checkpoints. Without the Prefix call: "a postcondition could not be proved on this return
  path" on the ensures. In Prefix, without either call: that error on Prefix's ensures. In
  Frame, without the recursive call: that error on Frame's ensures.
*/

// BEGIN SPEC
lemma OccSerializable(d0: DB, h: seq<Txn>)
  requires WF(h) && Validated(d0, h)
  ensures OccState(d0, h, |h|) == SerialState(d0, h, |h|)
// END SPEC
{
  Prefix(d0, h, |h|);
}

// MILESTONE (optional: change or delete)
// Validated for the first n transactions only: the invariant of RunOcc's ok.
ghost predicate ValidUpTo(d0: DB, h: seq<Txn>, n: nat)
  requires WF(h) && n <= |h|
{
  forall p, u :: 0 <= p < n && h[p].start <= u < p ==> Writes(d0, h, u).Keys !! h[p].rs
}

// MILESTONE (optional: change or delete)
// Between p's snapshot and p's commit, nothing p reads changes.
lemma {:induction false} Frame(d0: DB, h: seq<Txn>, p: nat, n: nat)
  requires WF(h) && Validated(d0, h) && p < |h| && h[p].start <= n <= p
  ensures Restrict(OccState(d0, h, n), h[p].rs) == Restrict(OccState(d0, h, h[p].start), h[p].rs)
  decreases n
{
  if n > h[p].start {
    Frame(d0, h, p, n - 1);
  }
}

// MILESTONE (optional: change or delete)
// The OCC run and the serial run agree after every prefix.
lemma {:induction false} Prefix(d0: DB, h: seq<Txn>, n: nat)
  requires WF(h) && Validated(d0, h) && n <= |h|
  ensures OccState(d0, h, n) == SerialState(d0, h, n)
{
  if n > 0 {
    Prefix(d0, h, n - 1);
    // WHY: p = n - 1 read its snapshot; Frame says that view is also its view of the current state.
    Frame(d0, h, n - 1, n - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RunOcc keeps two memo tables (R3, R4): a seq of snapshots and a seq of write sets, each with
    an "every entry is right" invariant, plus an ok flag through a nested loop (R5, as a forall
    flag). The lemma is two inductions: Frame from p's snapshot to p (R6 with R2's frame fact),
    then Prefix over the history, whose step needs Frame's equality as prog's argument (W1).
H2. Outer invariants: lengths; snaps[i] == OccState(d0, h, i) with {:trigger snaps[i]} (R4);
    ws[u] == Writes(d0, h, u); ok == ValidUpTo(d0, h, p). Inner: ok == (ValidUpTo(d0, h, p) &&
    the check for start <= v < u). Prefix's step needs Frame at p = n - 1, n = n - 1 (R7).
H3. ValidUpTo body: forall p, u :: 0 <= p < n && h[p].start <= u < p ==> Writes(d0, h, u).Keys !! h[p].rs
    invariant forall i {:trigger snaps[i]} :: 0 <= i <= p ==> snaps[i] == OccState(d0, h, i)
    invariant ok == (ValidUpTo(d0, h, p) && forall v :: h[p].start <= v < u ==> ws[v].Keys !! h[p].rs)
    Prefix's step, after the call at n - 1:  Frame(d0, h, n - 1, n - 1);
*/
