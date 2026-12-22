// M276 | Replaying a single-server queue log: Lindley's recursion in closed form | 10-15 min | induction, assign-such-that, exists witness, case split, for loop, loop invariant with a guard, ghost function, queueing
// GOAL
//   One server handles jobs one at a time, first come first served. The input log a holds the
//   arrival times (integer ticks), a[k] for job k, and jobs are served in log order. Every
//   service takes S = 5 ticks. Dep(a, k) is the departure time of job k, the tick at which its
//   service ends. Job 0 starts on arrival. Job k starts as soon as it has arrived and job k - 1
//   has left, at the later of the two times (Max); this is Lindley's recursion. A job that
//   arrives at the very tick the previous one leaves starts at once.
//   A busy period is a stretch of back-to-back services that begins with a job that does not have
//   to wait: job 0, or a job j with job j - 1 gone by a[j]. That is <=, so after a tie job j
//   starts a busy period although the server never paused, and one job k can lie in several busy
//   periods, each with its own starter. BusyFrom(a, j, k) says that job j starts a busy period
//   and that job k leaves after the k - j + 1 services of jobs j..k in a row, counted from a[j].
//   Prove ClosedForm: Dep(a, k) is at least a[j] + (k - j + 1) * S for every j <= k, and some j
//   attains it and starts a busy period that reaches job k. So Dep(a, k) is the maximum of those
//   numbers, with no recursion. ({:induction false} turns off Dafny's automatic induction, which
//   would prove the lower bounds alone.)
//   Then write Departures: all departure times, in one pass over the log. Dep and BusyFrom are
//   ghost: a lemma may use them anywhere, the test of an `if` included, and so may specs,
//   invariants and asserts. The method's compiled code may not. An empty log gives [].
//   Real logs are non-decreasing; neither proof needs that, so it is not required.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const S: int := 5  // ticks that one service takes

function Max(x: int, y: int): int { if x >= y then x else y }

// Departure time of job k (Lindley's recursion).
ghost function Dep(a: seq<int>, k: nat): int
  requires k < |a|
{
  if k == 0 then a[0] + S else Max(a[k], Dep(a, k - 1)) + S
}

// Job j finds the server free, and the server then works without a pause until job k leaves.
ghost predicate BusyFrom(a: seq<int>, j: nat, k: nat)
  requires j <= k < |a|
{
  (j == 0 || Dep(a, j - 1) <= a[j]) && Dep(a, k) == a[j] + (k - j + 1) * S
}
// END SPEC

/* SKELETON · ClosedForm
  1. Induction on k. Job 0 is its own case: it starts a busy period. Name that witness with an
     assert of BusyFrom; the verifier does not find it.                                    R3, W1
  2. For k > 0, call the lemma at k - 1. The first ensures then follows by itself, for job 0
     too: nothing to write for it.                                                         R1, W1
  3. The second ensures at k - 1 says that some job starts a busy period that reaches job
     k - 1 (if there was a tie, more than one may). Give one such job a name.              R2, W1
  4. Which argument of Max wins? Split on it. On one side job k finds the server free, on the
     other it has to wait. Name a job that starts a busy period reaching k on each side: assert
     BusyFrom for it, with k as its last argument.                                     R3, R4, W1
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on
  this return path", one per ensures. Each of these leaves that error once, on the second
  ensures: only the recursive call; no assert for job 0; no assert on one side of the split.
  Without the recursive call: four errors, the first "cannot establish the existence of LHS
  values that satisfy the such-that predicate", at step 3.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} ClosedForm(a: seq<int>, k: nat)
  requires k < |a|
  ensures forall j: nat :: j <= k ==> Dep(a, k) >= a[j] + (k - j + 1) * S
  ensures exists j: nat :: j <= k && BusyFrom(a, j, k)
// END SPEC
{
  if k == 0 {
    assert BusyFrom(a, 0, 0);
  } else {
    ClosedForm(a, k - 1);
    var j: nat :| j <= k - 1 && BusyFrom(a, j, k - 1);
    if Dep(a, k - 1) <= a[k] {
      assert BusyFrom(a, k, k);
    } else {
      assert BusyFrom(a, j, k);
    }
  }
}

/* SKELETON · Departures
  1. Start with the empty sequence d and one running variable, free: the time at which the
     server is free again. One loop: for k := 0 to |a|.                                    R5, R6
  2. Invariants:
       d has one entry per job already replayed:   |d| == k                                    R5
       every entry written so far is right:        forall j :: 0 <= j < k ==> d[j] == …        R5
       what free is, in terms of Dep. There is no previous job when k == 0, so this one
         needs a guard.                                                                        R6
  3. Body: update free to job k's departure time by the recursion (job 0 is a case of its own:
     no job is ahead of it), then append it to d.                                          R6, W2
  4. After the loop: nothing to write.                                                         R5
  Checkpoints. The empty body (the stub): three errors, "a postcondition could not be proved on
  this return path" twice, and "out-parameter 'd', which is subject to definite-assignment rules,
  might be uninitialized at this return point". The loop with no invariants: the postcondition
  error twice. Without the invariant on free: one error, "this invariant could not be proved to
  be maintained by the loop", on the entries invariant. With its guard removed: two errors, "this
  loop invariant could not be proved on entry" and "value does not satisfy the subset constraints
  of 'nat'" (k - 1 is -1 when k == 0).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Departures(a: seq<int>) returns (d: seq<int>)
  ensures |d| == |a|
  ensures forall k: nat :: k < |a| ==> d[k] == Dep(a, k)
// END SPEC
{
  d := [];
  var free := 0;
  for k := 0 to |a|
    invariant |d| == k
    invariant forall j: nat :: j < k ==> d[j] == Dep(a, j)
    invariant k > 0 ==> free == Dep(a, k - 1)
  {
    free := (if k == 0 then a[0] else Max(a[k], free)) + S;
    d := d + [free];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Replay the log [0, 2, 20] by hand: the departures are 5, 10, 25. Job 0 starts a busy
    period that reaches job 1; job 2 starts its own. When does job k have to join a busy period
    of job k - 1, and when can it start a new one (R4)? For the method, the last departure is all
    the memory you need (R6).
H2. ClosedForm: induction on k (R1). Take the witness j for k - 1 out of the induction hypothesis
    with :| (R2). If Dep(a, k - 1) <= a[k], the witness for k is k itself, otherwise it is still j;
    assert BusyFrom for it (R3). W1 has the same plan with other witnesses. Departures: keep free
    equal to the departure time of job k - 1, once there is one (R6), and append in the same pass
    (R5); W2 has such a pair.
H3. var j: nat :| j <= k - 1 && BusyFrom(a, j, k - 1);  after the recursive call, then
    assert BusyFrom(a, k, k);  on one side and  assert BusyFrom(a, j, k);  on the other. For k == 0:
    assert BusyFrom(a, 0, 0);
    Departures: invariant k > 0 ==> free == Dep(a, k - 1)
    and in the body  free := (if k == 0 then a[0] else Max(a[k], free)) + S;
*/
