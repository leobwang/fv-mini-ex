// H112 | Order-state reconciliation under reordered reports | 45-90 min | witness extraction with :|, forall statement, generalized induction hypothesis, sequence extensionality, {:induction false}, lexicographic order, channel model, membership transfer, milestones, order lifecycle, FIX OrdStatus, trading systems
// GOAL
//   The client side of E125's order lifecycle. FIX is the message protocol between brokers and
//   exchanges. After every event on an order the exchange sends the client an execution report
//   that carries the order's whole state Ord(qty, cum, st): qty is the order size in lots, cum
//   the lots executed so far (FIX CumQty: cumulative, not the size of the last fill), st the
//   status (FIX OrdStatus): PendingNew (sent, not yet acknowledged), New, PartiallyFilled, and
//   the terminal Filled, Canceled, Rejected. Step(o, e) is E125's frozen exchange semantics
//   (events Ack, Reject, Fill(q), Cancel; an event the exchange would not act on leaves the
//   order unchanged), and Run(o, es) applies the event stream es to o, front first: the
//   exchange's final state. Reports(o, es) is the exchange's log: report i is the state after
//   the first i + 1 events, Run(o, es[..i + 1]) (an ignored event repeats the current state).
//   Channel model: reorder + duplicate with no loss. The client receives rx: every report in
//   rx is a copy of one in the log (none is corrupted) and every logged report arrives at least
//   once (none is lost), in any order and any number of times: forall r :: r in rx <==> r in
//   Reports(o, es). The client starts from the order it sent, o, and folds Merge over rx, front
//   first, with Apply: its view after the first k reports is Apply(o, rx[..k]).
//   Write Merge(v, r), the client's view after report r arrives at view v. The tests
//   LateReports (a report older than the view changes nothing: a late fill report after the
//   cancel report, a stale partial fill) and NewerReports pin it on the classic races. Prove:
//     Reconcile: after all of rx the view is the exchange's final state Run(o, es), whatever
//       the order and the duplicates;
//     PrefixView: at every point k on the way, the view is o or a report the exchange really
//       sent (never a made-up state), it never shows more lots executed than the exchange
//       did, and once it is terminal it already is the final state (the client may act on a
//       terminal report at once);
//     ViewMonotone: for ANY received sequence, the view's cum never goes down.
//   Newer(r, v), "state r comes after state v", is yours to define: a precedence of states of
//   your own (not FIX's OrdStatus precedence table, which ranks statuses for another purpose).
//   The milestones are stated with it. RunSplit, Forward, ApplySplit and ApplyIn carry
//   {:induction false}: without it Dafny's automatic induction proves Forward and ApplyIn with
//   an empty body and the two split lemmas with only their extensionality steps, and the point
//   is to write each recursive call yourself (deleting the attribute is allowed, and skips only
//   those calls; LogUpTo and Reconcile are not inductions and need their steps either way).
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Status = PendingNew | New | PartiallyFilled | Filled | Canceled | Rejected
datatype Ord = Ord(qty: nat, cum: nat, st: Status)
datatype Ev = Ack | Reject | Fill(q: nat) | Cancel

predicate Working(s: Status) { s == New || s == PartiallyFilled }
predicate Terminal(s: Status) { s == Filled || s == Canceled || s == Rejected }

function Step(o: Ord, e: Ev): Ord
{
  match e
  case Ack => if o.st != PendingNew then o else o.(st := New)
  case Reject => if o.st != PendingNew then o else o.(st := Rejected)
  case Fill(q) =>
    if !Working(o.st) || q == 0 || q > o.qty - o.cum then o
    else o.(cum := o.cum + q, st := if o.cum + q == o.qty then Filled else PartiallyFilled)
  case Cancel => if !Working(o.st) then o else o.(st := Canceled)
}

function Run(o: Ord, es: seq<Ev>): Ord
  decreases |es|
{
  if |es| == 0 then o else Run(Step(o, es[0]), es[1..])
}

function Reports(o: Ord, es: seq<Ev>): seq<Ord>
{
  seq(|es|, i requires 0 <= i < |es| => Run(o, es[..i + 1]))
}

function Apply(v: Ord, rx: seq<Ord>): Ord
  decreases |rx|
{
  if |rx| == 0 then v else Apply(Merge(v, rx[0]), rx[1..])
}
// END SPEC

/* SKELETON · Newer
  Newer is yours: no frozen line mentions it. Merge and the milestones use it.
  1. Two keys, as in R1: cum first (more lots executed is later), then, at equal cum, a
     precedence of statuses. A status is not a number: write the precedence as a helper
     Rank(s: Status): nat, a match with one case per status and no `case _`.                  R1
  2. Choose the ranks so that every Step that changes the order raises the pair (cum, Rank):
     a Fill raises cum; Ack, Reject and Cancel keep cum, so their new status must rank above
     the old one. One run never reaches two terminal statuses, so they may share a rank.
  3. Keep it strict on the last key (> on the rank, never >=). Not for duplicates: Merge keeps
     the view on a copy either way. It is for your fold lemma, which ranges over all states,
     where two different states can tie (Filled and Canceled at equal cum); a strict Newer
     never lets one replace the other. Transitivity and asymmetry then need no step (R1).
  Checkpoints (try each on a copy with tools/check-file <copy>), with every other body from a
  finished solution. Newer by cum alone, a Rank with PendingNew and New equal, or one with
  Canceled equal to PartiallyFilled: two errors, "a postcondition could not be proved on this
  return path". One is at NewerReports' {}, on the race the order misses (the Cancel at equal
  cum, Merge(Ord(10, 4, PartiallyFilled), Ord(10, 4, Canceled)), or for the Ack,
  Merge(Ord(10, 0, PendingNew), Ord(10, 0, New))). The other is at Forward's `if |es| > 0 {`,
  on its first ensures: a Step that changes the order without making it Newer. The rank
  compared with >= instead of >: one error, "a precondition for this call could not be
  proved" at the recursive call of the fold lemma you write for Reconcile (related location:
  its "target still to come" requires): two different states of equal rank replace each other.
  The frozen tests still pass (within one run no two different states share cum and rank), so
  >= is not a wrong Merge; it only blocks the suggested proof.
*/

function Rank(s: Status): nat
{
  match s
  case PendingNew => 0
  case New => 1
  case PartiallyFilled => 2
  case Filled => 3
  case Canceled => 3
  case Rejected => 3
}

predicate Newer(r: Ord, v: Ord)
{
  r.cum > v.cum || (r.cum == v.cum && Rank(r.st) > Rank(v.st))
}

/* SKELETON · Merge
  1. The report replaces the view only when it is newer; otherwise (stale, or a copy of the
     view) the view stays. No match is needed: Newer decides.                                 R1
  Checkpoints (try each on a copy with tools/check-file <copy>). "Last report wins" (the body
  r): three errors. "A postcondition could not be proved on this return path" at LateReports'
  {} (the late PartiallyFilled report after Canceled) and at ApplyIn's `if |rs| > 0 {` (its
  second ensures), and "a precondition for this call could not be proved" at your fold lemma's
  recursive call (its "target still to come" requires). The stub v: NewerReports' {} instead
  of LateReports', and the same precondition error. Taking r on a tie (keep v only when v is
  Newer than r): ApplyIn's second ensures alone. The tests pass; the milestone as stated
  wants the view kept unless the report is Newer, so keep it, or change the milestone.
*/

// BEGIN SPEC
function Merge(v: Ord, r: Ord): Ord
// END SPEC
{
  if Newer(r, v) then r else v
}

// BEGIN SPEC
lemma LateReports()
  ensures Merge(Ord(10, 4, Canceled), Ord(10, 4, PartiallyFilled)) == Ord(10, 4, Canceled)
  ensures Merge(Ord(10, 6, PartiallyFilled), Ord(10, 4, PartiallyFilled)) == Ord(10, 6, PartiallyFilled)
  ensures Merge(Ord(10, 10, Filled), Ord(10, 4, PartiallyFilled)) == Ord(10, 10, Filled)
  ensures Merge(Ord(10, 0, New), Ord(10, 0, PendingNew)) == Ord(10, 0, New)
  ensures Merge(Ord(10, 4, PartiallyFilled), Ord(10, 4, PartiallyFilled)) == Ord(10, 4, PartiallyFilled)
{}

lemma NewerReports()
  ensures Merge(Ord(10, 4, PartiallyFilled), Ord(10, 4, Canceled)) == Ord(10, 4, Canceled)
  ensures Merge(Ord(10, 4, PartiallyFilled), Ord(10, 6, PartiallyFilled)) == Ord(10, 6, PartiallyFilled)
  ensures Merge(Ord(10, 4, PartiallyFilled), Ord(10, 10, Filled)) == Ord(10, 10, Filled)
  ensures Merge(Ord(10, 0, PendingNew), Ord(10, 0, New)) == Ord(10, 0, New)
  ensures Merge(Ord(10, 0, PendingNew), Ord(10, 0, Rejected)) == Ord(10, 0, Rejected)
  ensures Merge(Ord(10, 0, New), Ord(10, 0, Canceled)) == Ord(10, 0, Canceled)
{}
// END SPEC

/* SKELETON · RunSplit
  M185's lemma, unchanged: running a + b is running a, then b.
  1. Induction on a, at the next state, with b unchanged. Each branch needs one
     extensionality step first: the empty a + b is b; a nonempty (a + b)[1..] is a[1..] + b. R4
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the first step: "a
  postcondition could not be proved on this return path" at `if |a| == 0 {`. Without the
  second, or without the call: the same error at `} else {`.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} RunSplit(o: Ord, a: seq<Ev>, b: seq<Ev>)
  ensures Run(o, a + b) == Run(Run(o, a), b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    RunSplit(Step(o, a[0]), a[1..], b);
  }
}

/* SKELETON · Forward
  The exchange never goes back: its final state is o or Newer than o, and a terminal o is
  final.
  1. Induction on es, at the next state, as in M185. No step for the rest: one Step leaves o
     unchanged or Newer (this is where Newer's design is checked against Step), and
     transitivity joins o, the next state and Run(o, es) by itself.                          R1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the call: two errors,
  "a postcondition could not be proved on this return path", at `if |es| > 0 {`, one per
  ensures. The call at the old state, on es[1..]: the first of them.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} Forward(o: Ord, es: seq<Ev>)
  ensures o == Run(o, es) || Newer(Run(o, es), o)
  ensures Terminal(o.st) ==> Run(o, es) == o
  decreases |es|
{
  if |es| > 0 {
    Forward(Step(o, es[0]), es[1..]);
  }
}

/* SKELETON · LogUpTo
  Every report is the final state or older, and a terminal report is the final state. No
  induction: each report is a state on the way, so the rest of the stream runs from it.
  1. A forall statement over the reports, with both ensures. In its body, name the index of
     the report with a such-that statement.                                                  W1, R2
  2. Split es right after the events that produced the report (one extensionality step,
     R4), and call RunSplit there: Run(o, es) is the rest of the stream run from the report.
     Then Forward at the report, on the rest.                                                 R4
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the extensionality
  step, without RunSplit, or without Forward (or Forward at o instead of at the report): two
  errors, "possible violation of postcondition of forall statement", one per ensures of the
  forall statement.
*/

// MILESTONE (optional: change or delete)
lemma LogUpTo(o: Ord, es: seq<Ev>)
  ensures forall r :: r in Reports(o, es) ==> r == Run(o, es) || Newer(Run(o, es), r)
  ensures forall r :: r in Reports(o, es) && Terminal(r.st) ==> r == Run(o, es)
{
  forall r | r in Reports(o, es)
    ensures r == Run(o, es) || Newer(Run(o, es), r)
    ensures Terminal(r.st) ==> r == Run(o, es)
  {
    var i :| 0 <= i < |es| && Reports(o, es)[i] == r;
    assert es == es[..i + 1] + es[i + 1..];
    RunSplit(o, es[..i + 1], es[i + 1..]);
    Forward(r, es[i + 1..]);
  }
}

/* SKELETON · ApplySplit
  RunSplit for the client's fold: Apply over a + b is Apply over a, then over b.
  1. The same induction as RunSplit, at the next view, with the same two extensionality
     steps.                                                                                   R4
  Checkpoints (try each on a copy with tools/check-file <copy>). As RunSplit: without the
  first step, the error at `if |a| == 0 {`; without the second, without the call, or with the
  call at the old view: at `} else {`.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} ApplySplit(v: Ord, a: seq<Ord>, b: seq<Ord>)
  ensures Apply(v, a + b) == Apply(Apply(v, a), b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[1..] == a[1..] + b;
    ApplySplit(Merge(v, a[0]), a[1..], b);
  }
}

/* SKELETON · ApplyIn
  The fold ends at its start view or at one of the values it read, and never goes back.
  1. Induction on rs, at the next view. No step for the rest: Merge returns one of its two
     arguments, a member of rs[1..] is a member of rs, and Newer is transitive.               R7
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the call, or with
  the call at the old view: two errors, "a postcondition could not be proved on this return
  path", at `if |rs| > 0 {`, one per ensures.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} ApplyIn(v: Ord, rs: seq<Ord>)
  ensures Apply(v, rs) == v || Apply(v, rs) in rs
  ensures Apply(v, rs) == v || Newer(Apply(v, rs), v)
  decreases |rs|
{
  if |rs| > 0 {
    ApplyIn(Merge(v, rs[0]), rs[1..]);
  }
}

/* SKELETON · Reconcile
  Reconcile is not an induction as stated: after one Merge the view is no longer o, the start
  of es. Write your own lemma about Apply alone first (no milestone states it).
  1. State it for ANY start view v, any received sequence rs and any target f, with ensures
     Apply(v, rs) == f and three requires, each of which the fold must keep at the next view
     (R5, R6): the view is f or older; every member of rs is f or older; f is the view
     already or still to come in rs. Prove it by induction on rs, at the next view; the
     requires at the next view need no step (R7: a member of rs other than rs[0] is in
     rs[1..]). Dafny's automatic induction does not find this one: the call is needed with
     or without {:induction false}.                                                          R5, R6, R7
  2. In Reconcile: Forward(o, es) gives the first requires and LogUpTo(o, es) the second
     (v = o, f = Run(o, es)); the channel requires moves the forall from the log to rx with
     no step.                                                                                R7
  3. The third: with no events Run(o, es) is o. Otherwise it is the last report: rewrite
     es[..|es|] to es (R4), and put the term at index |es| - 1 into the proof (R2); then the
     channel requires puts it in rx. Guard this by |es| > 0.                                 R2, R4
  4. Call your lemma at o, rx and Run(o, es).
  Checkpoints (try each on a copy with tools/check-file <copy>). Without LogUpTo, or without
  Forward: one error, "a precondition for this call could not be proved" at your lemma's call
  (related location: the members requires, or the view requires). Without the R4 step: an
  "assertion might not hold" on the index step. Without the index step: the precondition
  error on the "still to come" requires. Step 3 unguarded: "index out of range" and "assertion
  might not hold", both on the index step. Without the call: "a postcondition could not be
  proved on this return path". In your lemma: without the
  recursive call, "a postcondition could not be proved on this return path" at `if |rs| > 0 {`;
  the call at the old view, that error and "a precondition for this call could not be
  proved" (the "still to come" requires); without the "still to come" requires, the same
  postcondition error; without the members requires, the precondition error on the view
  requires.
*/

lemma {:induction false} Reaches(v: Ord, rs: seq<Ord>, f: Ord)
  requires v == f || Newer(f, v)
  requires forall r :: r in rs ==> r == f || Newer(f, r)
  requires v == f || f in rs
  ensures Apply(v, rs) == f
  decreases |rs|
{
  if |rs| > 0 {
    Reaches(Merge(v, rs[0]), rs[1..], f);
  }
}

// BEGIN SPEC
lemma Reconcile(o: Ord, es: seq<Ev>, rx: seq<Ord>)
  requires forall r :: r in rx <==> r in Reports(o, es)
  ensures Apply(o, rx) == Run(o, es)
// END SPEC
{
  LogUpTo(o, es);
  Forward(o, es);
  if |es| > 0 {
    assert es[..|es|] == es;
    assert Reports(o, es)[|es| - 1] == Run(o, es);
  }
  Reaches(o, rx, Run(o, es));
}

/* SKELETON · PrefixView
  No induction and no new entry: milestone calls on the prefix rx[..k].
  1. ApplyIn on the prefix: the view is o or a member of rx[..k], so of rx (R7), so of the
     log by the channel requires, with no step.                                             R7
  2. LogUpTo and Forward: o and every report are at most Run(o, es), and a terminal one is
     Run(o, es). Newer's first key is cum, so "at most" gives the cum bound with no step.    R1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the ApplyIn call, or
  with it on rx instead of the prefix: one error, "a postcondition could not be proved on this
  return path", on the first ensures. Without LogUpTo, or without Forward: two, on the second
  and third ensures.
*/

// BEGIN SPEC
lemma PrefixView(o: Ord, es: seq<Ev>, rx: seq<Ord>, k: nat)
  requires forall r :: r in rx <==> r in Reports(o, es)
  requires k <= |rx|
  ensures Apply(o, rx[..k]) == o || Apply(o, rx[..k]) in Reports(o, es)
  ensures Apply(o, rx[..k]).cum <= Run(o, es).cum
  ensures Terminal(Apply(o, rx[..k]).st) ==> Apply(o, rx[..k]) == Run(o, es)
// END SPEC
{
  ApplyIn(o, rx[..k]);
  LogUpTo(o, es);
  Forward(o, es);
}

/* SKELETON · ViewMonotone
  No channel here: any rx at all.
  1. Write the longer prefix as the shorter one followed by the slice between them (one
     extensionality step), and split the fold there with ApplySplit.                         R4
  2. ApplyIn from the view after j, on that slice: the later view is the earlier one or Newer,
     and Newer's first key is cum.                                                           R1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without any one of the three
  lines: one error, "a postcondition could not be proved on this return path".
*/

// BEGIN SPEC
lemma ViewMonotone(o: Ord, rx: seq<Ord>, j: nat, k: nat)
  requires j <= k <= |rx|
  ensures Apply(o, rx[..j]).cum <= Apply(o, rx[..k]).cum
// END SPEC
{
  assert rx[..k] == rx[..j] + rx[j..k];
  ApplySplit(o, rx[..j], rx[j..k]);
  ApplyIn(Apply(o, rx[..j]), rx[j..k]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Design Newer first (R1): cum, then a precedence of statuses that every changing Step
    raises; Merge keeps the newer of view and report. Forward and ApplyIn are one recursive
    call each. LogUpTo is a forall statement with a named index (W1). Reconcile needs a fold
    lemma of your own, stated at any view (R5) with requires the fold keeps (R6).
H2. Rank: PendingNew lowest, then New, then PartiallyFilled, and the three terminal statuses
    equal and above all of them. LogUpTo, for report i: es is es[..i + 1] + es[i + 1..], then
    RunSplit there and Forward from the report. Reconcile: LogUpTo, Forward, the last report
    (index |es| - 1) when es is nonempty, then your lemma at o, rx, Run(o, es).
H3. Your lemma:  lemma {:induction false} Reaches(v: Ord, rs: seq<Ord>, f: Ord)
                   requires v == f || Newer(f, v)
                   requires forall r :: r in rs ==> r == f || Newer(f, r)
                   requires v == f || f in rs
                   ensures Apply(v, rs) == f
    Its body, and every milestone's induction: the call at the next view or state, under
    `if |rs| > 0`. LogUpTo's forall body: var i :| 0 <= i < |es| && Reports(o, es)[i] == r;
    Reconcile's last report: assert es[..|es|] == es; assert Reports(o, es)[|es| - 1] == Run(o, es);
*/
