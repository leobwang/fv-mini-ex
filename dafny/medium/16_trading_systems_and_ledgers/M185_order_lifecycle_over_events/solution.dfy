// M185 | Order lifecycle over any event stream | 15-20 min | induction, {:induction false}, fold over a sequence, sequence extensionality, literal sequences, order lifecycle, FIX OrdStatus, trading systems
// GOAL
//   One order's life as the exchange reports it: the FIX OrdStatus/CumQty subset of the easy
//   problem E125 (dafny/easy/E125_order_status_transition; FIX is the message protocol between
//   brokers and exchanges). Ord(qty, cum, st): qty is the order size
//   in lots, cum the lots executed so far (FIX CumQty), st the status. PendingNew: sent, not yet
//   acknowledged; New: accepted, nothing filled; PartiallyFilled; and the terminal Filled,
//   Canceled, Rejected. Working(st) means New or PartiallyFilled. Events: Ack, Reject, Fill(q)
//   (q more lots executed) and Cancel (a cancel is confirmed). Step(o, e) is given in full (it is
//   E125's answer), and it ignores every event the exchange would not send in o's status.
//   Run(o, es) folds Step over the event stream es from the left: the order after every event of
//   es, in order. Good(o) is the bookkeeping invariant: qty > 0, cum <= qty, and cum fits the
//   status (0 before any fill, between 0 and qty when partially filled, qty when filled, below
//   qty when canceled, 0 when rejected). Prove, for EVERY event stream:
//     RunGood: from a Good order, Run stays Good, keeps qty, never lowers cum, and a terminal
//       order ignores the whole stream;
//     RunSplit: running a + b is running a, then b;
//     RaceAnywhere: the fill/cancel race. After any history p that leaves the order working,
//       a contra order that trades q lots against it (q <= the lots left; q = 0 is allowed,
//       and Step ignores such a fill) and a cancel request arrive together, and the exchange
//       may process them in either order; any events sfx may follow. Fill first: the order
//       ends terminal with q more lots executed. Cancel first: it ends terminal with no more
//       lots executed. Together with RunGood (a Good canceled order has cum < qty), every lot
//       is executed or canceled, never both, whatever happens afterwards.
//   RunGood and RunSplit carry {:induction false}: Dafny would prove RunGood by automatic
//   induction with an empty body (and RunSplit with only its two extensionality steps), and the
//   point is to write each induction yourself, as a recursive call. The decreases clauses are
//   given: the recursive call's order argument is the next state Step(o, es[0]), not a smaller
//   part of o, so the measure is the stream's length. The checker does not catch a helper lemma
//   that restates RunGood or RunSplit and leaves the induction to Dafny (no attribute, or an
//   explicit {:induction}); it reports PASS, but the exercise is skipped (see the Traps).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · RunGood
  1. Split on the stream: `if |es| > 0 { … }`. For the empty stream Run(o, es) is o, and every
     ensures holds with no step.
  2. Otherwise the first event es[0] happens first: Run(o, es) unfolds by itself to
     Run(Step(o, es[0]), es[1..]). One Step keeps Good, keeps qty, never lowers cum, and
     leaves a terminal order alone, all with no step: Step is given and unfolds by itself.
  3. The rest of the stream is the induction hypothesis: call RunGood at the NEXT state
     Step(o, es[0]) on es[1..] (not at o). Its requires Good(Step(o, es[0])) needs no step,
     and the frozen decreases |es| makes the call terminate.                                  R1, R2
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the call: five
  errors, "a postcondition could not be proved on this return path", at the `{` of the if.
  Two are on ensures Good(Run(o, es)), with related locations `0 < o.qty` and
  `o.cum <= o.qty` in Good's body (Dafny reports each failing conjunct); the others are on
  the qty half and the cum half of the second ensures, and on the terminal ensures. Calling
  RunGood(o, es[1..]) (the old state, a hypothesis about the wrong order) instead: again five,
  three on Good (the third related location is Good's PendingNew case) and the qty and cum
  halves.
*/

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

predicate Good(o: Ord) {
  0 < o.qty && o.cum <= o.qty &&
  match o.st
  case PendingNew => o.cum == 0
  case New => o.cum == 0
  case PartiallyFilled => 0 < o.cum < o.qty
  case Filled => o.cum == o.qty
  case Canceled => o.cum < o.qty
  case Rejected => o.cum == 0
}

lemma {:induction false} RunGood(o: Ord, es: seq<Ev>)
  requires Good(o)
  ensures Good(Run(o, es))
  ensures Run(o, es).qty == o.qty && o.cum <= Run(o, es).cum
  ensures Terminal(o.st) ==> Run(o, es) == o
  decreases |es|
// END SPEC
{
  if |es| > 0 {
    RunGood(Step(o, es[0]), es[1..]);
  }
}

/* SKELETON · RunSplit
  1. The same induction as RunGood, on a: `if |a| == 0 { … } else { … }`, and in the second
     branch the recursive call at the next state, RunSplit(Step(o, a[0]), a[1..], b), with b
     unchanged.                                                                                R1, W1
  2. Empty a: Run(o, a) is o, but Run(o, a + b) is about the sequence a + b, and the verifier
     does not know by itself that it is b. One extensionality step says so.                   R4
  3. Nonempty a: Run(o, a + b) unfolds to Run(Step(o, (a + b)[0]), (a + b)[1..]). The verifier
     knows (a + b)[0] == a[0] but not (a + b)[1..] == a[1..] + b: one extensionality step,
     before the call. Then the call's ensures is the goal, read at the next state.            R3
  Checkpoints (try each on a copy with tools/check-file <copy>). Without step 2: one error,
  "a postcondition could not be proved on this return path", on the ensures, reported at the
  `{` of `if |a| == 0 {`. Without the step-3 assert, without the call, or with the call at the
  old state RunSplit(o, a[1..], b): the same one error, reported at `} else {`.
*/

// BEGIN SPEC
lemma {:induction false} RunSplit(o: Ord, a: seq<Ev>, b: seq<Ev>)
  ensures Run(o, a + b) == Run(Run(o, a), b)
  decreases |a|
// END SPEC
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    // WHY: Run(o, a + b) unfolds to (a + b)[1..], which is not literally a[1..] + b.
    assert (a + b)[1..] == a[1..] + b;
    RunSplit(Step(o, a[0]), a[1..], b);
  }
}

/* SKELETON · RaceAnywhere
  No induction here: RunSplit and RunGood do the work on the unknown p and sfx.
  1. Name the state before the race, m := Run(o, p), and call RunGood(o, p): Good(m). The
     requires give only that m is working with q <= m.qty - m.cum; Good(m) adds qty > 0 and
     the cum the status needs.                                                                W3
  2. History Fill(q), Cancel. Split the stream the way + groups it, (p + [Fill(q), Cancel])
     + sfx: RunSplit(o, p + [Fill(q), Cancel], sfx), then RunSplit(o, p, [Fill(q), Cancel]).
     Now Run(o, p + [Fill(q), Cancel] + sfx) is Run(Run(m, [Fill(q), Cancel]), sfx).          W2
  3. Run(m, [Fill(q), Cancel]) is two Steps, and the verifier unfolds only one by itself.
     Give it the second as a stepping stone: an assert that the run of the one-event tail
     [Cancel], from the middle state Step(m, Fill(q)), is one Step of that state.             R5
  4. The state after both events, t = Run(m, [Fill(q), Cancel]), is terminal and Good, so
     RunGood(t, sfx) (the terminal clause) says sfx changes nothing. Its requires Good(t)
     needs no step after steps 1 and 3.                                                       W3
  5. History Cancel, Fill(q): the same steps 2–4 with the two events swapped.
  Checkpoints (try each on a copy with tools/check-file <copy>). Without step 1's call
  RunGood(o, p) (keep the var m line, which later steps use): "a precondition for this call
  could not be proved" at the first history's RunGood call, twice,
  with related locations `0 < o.qty` and the Canceled case `o.cum < o.qty` in Good's body
  (q may be 0, and then the order is canceled with m's cum). Without step 3 in the first
  history: five errors. Three are that precondition error at the history's RunGood call
  (related locations: Good's PendingNew, New and Filled cases), and two are "a postcondition
  could not be proved on this return path", on the first history's Terminal ensures and on
  `Run(o, p + [Fill(q), Cancel] + sfx).cum == Run(o, p).cum + q`. Without step 4, or without
  either RunSplit call of step 2, in the first history: those two postcondition errors only.
  Splitting the other way, RunSplit(o, p, [Fill(q), Cancel] + sfx) then RunSplit(m,
  [Fill(q), Cancel], sfx): the same two postcondition errors (see the Traps on grouping).
*/

// BEGIN SPEC
lemma RaceAnywhere(o: Ord, p: seq<Ev>, q: nat, sfx: seq<Ev>)
  requires Good(o)
  requires Working(Run(o, p).st)
  requires q <= Run(o, p).qty - Run(o, p).cum
  ensures Terminal(Run(o, p + [Fill(q), Cancel] + sfx).st)
  ensures Run(o, p + [Fill(q), Cancel] + sfx).cum == Run(o, p).cum + q
  ensures Terminal(Run(o, p + [Cancel, Fill(q)] + sfx).st)
  ensures Run(o, p + [Cancel, Fill(q)] + sfx).cum == Run(o, p).cum
// END SPEC
{
  var m := Run(o, p);
  RunGood(o, p);
  // Fill(q) first, then Cancel.
  RunSplit(o, p + [Fill(q), Cancel], sfx);
  RunSplit(o, p, [Fill(q), Cancel]);
  // WHY: Run unfolds one level by itself; the stepping stone gives the second.
  assert Run(Step(m, Fill(q)), [Cancel]) == Step(Step(m, Fill(q)), Cancel);
  RunGood(Run(m, [Fill(q), Cancel]), sfx);
  // Cancel first, then Fill(q): the fill arrives too late and is ignored.
  RunSplit(o, p + [Cancel, Fill(q)], sfx);
  RunSplit(o, p, [Cancel, Fill(q)]);
  assert Run(Step(m, Cancel), [Fill(q)]) == Step(Step(m, Cancel), Fill(q));
  RunGood(Run(m, [Cancel, Fill(q)]), sfx);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RunGood and RunSplit are inductions on the stream, written as a recursive lemma call at the
    next state (R1). RunSplit also needs the two extensionality steps of W1 (R3, R4).
    RaceAnywhere has no induction: split the stream with RunSplit (W2), unfold the two race
    events (R5), and let RunGood absorb the suffix (W3).
H2. RunGood: `if |es| > 0 { <call> }`. RunSplit: W1 with Run for Total, where the call moves the
    order on to Step(o, a[0]). RaceAnywhere, per history: two RunSplit calls (the longer prefix
    first), one stepping-stone assert, one RunGood call at the terminal state; and RunGood(o, p)
    once, at the top.
H3. RunGood: the whole body is `if |es| > 0 { RunGood(Step(o, es[0]), es[1..]); }`.
    RunSplit: `assert a + b == b;` when a is empty; otherwise
      assert (a + b)[1..] == a[1..] + b;  RunSplit(Step(o, a[0]), a[1..], b);
    RaceAnywhere, the first history (after m := Run(o, p); RunGood(o, p);):
      RunSplit(o, p + [Fill(q), Cancel], sfx);  RunSplit(o, p, [Fill(q), Cancel]);
      assert Run(Step(m, Fill(q)), [Cancel]) == Step(Step(m, Fill(q)), Cancel);
      RunGood(Run(m, [Fill(q), Cancel]), sfx);
*/
