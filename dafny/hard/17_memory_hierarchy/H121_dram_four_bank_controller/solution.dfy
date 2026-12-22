// H121 | Four-bank DRAM controller timing | 90-120 min | ghost datatype field, per-bank summary predicate, forall statement, set comprehension, subset cardinality by induction, witness for a negated forall, splitting a proof into lemmas, optimality postcondition, milestones, cycle counter, DRAM timing, memory hierarchy
// GOAL
//   A DRAM rank is a set of memory chips that share one command bus. It has banks, and a bank
//   is an array of rows: ACT(b, row) (activate) opens one row of bank b, RD(b) reads from the
//   open row, and PRE(b) (precharge) closes it. Time is a nat cycle counter, with at most one
//   command per cycle. The rules are a subset of the timing tables of JEDEC (the body that
//   publishes the DRAM standards): NB = 4 banks of NR = 8 rows, the commands ACT, RD and PRE
//   only, and five timing rules, in scaled-down cycle counts, not real DDR4/HBM values (DDR4: PC
//   main memory; HBM: the stacked memory on GPUs). Per bank: tRCD = 4 (an ACT to a later RD of
//   that bank), tRAS = 8 (an ACT to a later PRE), tRP = 4 (a PRE to a later ACT). Rank-wide:
//   tRRD = 2 (two ACTs; JEDEC states it for different banks, and this model applies it to any
//   two, which costs nothing: two ACTs to one bank are already tRAS + tRP = 12 apart) and
//   tFAW = 10 (four-activate window: at most 4 ACTs in any tFAW consecutive cycles).
//   A trace is the sequence of commands issued so far, each Issued(t, cmd) stamped with its
//   cycle t. OpenAfter(tr, b): bank b's open row after replaying tr from all banks closed
//   (Option: None when closed; the file defines its own, there is no standard library).
//   Fits(tr, x): x is state-legal for its bank (StateOK: ACT needs a closed bank, RD and PRE an
//   open row), later than every command in tr, and obeys each per-bank rule against EVERY
//   earlier command to its bank. BanksLegal(tr): every command fits the ones before it.
//   ActTimes(tr): the cycles of tr's ACTs, any bank, oldest first. ActsIn(acts, w): the
//   positions k of the ACTs with w <= acts[k] < w + tFAW (|S| below is the size of a set S).
//   RankOK(acts): any two ACTs are at least tRRD apart, and no window holds more than 4.
//   Legal(tr): BanksLegal(tr) and RankOK(ActTimes(tr)).
//   The controller Ctl(banks, lastCmd, last4, trace) has a register Bank(lastAct, lastPre,
//   open) per bank (the cycles of its last ACT and last PRE, and its open row), the cycle of the
//   last command, last4 (up to four of the most recent ACT cycles, oldest first), and a GHOST
//   trace of every command issued (specs may read it, compiled code may not). At power-up all
//   four banks are Bank(0, 0, None), last4 and the trace are empty, and lastCmd is tRP: the
//   first command comes at cycle tRP + 1 or later, so the tRP bound counted from lastPre = 0
//   never delays it.
//   1. Write Valid(c) (a ghost predicate, E046): the registers summarize the trace. ValidInit
//      (frozen, empty body) checks the power-up controller. Two parts of Valid are holes of
//      their own above it: BankSummary (one bank's register) and RankSummary (last4).
//   2. Write Issue(c, cmd): issue cmd (its bank's open register allows it) at the EARLIEST
//      cycle t after lastCmd at which the trace with Issued(t, cmd) appended is Legal (E128's
//      optimality), and return the new registers.
//   Next (above Issue) is part of Issue's code: the new registers, as a function. The five lemmas
//   marked MILESTONE lead from Valid to Issue. SubCard and Window carry {:induction false}, which
//   turns off Dafny's automatic induction, so the recursive call is yours to write.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, or uncomment
//   its probes where it has no step, and see what the verifier says).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Valid and Issue below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const tRCD := 4
const tRAS := 8
const tRP := 4
const tRRD := 2
const tFAW := 10

const NB: int := 4
const NR: int := 8
type BankId = b: int | 0 <= b < NB
type Row = r: int | 0 <= r < NR

datatype Option<T> = None | Some(val: T)
datatype Cmd = ACT(b: BankId, row: Row) | RD(b: BankId) | PRE(b: BankId)
datatype Issued = Issued(t: nat, cmd: Cmd)

// The open row of bank b after replaying tr from all banks closed.
ghost function OpenAfter(tr: seq<Issued>, b: BankId): Option<Row>
  decreases |tr|
{
  if tr == [] then None
  else if tr[|tr| - 1].cmd.b != b then OpenAfter(tr[..|tr| - 1], b)
  else match tr[|tr| - 1].cmd
    case ACT(_, r) => Some(r)
    case RD(_) => OpenAfter(tr[..|tr| - 1], b)
    case PRE(_) => None
}

// ACT needs a closed bank; RD and PRE need an open row.
ghost predicate StateOK(open: Option<Row>, cmd: Cmd)
{
  match cmd
  case ACT(_, _) => open.None?
  case RD(_) => open.Some?
  case PRE(_) => open.Some?
}

// x may follow tr: state-legal for its bank, later than every earlier command, and each
// same-bank timing rule against EVERY earlier command to that bank.
ghost predicate Fits(tr: seq<Issued>, x: Issued)
{
  && StateOK(OpenAfter(tr, x.cmd.b), x.cmd)
  && (forall i :: 0 <= i < |tr| ==> tr[i].t < x.t)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == x.cmd.b && tr[i].cmd.ACT? && x.cmd.RD? ==> x.t >= tr[i].t + tRCD)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == x.cmd.b && tr[i].cmd.ACT? && x.cmd.PRE? ==> x.t >= tr[i].t + tRAS)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == x.cmd.b && tr[i].cmd.PRE? && x.cmd.ACT? ==> x.t >= tr[i].t + tRP)
}

// Every command fits the commands before it.
ghost predicate BanksLegal(tr: seq<Issued>)
  decreases |tr|
{
  tr == [] || (BanksLegal(tr[..|tr| - 1]) && Fits(tr[..|tr| - 1], tr[|tr| - 1]))
}

// The issue cycles of the ACTs in tr, any bank, oldest first.
ghost function ActTimes(tr: seq<Issued>): seq<nat>
  decreases |tr|
{
  if tr == [] then []
  else ActTimes(tr[..|tr| - 1]) + (if tr[|tr| - 1].cmd.ACT? then [tr[|tr| - 1].t] else [])
}

// The positions of the ACTs that fall in the window of tFAW cycles starting at cycle w.
ghost function ActsIn(acts: seq<nat>, w: int): set<int>
{
  set k | 0 <= k < |acts| && w <= acts[k] < w + tFAW
}

// Rank-wide ACT rules: any two ACTs at least tRRD apart; at most 4 ACTs in any tFAW window.
ghost predicate RankOK(acts: seq<nat>)
{
  && (forall i, j :: 0 <= i < j < |acts| ==> acts[j] >= acts[i] + tRRD)
  && (forall w: int :: |ActsIn(acts, w)| <= 4)
}

ghost predicate Legal(tr: seq<Issued>)
{
  BanksLegal(tr) && RankOK(ActTimes(tr))
}

// One bank's registers; the controller: four banks, the last command's cycle, up to four of the
// most recent ACT cycles, and the ghost trace of every command issued.
datatype Bank = Bank(lastAct: nat, lastPre: nat, open: Option<Row>)
type Banks = s: seq<Bank> | |s| == NB witness [Bank(0, 0, None), Bank(0, 0, None), Bank(0, 0, None), Bank(0, 0, None)]
datatype Ctl = Ctl(banks: Banks, lastCmd: nat, last4: seq<nat>, ghost trace: seq<Issued>)
// END SPEC

/* SKELETON · Valid
  Write Issue's code first (its SKELETON, steps 1 and 2): a missing line of Valid then shows up as
  an error in Issue's lemmas. Valid and its two parts are lists of conjuncts, && one per line.
  Each line must hold at power-up (ValidInit) and survive every command.
  1. BankSummary(tr, b, k): register k summarizes the commands to bank b in tr. M205's Valid
     for one bank, with tr[i].cmd.b == b in every trace binder's guard. Five lines:      M205
       the open register is OpenAfter(tr, b);
       two bound lines: every ACT to b is at or before k.lastAct, every PRE to b at or before
       k.lastPre (forall i :: 0 <= i < |tr| && tr[i].cmd.b == b && … ==> …; trace indices are
       ints, so these binders need no type);
       two witness lines (exists i :: 0 <= i < |tr| && tr[i] == Issued(…)): an open bank has
       its ACT at cycle k.lastAct in tr; the other is for the PRE. Which closed banks have one?
       ValidInit must still verify.
  2. RankSummary(acts, l4): M206's Valid without ActsOK (Legal already holds the pairwise
     tRRD line), plus the tFAW index form. Three lines: the index form (forall i :: 0 <= i &&
     i + 4 < |acts| ==> …: Legal gives the window form, the index form is what last4 can
     check), the length of l4, and l4 as one suffix slice of acts, in that order (the length
     makes the slice well-formed).                                                      M206
  3. Valid(c): six lines.
       Legal(c.trace);
       every bank: forall b: BankId :: BankSummary(c.trace, b, c.banks[b]). Give the binder
       its type: BankId makes c.banks[b] a legal index and the forall statement of R1 match;
       RankSummary(ActTimes(c.trace), c.last4), as ONE line: with its three lines written out
       here instead, NextValid's proof cost nine times as much;
       two bound lines: every command in the trace, and every entry of ActTimes(c.trace), is
       at or before c.lastCmd;
       one more line, about lastCmd alone. Find it from the failing proof: a cycle u after
       lastCmd must clear the tRP bound counted from lastPre = 0.
  Checkpoints (with the solution's Issue and lemmas; your own may report elsewhere). Valid =
  true: nineteen errors, in the TooEarly lemmas, NextValid and Issue. Without the line about
  lastCmd alone: one error, "a precondition for this call could not be proved" at TooEarly's
  call of BankLate (related location: requires … && tRP <= x.t). Without the trace bound line:
  the same message twice, at NextValid's calls of BankFits and Bounds. Without the ActTimes
  bound line: the same message at the tFAW case's SubCard call (requires A <= B) and at the
  Bounds call. In BankSummary: without the lastAct (or the lastPre) bound line, "a postcondition
  could not be proved on this return path" at BankFits's ensures Fits(tr, x), related location
  the tRCD and tRAS lines (or the tRP line) of Fits; without either witness line, one error at
  BankLate's ensures !Fits(tr, x); the PRE witness for every closed bank (no lastPre != 0): one
  error at ValidInit's ensures, related location your forall-banks line. In RankSummary: without
  the index form, "a precondition for this call could not be proved" at RankStep's call of
  Window, related location Window's tFAW requires, and "Verification of 'TooEarly' timed out
  after 30 seconds"; the suffix line above the length line: "lower bound out of range" on the
  slice.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// Part of Valid: a hole (write its body). Change it or delete it as you like.
// Register k summarizes the commands to bank b in tr.
ghost predicate BankSummary(tr: seq<Issued>, b: BankId, k: Bank)
{
  && k.open == OpenAfter(tr, b)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == b && tr[i].cmd.ACT? ==> tr[i].t <= k.lastAct)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == b && tr[i].cmd.PRE? ==> tr[i].t <= k.lastPre)
  && (k.open.Some? ==> exists i :: 0 <= i < |tr| && tr[i] == Issued(k.lastAct, ACT(b, k.open.val)))
  && (k.open.None? && k.lastPre != 0 ==> exists i :: 0 <= i < |tr| && tr[i] == Issued(k.lastPre, PRE(b)))
}

// Part of Valid: a hole (write its body). Change it or delete it as you like.
// last4 summarizes the ACT history acts.
ghost predicate RankSummary(acts: seq<nat>, l4: seq<nat>)
{
  && (forall i :: 0 <= i && i + 4 < |acts| ==> acts[i + 4] >= acts[i] + tFAW)
  && |l4| == (if |acts| < 4 then |acts| else 4)
  && l4 == acts[|acts| - |l4|..]
}

// BEGIN SPEC
ghost predicate Valid(c: Ctl)
// END SPEC
{
  && Legal(c.trace)
  && (forall b: BankId :: BankSummary(c.trace, b, c.banks[b]))
  && RankSummary(ActTimes(c.trace), c.last4)
  && (forall i :: 0 <= i < |c.trace| ==> c.trace[i].t <= c.lastCmd)
  && (forall i :: 0 <= i < |ActTimes(c.trace)| ==> ActTimes(c.trace)[i] <= c.lastCmd)
  && tRP <= c.lastCmd
}

// BEGIN SPEC
lemma ValidInit()
  ensures Valid(Ctl([Bank(0, 0, None), Bank(0, 0, None), Bank(0, 0, None), Bank(0, 0, None)], tRP, [], []))
{
}
// END SPEC

// One bank's summary survives one more command (an empty proof: the statement is the work).
lemma BankStep(tr: seq<Issued>, k: Bank, x: Issued, b: BankId)
  requires BankSummary(tr, b, k)
  requires forall i :: 0 <= i < |tr| ==> tr[i].t <= x.t
  ensures x.cmd.b != b ==> BankSummary(tr + [x], b, k)
  ensures x.cmd.ACT? && x.cmd.b == b ==> BankSummary(tr + [x], b, Bank(x.t, k.lastPre, Some(x.cmd.row)))
  ensures x.cmd.RD? && x.cmd.b == b ==> BankSummary(tr + [x], b, k)
  ensures x.cmd.PRE? && x.cmd.b == b ==> BankSummary(tr + [x], b, Bank(k.lastAct, x.t, None))
{
}

// MILESTONE (optional: change or delete)
// One more ACT at cycle t, no earlier than the rank rules allow, keeps RankOK and the summary.
lemma RankStep(acts: seq<nat>, l4: seq<nat>, t: nat)
  requires RankOK(acts) && RankSummary(acts, l4)
  requires |l4| >= 1 ==> t >= l4[|l4| - 1] + tRRD
  requires |l4| == 4 ==> t >= l4[0] + tFAW
  ensures RankOK(acts + [t]) && RankSummary(acts + [t], (if |l4| < 4 then l4 else l4[1..]) + [t])
{
  forall w: int ensures |ActsIn(acts + [t], w)| <= 4 { Window(acts + [t], w); }
}

// MILESTONE (optional: change or delete)
// A subset is no larger than its superset.
lemma {:induction false} SubCard(A: set<int>, B: set<int>)
  requires A <= B
  ensures |A| <= |B|
  decreases |A|
{
  if A != {} {
    var x :| x in A;
    SubCard(A - {x}, B - {x});
  }
}

// MILESTONE (optional: change or delete)
// The index form of tFAW (and tRRD) gives the window form: no window holds more than 4 ACTs.
lemma {:induction false} Window(acts: seq<nat>, w: int)
  requires forall i, j :: 0 <= i < j < |acts| ==> acts[j] >= acts[i] + tRRD
  requires forall i :: 0 <= i && i + 4 < |acts| ==> acts[i + 4] >= acts[i] + tFAW
  ensures |ActsIn(acts, w)| <= 4
  decreases |acts|
{
  if acts != [] {
    var m := |acts| - 1;
    if w <= acts[m] < w + tFAW {
      if m >= 4 { assert acts[m] >= acts[m - 4] + tFAW; }
      SubCard(ActsIn(acts, w), {m - 3, m - 2, m - 1, m});
    } else {
      assert ActsIn(acts, w) == ActsIn(acts[..m], w);
      Window(acts[..m], w);
    }
  }
}

// A cycle below one of the bank's own bounds breaks Fits.
lemma BankLate(tr: seq<Issued>, k: Bank, x: Issued)
  requires BankSummary(tr, x.cmd.b, k) && StateOK(k.open, x.cmd) && tRP <= x.t
  requires || (x.cmd.ACT? && x.t < k.lastPre + tRP)
           || (x.cmd.RD? && x.t < k.lastAct + tRCD)
           || (x.cmd.PRE? && x.t < k.lastAct + tRAS)
  ensures !Fits(tr, x)
{
}

// TooEarly's tRRD case: the new ACT is too close to the last one.
lemma RrdTooEarly(c: Ctl, cmd: Cmd, u: nat)
  requires Valid(c) && cmd.ACT? && |c.last4| >= 1 && u < c.last4[|c.last4| - 1] + tRRD
  ensures !Legal(c.trace + [Issued(u, cmd)])
{
  var A := ActTimes(c.trace);
  assert ActTimes(c.trace + [Issued(u, cmd)]) == A + [u];
  assert (A + [u])[|A|] < (A + [u])[|A| - 1] + tRRD;
}

// TooEarly's tFAW case: the window from the fourth-back ACT holds five.
lemma FawTooEarly(c: Ctl, cmd: Cmd, u: nat)
  requires Valid(c) && cmd.ACT? && c.lastCmd < u && |c.last4| == 4 && u < c.last4[0] + tFAW
  ensures !Legal(c.trace + [Issued(u, cmd)])
{
  var A := ActTimes(c.trace);
  var m := |A|;
  assert ActTimes(c.trace + [Issued(u, cmd)]) == A + [u];
  SubCard({m - 4, m - 3, m - 2, m - 1, m}, ActsIn(A + [u], A[m - 4]));
}

// MILESTONE (optional: change or delete)
// A cycle u after lastCmd but below one of cmd's bounds is not legal.
lemma TooEarly(c: Ctl, cmd: Cmd, u: nat)
  requires Valid(c) && StateOK(c.banks[cmd.b].open, cmd) && c.lastCmd < u
  requires || (cmd.ACT? && u < c.banks[cmd.b].lastPre + tRP)
           || (cmd.RD? && u < c.banks[cmd.b].lastAct + tRCD)
           || (cmd.PRE? && u < c.banks[cmd.b].lastAct + tRAS)
           || (cmd.ACT? && |c.last4| >= 1 && u < c.last4[|c.last4| - 1] + tRRD)
           || (cmd.ACT? && |c.last4| == 4 && u < c.last4[0] + tFAW)
  ensures !Legal(c.trace + [Issued(u, cmd)])
{
  if cmd.ACT? && |c.last4| == 4 && u < c.last4[0] + tFAW {
    FawTooEarly(c, cmd, u);
  } else if cmd.ACT? && |c.last4| >= 1 && u < c.last4[|c.last4| - 1] + tRRD {
    RrdTooEarly(c, cmd, u);
  } else {
    BankLate(c.trace, c.banks[cmd.b], Issued(u, cmd));
  }
}

// Part of Issue: a hole (write its body). Change it or delete it as you like.
// The registers after cmd issues at cycle t, and the trace with it appended.
function Next(c: Ctl, cmd: Cmd, t: nat): Ctl
  ensures Next(c, cmd, t).lastCmd == t && Next(c, cmd, t).trace == c.trace + [Issued(t, cmd)]
{
  var k := c.banks[cmd.b];
  var k' := match cmd
    case ACT(_, r) => Bank(t, k.lastPre, Some(r))
    case RD(_) => k
    case PRE(_) => Bank(k.lastAct, t, None);
  var l4 := if cmd.ACT? then (if |c.last4| < 4 then c.last4 else c.last4[1..]) + [t] else c.last4;
  Ctl(c.banks[cmd.b := k'], t, l4, c.trace + [Issued(t, cmd)])
}

// A cycle at or above the bank's own bounds satisfies Fits (BankLate the other way round).
lemma BankFits(tr: seq<Issued>, k: Bank, x: Issued)
  requires BankSummary(tr, x.cmd.b, k) && StateOK(k.open, x.cmd)
  requires forall i :: 0 <= i < |tr| ==> tr[i].t < x.t
  requires x.cmd.ACT? ==> x.t >= k.lastPre + tRP
  requires x.cmd.RD? ==> x.t >= k.lastAct + tRCD
  requires x.cmd.PRE? ==> x.t >= k.lastAct + tRAS
  ensures Fits(tr, x)
{
}

// Every command, and every ACT, up to a new command x is at or before x's cycle.
lemma Bounds(tr: seq<Issued>, x: Issued, last: nat)
  requires forall i :: 0 <= i < |tr| ==> tr[i].t <= last
  requires forall k :: 0 <= k < |ActTimes(tr)| ==> ActTimes(tr)[k] <= last
  requires last < x.t
  ensures forall i :: 0 <= i < |tr + [x]| ==> (tr + [x])[i].t <= x.t
  ensures forall k :: 0 <= k < |ActTimes(tr + [x])| ==> ActTimes(tr + [x])[k] <= x.t
{
}

// MILESTONE (optional: change or delete)
// Next(c, cmd, t) is Valid when t obeys every bound of cmd.
lemma NextValid(c: Ctl, cmd: Cmd, t: nat)
  requires Valid(c) && StateOK(c.banks[cmd.b].open, cmd) && c.lastCmd < t
  requires cmd.ACT? ==> t >= c.banks[cmd.b].lastPre + tRP
  requires cmd.RD? ==> t >= c.banks[cmd.b].lastAct + tRCD
  requires cmd.PRE? ==> t >= c.banks[cmd.b].lastAct + tRAS
  requires cmd.ACT? && |c.last4| >= 1 ==> t >= c.last4[|c.last4| - 1] + tRRD
  requires cmd.ACT? && |c.last4| == 4 ==> t >= c.last4[0] + tFAW
  ensures Valid(Next(c, cmd, t))
{
  var x := Issued(t, cmd);
  var c' := Next(c, cmd, t);
  // WHY first: called last, they came too late for some ways of writing Next, and this timed out.
  BankFits(c.trace, c.banks[cmd.b], x);
  Bounds(c.trace, x, c.lastCmd);
  forall b: BankId ensures BankSummary(c'.trace, b, c'.banks[b]) {
    BankStep(c.trace, c.banks[b], x, b);
  }
  if cmd.ACT? {
    assert ActTimes(c'.trace) == ActTimes(c.trace) + [t];
    RankStep(ActTimes(c.trace), c.last4, t);
  } else {
    assert ActTimes(c'.trace) == ActTimes(c.trace);
  }
}

/* SKELETON · Issue
  Issue is code plus two proofs: the new registers are Valid, and no earlier cycle is legal.
  Each is a lemma (NextValid, TooEarly) that Issue calls. A lemma that requires Valid(c) works
  with every quantifier in Valid, and that can use up the resource limit even when each fact is
  simple. So put such facts into four small lemmas of your own that require only what they use,
  never Valid(c): BankFits, Bounds, BankStep and BankLate. Their bodies can stay empty: finding
  the statement is the work.
  1. t := c.lastCmd + 1; (one command per cycle), then raise t to every bound cmd must obey,
     one if statement per rule, inside a match on cmd with braces round the cases
     (match cmd { case ACT(_, _) => … }), as in E128 and M206. ACT obeys three: its bank's
     lastPre + tRP, and the rank's last4 bounds (tRRD from the last entry when there is one,
     tFAW from last4[0] when it holds four). RD and PRE obey one each (lastAct + tRCD,
     lastAct + tRAS).                                                                E128, M206
  2. Next(c, cmd, t), above: the registers after cmd issues at t (ACT sets lastAct and opens its
     row, PRE sets lastPre and closes the bank, RD changes no bank register; ACT also pushes t
     onto last4, dropping last4[0] when it holds four), lastCmd t, and the trace with
     Issued(t, cmd) appended. Keep its ensures: it names the two fields the proofs use most.
     Issue ends with NextValid(c, cmd, t); c' := Next(c, cmd, t); and step 5.
  3. NextValid's body, in this order (with x := Issued(t, cmd)):
       BankFits(tr, k, x), called at c.trace and cmd's bank register: from BankSummary of x's
       bank, StateOK, every command of tr before x.t, and one bound per kind of command (the
       tRP, tRCD and tRAS requires of NextValid, written for k and x), it ensures Fits(tr, x);
       Bounds(tr, x, last), called at c.trace and c.lastCmd: Valid's two bound lines for tr and
       last, and last < x.t, give the same two lines for tr + [x] and x.t;
       a forall statement over banks, forall b: BankId ensures BankSummary(…) { … }, whose
       body calls BankStep(tr, k, x, b): one bank's summary survives one more command (four
       ensures: another bank's command, then ACT, RD and PRE to this bank);                 R1
       then, on ACT, an assert that ActTimes of the new trace is ActTimes(c.trace) + [t], and
       RankStep at ActTimes(c.trace); on the other commands, an assert that ActTimes of the
       new trace is ActTimes(c.trace).                                                      R2
  4. The other milestones (prove them first, or your own versions of them):
       SubCard: R3's induction, with B - {x} on the right.                                 R3
       Window: recurse from the last ACT m := |acts| - 1. If acts[m] is in the window, every
       position in it is one of the last four (name the tFAW fact at m - 4 in an assert), so
       SubCard into a literal set (R4); if not, the window's positions are the prefix's (R5).
                                                                                       R4, R5
       RankStep: a forall statement over every window w calling Window at acts + [t].      R1
       TooEarly: only an if with one branch per kind of bound, each calling a lemma of its own.
       The two rank cases keep Valid(c) and TooEarly's ensures, but require only their own bound.
       In both, let A := ActTimes(c.trace), and assert that ActTimes of the trace with
       Issued(u, cmd) appended is A + [u].
         tFAW: the window starting at the fourth-back ACT, A[m - 4] with m := |A|, holds the
         five positions m - 4 to m of A + [u]: SubCard from that literal set.               R6
         tRRD: an assert naming the broken pair, (A + [u])[|A|] and the entry before it. M206
         The per-bank bounds: BankLate(tr, k, x), BankFits the other way round. One bound is
         broken, tRP <= x.t, and it ensures !Fits(tr, x) (the witness lines do the work).
  5. In Issue, after c' := Next(c, cmd, t); a forall statement over u: nat with
     c.lastCmd < u < t, whose body calls TooEarly(c, cmd, u).                               W1
  Checkpoints (with the full Valid). Without the tFAW, tRRD, RD or PRE if, or with t :=
  c.lastCmd; without + 1: one error, "a precondition for this call could not be proved" at the
  NextValid call, related location that bound's requires. The tRP or tFAW bound one cycle late
  (+1): the same message at the TooEarly call. Three wrong bounds give no clean error: without
  the tRP if, "Verification of 'Issue' timed out after 30 seconds"; the RD or the PRE bound one
  cycle late, "Verification out of resource (Issue)". Issue without the NextValid call: out of
  resource (Issue); without the forall statement over u: one error at the last ensures. NextValid
  without the assert for the other commands, or without the RankStep call: one error at ensures
  Valid(Next(c, cmd, t)), related location the window line of RankOK. Without BankFits, Bounds or
  the forall statement over banks, the solution's NextValid still verifies, but without all three
  it runs out of resource. Two other ways of writing Next failed sooner: one ran out of resource
  without BankFits, Bounds and the assert on ACT, and one timed out with BankFits and Bounds
  called last instead of first. SubCard without its recursive call: one error at ensures |A| <=
  |B|. Window without the extensionality assert, or without its recursive call: one error at
  ensures |ActsIn(acts, w)| <= 4; without the assert at m - 4: "a precondition for this call
  could not be proved" at the SubCard call (requires A <= B). RankStep without its forall
  statement: one error at its ensures, related location the window line of RankOK. TooEarly: the
  tFAW case without SubCard, or the tRRD case without the assert of the broken pair: one error at
  that lemma's ensures !Legal(c.trace + [Issued(u, cmd)]); all three cases written in TooEarly's
  own body, with the asserts above the if: "Verification out of resource (TooEarly)". Out of
  resource somewhere else? cheatsheet.md, "When a lemma runs out of resource".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Issue(c: Ctl, cmd: Cmd) returns (c': Ctl, t: nat)
  requires Valid(c) && StateOK(c.banks[cmd.b].open, cmd)
  ensures c'.trace == c.trace + [Issued(t, cmd)]
  ensures Legal(c'.trace)
  ensures Valid(c')
  ensures c.lastCmd < t == c'.lastCmd
  ensures forall b: BankId :: c'.banks[b].open == OpenAfter(c'.trace, b)
  ensures forall u: nat :: c.lastCmd < u < t ==> !Legal(c.trace + [Issued(u, cmd)])
// END SPEC
{
  var k := c.banks[cmd.b];
  t := c.lastCmd + 1;
  match cmd {
    case ACT(_, _) =>
      if t < k.lastPre + tRP { t := k.lastPre + tRP; }
      var n := |c.last4|;
      if n >= 1 && t < c.last4[n - 1] + tRRD { t := c.last4[n - 1] + tRRD; }
      if n == 4 && t < c.last4[0] + tFAW { t := c.last4[0] + tFAW; }
    case RD(_) =>
      if t < k.lastAct + tRCD { t := k.lastAct + tRCD; }
    case PRE(_) =>
      if t < k.lastAct + tRAS { t := k.lastAct + tRAS; }
  }
  NextValid(c, cmd, t);
  c' := Next(c, cmd, t);
  forall u: nat | c.lastCmd < u < t
    ensures !Legal(c.trace + [Issued(u, cmd)])
  {
    TooEarly(c, cmd, u);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid is M205's Valid once per bank (BankSummary, under a forall over banks, R1) plus
    M206's Valid for last4 (RankSummary), plus Legal and three facts about lastCmd. Issue is
    E128's running maximum over the bounds the registers hold, then two lemmas: NextValid (two
    helpers that never mention Valid, a forall statement over banks, R1, and RankStep; R2 for
    ActTimes of the new trace) and a forall statement over u calling TooEarly. The window form
    needs counting: SubCard (R3), Window (R4, R5), and in TooEarly one crowded window as the
    witness (R6).
H2. BankSummary: the open register, two bound lines, an ACT at k.lastAct in tr when open, a PRE
    at k.lastPre in tr when closed and lastPre != 0. Valid's last line: c.lastCmd >= tRP.
    Window: if w <= acts[m] < w + tFAW then ActsIn(acts, w) <= {m - 3, m - 2, m - 1, m}, else
    ActsIn(acts, w) == ActsIn(acts[..m], w). TooEarly's tFAW case: the window w := A[m - 4]
    holds the five positions m - 4, …, m of A + [u], so |ActsIn(A + [u], w)| >= 5 (W2, R6).
    NextValid: first Fits(c.trace, Issued(t, cmd)) from cmd's own BankSummary, and the two
    lastCmd lines of the new trace, each in a lemma without Valid; then the banks and last4.
H3. ghost predicate BankSummary(tr: seq<Issued>, b: BankId, k: Bank) {
      && k.open == OpenAfter(tr, b)
      && (forall i :: 0 <= i < |tr| && tr[i].cmd.b == b && tr[i].cmd.ACT? ==> tr[i].t <= k.lastAct)
      && (the same for PRE and k.lastPre)
      && (k.open.Some? ==> exists i :: 0 <= i < |tr| && tr[i] == Issued(k.lastAct, ACT(b, k.open.val)))
      && (k.open.None? && k.lastPre != 0 ==> exists i :: 0 <= i < |tr| && tr[i] == Issued(k.lastPre, PRE(b))) }
    Valid: && Legal(c.trace)
           && (forall b: BankId :: BankSummary(c.trace, b, c.banks[b]))
           && RankSummary(ActTimes(c.trace), c.last4)
           && (forall i :: 0 <= i < |c.trace| ==> c.trace[i].t <= c.lastCmd)
           && (forall i :: 0 <= i < |ActTimes(c.trace)| ==> ActTimes(c.trace)[i] <= c.lastCmd)
           && tRP <= c.lastCmd
    SubCard: if A != {} { var x :| x in A; SubCard(A - {x}, B - {x}); }
    Window, in the window: if m >= 4 { assert acts[m] >= acts[m - 4] + tFAW; }
                           SubCard(ActsIn(acts, w), {m - 3, m - 2, m - 1, m});
    TooEarly, tFAW: SubCard({m - 4, m - 3, m - 2, m - 1, m}, ActsIn(A + [u], A[m - 4]));
    Bounds(tr, x, last) ensures forall i :: 0 <= i < |tr + [x]| ==> (tr + [x])[i].t <= x.t
                    and forall k :: 0 <= k < |ActTimes(tr + [x])| ==> ActTimes(tr + [x])[k] <= x.t
    NextValid: BankFits(c.trace, c.banks[cmd.b], Issued(t, cmd));
               Bounds(c.trace, Issued(t, cmd), c.lastCmd);
               forall b: BankId ensures BankSummary(c'.trace, b, c'.banks[b]) {
                 BankStep(c.trace, c.banks[b], Issued(t, cmd), b); }
*/
