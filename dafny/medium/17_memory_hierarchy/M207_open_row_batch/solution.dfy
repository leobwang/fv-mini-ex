// M207 | Open-page command sequences | 15-20 min | induction over a run, decreases on a sequence, loop accumulating a sequence, done + remaining invariant, DRAM, memory hierarchy
// GOAL
//   A DRAM chip has NB = 4 banks (BankId: an int b with 0 <= b < 4), each holding NR = 8 rows
//   (Row: an int r with 0 <= r < 8). A bank can read only from its OPEN row, the one row it has
//   copied into its row buffer (a latch next to the bank's cell array): ACT(b, r) (activate)
//   opens row r of a closed bank b, RD(b) (read) reads the open row of bank b, and PRE(b)
//   (precharge) closes bank b. These are three of the many commands of DDR4 DRAM (JEDEC standard
//   JESD79-4), with no timing (the timing rules are other problems). open (type Rows) holds every
//   bank's open row: open[b] == Some(r) when row r is open in bank b, None when b is closed.
//   Option is the file's own None | Some(val) (E028; no standard library). A Dram(open, log)
//   state also keeps log, the (bank, row) pairs read so far.
//   Step(d, c) is the state after command c, or None when this model calls c illegal there: ACT
//   on an open bank, RD or PRE on a closed one. (DDR4 itself accepts a PRE to a closed bank and
//   does nothing; this model rejects it, and a shortest sequence never sends one anyway.)
//   Run(d, cmds) runs cmds in order, None as soon as one is illegal. Both are ghost functions
//   (E046).
//   A request (b, r) asks to read row r of bank b. The OPEN-PAGE policy leaves a row open after
//   reading it, so the next request to the same row is cheap: a row HIT (row r already open)
//   costs RD(b); a closed bank costs ACT(b, r), RD(b); a CONFLICT (another row open in b) costs
//   PRE(b), ACT(b, r), RD(b). Cost(open, reqs) counts those commands (1, 2, 3) along reqs.
//   First prove the frozen lemma RunAppend: a run of a that reached d1, continued with b, is the
//   run of b from d1. It is an induction on a (E017); it carries {:induction false} so that you
//   write the induction out, as every run lemma in this topic does. Then write
//   ServeAll(open, reqs): commands that, run from Dram(open, []), are all legal, read exactly
//   reqs in order, and number exactly Cost(open, reqs).
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   RunAppend and ServeAll below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const NB: int := 4
const NR: int := 8
type BankId = b: int | 0 <= b < NB
type Row = r: int | 0 <= r < NR
// open[b] == Some(r): row r is open in bank b. None: bank b is closed.
type Rows = s: seq<Option<Row>> | |s| == NB witness [None, None, None, None]

datatype Option<T> = None | Some(val: T)
datatype Cmd = ACT(b: BankId, row: Row) | RD(b: BankId) | PRE(b: BankId)
// The open rows, and the (bank, row) pairs read so far, oldest first.
datatype Dram = Dram(open: Rows, log: seq<(BankId, Row)>)

// ACT needs a closed bank; RD and PRE need an open one. Otherwise None (illegal).
ghost function Step(d: Dram, c: Cmd): Option<Dram>
{
  match c
  case ACT(b, r) => if d.open[b] == None then Some(d.(open := d.open[b := Some(r)])) else None
  case RD(b) => if d.open[b] != None then Some(d.(log := d.log + [(b, d.open[b].val)])) else None
  case PRE(b) => if d.open[b] != None then Some(d.(open := d.open[b := None])) else None
}

// Run the commands in order; None as soon as one is illegal.
ghost function Run(d: Dram, cmds: seq<Cmd>): Option<Dram>
  decreases |cmds|
{
  if cmds == [] then Some(d)
  else match Step(d, cmds[0])
    case None => None
    case Some(d') => Run(d', cmds[1..])
}

// Open-page cost: 1 for a row hit, 2 for a closed bank, 3 for a conflict. The row stays open.
ghost function Cost(open: Rows, reqs: seq<(BankId, Row)>): nat
  decreases |reqs|
{
  if reqs == [] then 0
  else
    var b, r := reqs[0].0, reqs[0].1;
    (if open[b] == Some(r) then 1 else if open[b] == None then 2 else 3)
      + Cost(open[b := Some(r)], reqs[1..])
}
// END SPEC

/* SKELETON · RunAppend
  1. The statement is about every start state d and every list a, because ServeAll calls it at
     the current command list each time. Its recursive call is at the state after the first
     command, Step(d, a[0]).val, which is not a part of d, so Dafny's default termination measure
     (the parameters in order, d first) fails. Add decreases |a| on its own line between
     `// END SPEC` and the `{`.                                                          R1, W1
  2. The body: an if on a == []. Each branch needs one sequence equation, so that Run(d, a + b)
     unfolds (R3). The a != [] branch then calls RunAppend at Step(d, a[0]).val and a[1..]: the
     requires says that first step was legal.                                        R2, R3, W1
  Checkpoints. The stub {}: one error, "a postcondition could not be proved on this return
  path" (related location: the ensures). Without decreases |a|: "cannot prove termination; try
  supplying a decreases clause" at the recursive call. Without either sequence equation, or
  without the recursive call: one error, "a postcondition could not be proved on this return
  path", reported at that branch.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} RunAppend(d: Dram, a: seq<Cmd>, b: seq<Cmd>, d1: Dram)
  requires Run(d, a) == Some(d1)
  ensures Run(d, a + b) == Run(d1, b)
// END SPEC
  // WHY: the default measure starts with d, and the next state is not a part of d.
  decreases |a|
{
  if a == [] {
    assert a + b == b;
  } else {
    // WHY: Run(d, a + b) unfolds to Run(_, (a + b)[1..]); the hypothesis speaks of a[1..] + b.
    assert (a + b)[1..] == a[1..] + b;
    RunAppend(Step(d, a[0]).val, a[1..], b, d1);
  }
}

/* SKELETON · ServeAll
  1. var cur := open; cmds := []; then for i := 0 to |reqs|, with two invariants:
       where cmds runs: from the start state Dram(open, []), to Some of the state whose open
       rows are cur and whose log is the first i requests. Shape: Run(…, cmds) == Some(Dram(…))  W2
       what cmds has cost: commands so far + Cost of the requests not yet served, from the
       current rows, == the whole cost (done + remaining, suffix form).
       Shape: |cmds| + Cost(…, …) == Cost(open, reqs)                                            R4
  2. The body: var (b, r) := reqs[i]; (E054). Append ONE command at a time, each right after a
     RunAppend call at the current cmds, that one command, and Dram(cur, reqs[..i]):
       if bank b has another row open: PRE(b), then cur := cur[b := None];
       then, if bank b is closed: ACT(b, r), then cur := cur[b := Some(r)];
       then RD(b), which reads row r.                                                        R5, W2
  3. Two steps at the end of the body, one for each invariant:
       the log: RD logged (b, r) after reqs[..i], and the invariant names reqs[..i + 1]          R6
       the cost: find it from the failing invariant. Cost(cur, reqs[i..]) unfolded to the cost
       of (b, r) plus Cost(X, reqs[i + 1..]) for the cur of the top of the body: what is X,
       and is it the same text as cur now? A ghost snapshot (E025) names the old cur.            R7
  Checkpoints. The empty body: four errors, "a postcondition could not be proved on this return
  path" at each of the three ensures, and "out-parameter 'cmds', which is subject to
  definite-assignment rules, might be uninitialized at this return point". Without the
  RunAppend call before PRE(b): "a precondition for this call could not be proved" at the next
  RunAppend call (related location: its requires). Without the call before RD(b): "this
  invariant could not be proved to be maintained by the loop" on the Run invariant. Without the
  log step (R6): the same error; without the cost step (R7): the same, on the cost invariant.
  The cost invariant in prefix form, |cmds| == Cost(open, reqs[..i]): not maintained (Cost
  peels off the FRONT, R4). Appending a whole two- or three-command list after one RunAppend
  call: the Run invariant is not maintained (R5).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method ServeAll(open: Rows, reqs: seq<(BankId, Row)>) returns (cmds: seq<Cmd>)
  ensures Run(Dram(open, []), cmds).Some?
  ensures Run(Dram(open, []), cmds).val.log == reqs
  ensures |cmds| == Cost(open, reqs)
// END SPEC
{
  var cur := open;
  cmds := [];
  for i := 0 to |reqs|
    invariant Run(Dram(open, []), cmds) == Some(Dram(cur, reqs[..i]))
    invariant |cmds| + Cost(cur, reqs[i..]) == Cost(open, reqs)
  {
    var (b, r) := reqs[i];
    ghost var before := cur;
    if cur[b] != None && cur[b] != Some(r) {
      RunAppend(Dram(open, []), cmds, [PRE(b)], Dram(cur, reqs[..i]));
      cmds := cmds + [PRE(b)];
      cur := cur[b := None];
    }
    if cur[b] == None {
      RunAppend(Dram(open, []), cmds, [ACT(b, r)], Dram(cur, reqs[..i]));
      cmds := cmds + [ACT(b, r)];
      cur := cur[b := Some(r)];
    }
    RunAppend(Dram(open, []), cmds, [RD(b)], Dram(cur, reqs[..i]));
    cmds := cmds + [RD(b)];
    assert reqs[..i + 1] == reqs[..i] + [(b, r)];
    // WHY: Cost unfolded at before[b := Some(r)]; after a hit or a conflict cur is that sequence
    // only element by element.
    assert cur == before[b := Some(r)];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RunAppend is an induction on a (W1): one sequence equation per branch, and the recursive
    call on a[1..]. In ServeAll, build cmds one command at a time, and keep two facts about it
    in the loop: where it runs to (W2) and what it has cost (R4). Each append needs RunAppend.
H2. RunAppend's body: if a == [] { assert a + b == b; } else { the R3 equation for (a + b)[1..];
    the recursive call at Step(d, a[0]).val }. In ServeAll: PRE if bank b has another row open,
    ACT if it is then closed, always RD; RunAppend before each append. End of the body: the R6
    equation for reqs[..i + 1], and cur equals the snapshot updated at b (R7).
H3. RunAppend:  decreases |a|  (after `// END SPEC`), then
      if a == [] { assert a + b == b; }
      else { assert (a + b)[1..] == a[1..] + b; RunAppend(Step(d, a[0]).val, a[1..], b, d1); }
    ServeAll:
    invariant Run(Dram(open, []), cmds) == Some(Dram(cur, reqs[..i]))
    invariant |cmds| + Cost(cur, reqs[i..]) == Cost(open, reqs)
    if cur[b] != None && cur[b] != Some(r) {
      RunAppend(Dram(open, []), cmds, [PRE(b)], Dram(cur, reqs[..i]));
      cmds := cmds + [PRE(b)];
      cur := cur[b := None];
    }
    End of the body: assert reqs[..i + 1] == reqs[..i] + [(b, r)];  assert cur == before[b := Some(r)];
*/
