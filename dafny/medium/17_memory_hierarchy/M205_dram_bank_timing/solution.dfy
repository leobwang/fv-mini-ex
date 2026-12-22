// M205 | Single-bank DRAM timing | 15-20 min | ghost datatype field, summary-register invariant, existential witness, recursive predicate on an append, optimality postcondition, cycle counter, {:isolate_assertions}, DRAM timing, memory hierarchy
// GOAL
//   A DRAM bank stores rows of cells. ACT(row) (activate) opens one row, RD reads from the open
//   row, and PRE (precharge) closes it. Time is a nat cycle counter, with at most one command per
//   cycle. The rules are a subset of the timing tables that JEDEC (the standards body for DRAM)
//   publishes: one bank, the commands ACT, RD and PRE only, and three timing rules, in
//   scaled-down cycle counts, not real DDR4/HBM values (DDR4: PC main memory; HBM: the stacked
//   memory on GPUs): tRCD = 4 (an ACT to a later RD), tRAS = 8 (an ACT to a later PRE) and
//   tRP = 4 (a PRE to a later ACT). A trace is the sequence of commands issued so far, each
//   Issued(t, cmd) stamped with its cycle t. OpenAfter(tr) is the open row after replaying tr
//   from a closed bank (Option: None when closed; the file defines its own, there is no standard
//   library). StateOK(open, cmd): ACT needs a closed bank, RD and PRE an open row. Fits(tr, x):
//   command x may follow tr; it is state-legal, later than every earlier command, and obeys each
//   timing rule against EVERY earlier command, not just the latest. Legal(tr): every command
//   fits the commands before it.
//   The controller keeps registers Bank(lastAct, lastPre, lastCmd, open, trace): the cycles of
//   its last ACT, last PRE and last command, its open row, and a ghost trace of every command
//   issued (specs may read it, compiled code may not). Power-up is Bank(0, 0, 0, None, []). No
//   command goes out at cycle 0 (each is later than lastCmd), so lastPre == 0 means "no PRE
//   yet": an ACT then has no PRE to wait for.
//   1. Write Valid(c): the registers summarize the trace. ValidInit (frozen, empty body) checks
//      that the power-up bank is Valid.
//   2. Write Issue(c, cmd): issue cmd (its open register allows it) at a cycle t > lastCmd,
//      append it to the trace, keep the trace Legal and the bank Valid, set lastCmd to t and open
//      to the row the new trace replays to, and pick the EARLIEST such t: no u with
//      lastCmd < u < t would fit after the trace. Issue carries {:isolate_assertions} (part of
//      the spec): Dafny proves each assertion and postcondition on its own, so a failing one is
//      reported quickly instead of as a timeout.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Valid and Issue below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const tRCD := 4
const tRAS := 8
const tRP := 4

datatype Option<T> = None | Some(val: T)
datatype Cmd = ACT(row: int) | RD | PRE
datatype Issued = Issued(t: nat, cmd: Cmd)

// The controller's registers, and the ghost trace of every command issued so far.
datatype Bank = Bank(lastAct: nat, lastPre: nat, lastCmd: nat, open: Option<int>, ghost trace: seq<Issued>)

// The open row after replaying tr from a closed bank.
ghost function OpenAfter(tr: seq<Issued>): Option<int>
  decreases |tr|
{
  if tr == [] then None
  else match tr[|tr| - 1].cmd
    case ACT(r) => Some(r)
    case RD => OpenAfter(tr[..|tr| - 1])
    case PRE => None
}

// ACT needs a closed bank; RD and PRE need an open row.
ghost predicate StateOK(open: Option<int>, cmd: Cmd)
{
  match cmd
  case ACT(_) => open.None?
  case RD => open.Some?
  case PRE => open.Some?
}

// x may follow tr: state-legal, later than every earlier command, and each timing rule against
// EVERY earlier command.
ghost predicate Fits(tr: seq<Issued>, x: Issued)
{
  && StateOK(OpenAfter(tr), x.cmd)
  && (forall i :: 0 <= i < |tr| ==> tr[i].t < x.t)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.ACT? && x.cmd.RD? ==> x.t >= tr[i].t + tRCD)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.ACT? && x.cmd.PRE? ==> x.t >= tr[i].t + tRAS)
  && (forall i :: 0 <= i < |tr| && tr[i].cmd.PRE? && x.cmd.ACT? ==> x.t >= tr[i].t + tRP)
}

// Every command fits the commands before it.
ghost predicate Legal(tr: seq<Issued>)
  decreases |tr|
{
  tr == [] || (Legal(tr[..|tr| - 1]) && Fits(tr[..|tr| - 1], tr[|tr| - 1]))
}
// END SPEC

/* SKELETON · Valid
  Write Issue's code first (its SKELETON, steps 1–2): a missing line of Valid shows up as an
  error in Issue. Valid is a list of conjuncts, && one per line: seven lines. Each must hold at
  power-up (ValidInit) and survive every command (Issue). The binders range over trace indices,
  which are ints, so they need no type: forall i :: 0 <= i < |c.trace| && … ==> ….
  1. The trace so far is Legal. Legal(c.trace + [x]) unfolds to Legal(c.trace) and Fits for x,
     and no other line gives the first half.                                                   R1
  2. The open register is the row the trace replays to (OpenAfter). Issue's requires is about
     the register; Fits and the ensures ask about the trace.
  3. Three bound lines, one per register: every command in the trace is at or before lastCmd,
     every ACT at or before lastAct, every PRE at or before lastPre. Fits checks the new command
     against EVERY earlier one; one comparison with a register then answers for all of them.   R2
  4. Two witness lines, for the last ensures (no earlier u is legal): an earlier u breaks a rule
     against one particular earlier command, so that command must be known to be in the trace.
     When a row is open: an ACT at cycle lastAct (exists i :: 0 <= i < |c.trace| && …). The
     other, the PRE witness, is for ACT: find it from the failing ensures. What does an ACT wait
     for, when is there nothing to wait for (GOAL: lastPre == 0), and ValidInit must still
     verify.                                                                                   R3
  Checkpoints (with Issue's code). Valid = true (the stub): three errors, "a postcondition could
  not be proved on this return path", at ensures Legal(c'.trace) (related location: Legal's
  body, tr == [] || …), at c'.open == OpenAfter(c'.trace) and at the last ensures. Without
  step 1 or one bound line: the Legal error only. Without step 2: the Legal error and the
  c'.open one. With Issue's step-3 assert in place, a missing line names the Fits rule it
  serves instead, as "assertion might not hold" at the assert: no lastCmd line, one error
  (related location the line tr[i].t < x.t); no lastAct line, two (the tRCD and tRAS lines);
  no lastPre line, one (the tRP line); no step 2, four (StateOK's ACT, RD and PRE cases, and
  the tRP line) besides the c'.open error. Without either witness line: one error, at the last
  ensures. The PRE witness without "c.lastPre != 0": one error, at ValidInit's ensures,
  related location your line. The PRE witness guarded by "the trace is nonempty" instead: one
  error, at the last ensures (Valid then allows a lastPre with no PRE behind it, so ACT's wait
  is not justified).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Valid(c: Bank)
// END SPEC
{
  && Legal(c.trace)
  && c.open == OpenAfter(c.trace)
  && (forall i :: 0 <= i < |c.trace| ==> c.trace[i].t <= c.lastCmd)
  && (forall i :: 0 <= i < |c.trace| && c.trace[i].cmd.ACT? ==> c.trace[i].t <= c.lastAct)
  && (forall i :: 0 <= i < |c.trace| && c.trace[i].cmd.PRE? ==> c.trace[i].t <= c.lastPre)
  && (c.open.Some? ==> exists i :: 0 <= i < |c.trace| && c.trace[i] == Issued(c.lastAct, ACT(c.open.val)))
  && (c.open.None? && c.lastPre != 0 ==> exists i :: 0 <= i < |c.trace| && c.trace[i] == Issued(c.lastPre, PRE))
}

// BEGIN SPEC
lemma ValidInit()
  ensures Valid(Bank(0, 0, 0, None, []))
{
}
// END SPEC

/* SKELETON · Issue
  1. t := c.lastCmd + 1; (one command per cycle, later than lastCmd), then raise t to the one
     timing rule cmd must obey, with an if statement as in E128: RD and PRE wait for the last
     ACT (tRCD, tRAS); ACT waits for the last PRE (tRP), but only if there was one: at
     lastPre == 0 (GOAL) there is nothing to wait for.
  2. Build c' in a match on cmd, with braces round the cases (match cmd { case ACT(r) => … }):
     every command sets lastCmd to t and appends Issued(t, cmd) to the ghost trace (R4); ACT also
     sets lastAct and opens row r; PRE sets lastPre and closes the bank. Nothing else to write:
     once Valid is right, Issue needs no proof steps.                                      R4, W1
  3. While Valid is incomplete, put assert Fits(c.trace, Issued(t, cmd)); after the match (after
     its closing brace). A failing Legal(c'.trace) then names the rule of Fits that breaks.
     Delete it when done (or keep it: it verifies).                                            R5
  Checkpoints (with the full Valid). Without RD's if statement: one error, at ensures
  Legal(c'.trace) (related location: Legal's body); with the step-3 assert, "assertion might
  not hold" there instead, related location the tRCD line of Fits. t := c.lastCmd; without
  + 1: two errors, the same Legal error and ensures c.lastCmd < t. ACT's if without
  "c.lastPre != 0": one error, at the last ensures (at power-up the first ACT would wait until
  cycle 4, yet cycle 1 already fits). ACT keeping c.lastAct: two errors at ensures Valid(c'),
  related locations your lastAct bound line and your ACT witness line. ACT leaving the bank
  closed (None): one error at ensures Valid(c'), related location your open-register line.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method {:isolate_assertions} Issue(c: Bank, cmd: Cmd) returns (c': Bank, t: nat)
  requires Valid(c) && StateOK(c.open, cmd)
  ensures c'.trace == c.trace + [Issued(t, cmd)]
  ensures Legal(c'.trace)
  ensures Valid(c')
  ensures c.lastCmd < t
  ensures c'.lastCmd == t && c'.open == OpenAfter(c'.trace)
  ensures forall u: nat :: c.lastCmd < u < t ==> !Fits(c.trace, Issued(u, cmd))
// END SPEC
{
  t := c.lastCmd + 1;
  match cmd {
    case ACT(r) =>
      if c.lastPre != 0 && t < c.lastPre + tRP { t := c.lastPre + tRP; }
      c' := Bank(t, c.lastPre, t, Some(r), c.trace + [Issued(t, cmd)]);
    case RD =>
      if t < c.lastAct + tRCD { t := c.lastAct + tRCD; }
      c' := c.(lastCmd := t, trace := c.trace + [Issued(t, cmd)]);
    case PRE =>
      if t < c.lastAct + tRAS { t := c.lastAct + tRAS; }
      c' := Bank(c.lastAct, t, t, None, c.trace + [Issued(t, cmd)]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write Issue's code first: the earliest cycle is a running maximum (E128), and c' updates the
    registers and appends to the ghost trace (R4). Then build Valid from Issue's errors: the old
    trace is Legal (R1), the open register, one bound line per register (R2), and the witnesses
    the last ensures needs (R3). The assert of R5 tells which Fits rule a missing line serves.
H2. A bound line: forall i :: 0 <= i < |c.trace| && c.trace[i].cmd.ACT? ==> c.trace[i].t <=
    c.lastAct (the same for PRE with lastPre, and for every command with lastCmd). Witnesses: an
    open bank has an ACT at cycle lastAct in its trace; a closed bank with lastPre != 0 has a PRE
    at cycle lastPre (its last command, in fact). At power-up lastPre == 0 and there is no PRE,
    so ACT waits for lastPre only when lastPre != 0. W1 is the same shape for the pump.
H3. Valid: && Legal(c.trace)
           && c.open == OpenAfter(c.trace)
           && (forall i :: 0 <= i < |c.trace| ==> c.trace[i].t <= c.lastCmd)
           && (two more bound lines, for ACT with lastAct and for PRE with lastPre)
           && (c.open.Some? ==> exists i :: 0 <= i < |c.trace| && c.trace[i] == Issued(c.lastAct, ACT(c.open.val)))
           && (c.open.None? && c.lastPre != 0 ==> exists i :: … == Issued(c.lastPre, PRE))
    Issue, the ACT case: if c.lastPre != 0 && t < c.lastPre + tRP { t := c.lastPre + tRP; }
                         c' := Bank(t, c.lastPre, t, Some(r), c.trace + [Issued(t, cmd)]);
*/
