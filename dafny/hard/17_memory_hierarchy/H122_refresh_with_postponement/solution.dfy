// H122 | Refresh within the retention window | 45-90 min | state machine, inductive invariant design, derived ghost count, / and % by constants, round-robin pointer, witness index, forall statement, induction over a run, milestones, cycle counter, DRAM refresh, memory hierarchy
// GOAL
//   DRAM (dynamic RAM) stores each bit as charge in a cell, and the charge leaks away: every row
//   of cells must be refreshed (read and written back) in time, or its data is lost. The
//   controller does it with the REF (refresh) command. Subset of JEDEC DDR4 (JEDEC, the Joint
//   Electron Device Engineering Council, writes the DRAM standards): one bank of ROWS = 8 rows
//   and the REF command with refresh postponement, nothing else. Each REF refreshes the one row
//   at a pointer ptr, which then moves round-robin, ptr := (ptr + 1) % ROWS (x % m is Euclidean:
//   0 <= x % m < m, even for negative x). One REF falls due every tREFI = 8 cycles, so the
//   refresh window tREFW = ROWS * tREFI = 64 cycles covers every row once (DDR4: 8192 REFs in
//   64 ms). Up to MaxOwed = 3 due REFs may be postponed, to serve reads first (DDR4 allows 8).
//   Scaled-down cycle counts, not real DDR4/HBM values. Time is a nat cycle counter, and each
//   cycle carries one command Cmd: REF, or NOP (no operation).
//   The state Ctl(now, ptr, owed, lastRef): the current cycle, the next row to refresh, how many
//   due REFs are still owed, and lastRef[r], the cycle of row r's last refresh. Sized(s): lastRef
//   has ROWS entries and ptr < ROWS. Next(s, c) is the state one cycle later: now + 1, and one
//   more REF owed when the new cycle is a multiple of tREFI (Due(now) is 1 then, else 0). REF also
//   stamps lastRef[ptr] := now, moves ptr on and pays one owed REF. Enabled(s, c): REF needs
//   owed > 0; NOP must not leave more than MaxOwed owed (then the controller has to issue REF). A
//   run applies cmds in order: Runs(s, cmds) says each command is enabled where it runs, and
//   After(s, cmds) is the state at the end. At power-up, Ctl(0, 0, 0, seq(ROWS, r => 0)), every
//   row counts as refreshed at cycle 0. Safe(s): every row was refreshed less than
//   (ROWS + MaxOwed) * tREFI = 88 cycles ago, the window the controller guarantees: tREFW plus
//   the postponement slack MaxOwed * tREFI (the bound is tight: some run reaches 87). Safety
//   only: no "eventually".
//   Prove RunSafe: every run from power-up ends in a Safe state. Safe alone is not kept by a step,
//   so the proof goes through an invariant Inv that you design (a hole, outside the spec). The
//   four lemmas after it are MILESTONES over it. InvRun carries {:induction false}, which turns
//   off Dafny's automatic induction, so the induction along the run is a call you write.
//
// GUIDE
//   Entries R1–R5, W1 (a token bucket, a ring of three stamped slots): one per construct, each an
//   experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and RunSafe below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const tREFI := 8
const MaxOwed := 3
const ROWS := 8

datatype Cmd = NOP | REF

// The refresh controller: current cycle, next row to refresh, REFs owed, last refresh per row.
datatype Ctl = Ctl(now: nat, ptr: nat, owed: nat, lastRef: seq<nat>)

ghost predicate Sized(s: Ctl)
{
  |s.lastRef| == ROWS && s.ptr < ROWS
}

// One more REF falls due when the next cycle, now + 1, is a multiple of tREFI.
ghost function Due(now: nat): nat
{
  if (now + 1) % tREFI == 0 then 1 else 0
}

// REF needs a REF owed; NOP may not leave more than MaxOwed owed.
ghost predicate Enabled(s: Ctl, c: Cmd)
{
  match c
  case NOP => s.owed + Due(s.now) <= MaxOwed
  case REF => s.owed > 0
}

// Every command takes one cycle. REF refreshes row ptr at cycle now and moves ptr round-robin.
ghost function Next(s: Ctl, c: Cmd): (s': Ctl)
  requires Sized(s) && Enabled(s, c)
  ensures Sized(s')
{
  match c
  case NOP => s.(now := s.now + 1, owed := s.owed + Due(s.now))
  case REF => Ctl(s.now + 1, (s.ptr + 1) % ROWS, s.owed - 1 + Due(s.now), s.lastRef[s.ptr := s.now])
}

// A run applies cmds in order. Runs: every command is enabled where it runs. After: the end state.
ghost predicate Runs(s: Ctl, cmds: seq<Cmd>)
  requires Sized(s)
  decreases |cmds|
{
  cmds == [] || (Enabled(s, cmds[0]) && Runs(Next(s, cmds[0]), cmds[1..]))
}

ghost function After(s: Ctl, cmds: seq<Cmd>): (s': Ctl)
  requires Sized(s) && Runs(s, cmds)
  ensures Sized(s')
  decreases |cmds|
{
  if cmds == [] then s else After(Next(s, cmds[0]), cmds[1..])
}

// Every row was refreshed less than (ROWS + MaxOwed) * tREFI = 88 cycles ago.
ghost predicate Safe(s: Ctl)
  requires Sized(s)
{
  forall r :: 0 <= r < ROWS ==> s.now - s.lastRef[r] < (ROWS + MaxOwed) * tREFI
}
// END SPEC

/* SKELETON · Inv
  Inv is a hole outside the spec: any Inv that makes the milestones and RunSafe go through is
  fine. Write it as conjuncts, && one per line. Its requires Sized(s) makes s.lastRef[x] safe for
  every x with 0 <= x < ROWS, and so s.lastRef[i % ROWS] for every int i. Three lines, after one
  helper of your own.
  0. Above Inv, a ghost function Issued(s: Ctl): int, the number of REFs issued so far. No field
     stores it: derive it from the fields, as R2 derives Spent.                            R1, R2
  1. The bound on what is owed: what NOP's guard keeps. Only InvSafe needs it.
  2. Where the pointer is: the row the next REF refreshes, in terms of Issued(s).              R3
  3. The refresh fact, stated per REF NUMBER, forall i :: 0 <= i < Issued(s) ==> …: a lower
     bound on the stamp of the row REF number i refreshed, namely the earliest cycle at which
     REF i could have run. Working out that cycle is yours. A later REF to the same row stamps a
     later cycle, so the fact stays true for every i, not just the last ROWS. No lower bound on
     i: see the checkpoints.                                                               R2, R3
  Checkpoints (each one change to the solution with InvStep's body empty). Inv = true with these
  bodies: two errors, "possible violation of postcondition of forall statement" at InvSafe's
  forall ensures, and "assertion might not hold" at its witness assert. Without line 1: the
  first of those only. Without line 3: the same one error. Without line 2: two errors, "a
  postcondition could not be proved on this return path" at InvStep's ensures (related location:
  your line 3), and "assertion might not hold" at InvSafe's witness assert. Line 3's bound one
  tREFI later than the earliest cycle: one error, InvStep's ensures, related location line 3.
  Line 3 limited to the last ROWS REFs (adding Issued(s) - ROWS <= i), or written per row
  (forall r :: 0 <= r < ROWS ==> s.lastRef[r] >= …) instead of per REF number: "Verification
  out of resource (InvStep)". Both are true, but the step then has to shift every index.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/
ghost function Issued(s: Ctl): int
{
  s.now / tREFI - s.owed
}

ghost predicate Inv(s: Ctl)
  requires Sized(s)
{
  && s.owed <= MaxOwed
  && s.ptr == Issued(s) % ROWS
  // WHY: per REF number, with no lower bound on i; the per-row form runs out of resource.
  && (forall i :: 0 <= i < Issued(s) ==> s.lastRef[i % ROWS] >= (i + 1) * tREFI)
}

// MILESTONE (optional: change or delete)
// Power-up satisfies Inv.
lemma InvInit()
  ensures Inv(Ctl(0, 0, 0, seq(ROWS, r => 0)))
{
}

// MILESTONE (optional: change or delete)
// One enabled command keeps Inv.
lemma InvStep(s: Ctl, c: Cmd)
  requires Sized(s) && Inv(s) && Enabled(s, c)
  ensures Inv(Next(s, c))
{
  // WHY: only for speed. The verifier can prove the step by itself, but may run out of resource
  // first: these lemmas give it the lines of Inv one at a time.
  PtrStep(s, c);
  forall i | 0 <= i < Issued(Next(s, c))
    ensures Next(s, c).lastRef[i % ROWS] >= (i + 1) * tREFI
  {
    StampStep(s, c, i);
  }
}

// The first two lines of Inv after the command.
lemma PtrStep(s: Ctl, c: Cmd)
  requires Sized(s) && Inv(s) && Enabled(s, c)
  ensures Next(s, c).owed <= MaxOwed && Next(s, c).ptr == Issued(Next(s, c)) % ROWS
{
  CycleQuotient(s.now);
}

// The refresh fact after the command, for one REF number i.
lemma StampStep(s: Ctl, c: Cmd, i: int)
  requires Sized(s) && Inv(s) && Enabled(s, c) && 0 <= i < Issued(Next(s, c))
  ensures Next(s, c).lastRef[i % ROWS] >= (i + 1) * tREFI
{
  CycleQuotient(s.now);
  if i < Issued(s) {
    assert s.lastRef[i % ROWS] >= (i + 1) * tREFI;
    assert s.now >= (i + 1) * tREFI;
  } else {
    assert c == REF && i == Issued(s);
  }
}

// What one cycle does to the quotient in Issued.
lemma CycleQuotient(now: nat)
  ensures (now + 1) / tREFI == now / tREFI + Due(now)
{
}

// MILESTONE (optional: change or delete)
// Inv gives Safe.
lemma InvSafe(s: Ctl)
  requires Sized(s) && Inv(s)
  ensures Safe(s)
{
  forall r | 0 <= r < ROWS
    ensures s.now - s.lastRef[r] < (ROWS + MaxOwed) * tREFI
  {
    // WHY: the verifier never picks this index for the refresh fact by itself.
    var i := Issued(s) - ROWS + (r - s.ptr) % ROWS;
    assert i % ROWS == r;
  }
}

// MILESTONE (optional: change or delete)
// Inv holds at the end of every run from a state that satisfies it.
lemma {:induction false} InvRun(s: Ctl, cmds: seq<Cmd>)
  requires Sized(s) && Inv(s) && Runs(s, cmds)
  ensures Inv(After(s, cmds))
  decreases |cmds|
{
  if cmds != [] {
    InvStep(s, cmds[0]);
    InvRun(Next(s, cmds[0]), cmds[1..]);
  }
}

/* SKELETON · RunSafe
  Safe alone is not kept by a step: a row last refreshed 87 cycles ago is Safe, and one NOP later
  it is not. So carry Inv along the run and conclude Safe at the end. The milestones above are
  that plan: prove them first, or your own versions of them.
  1. InvInit: once Inv is right there is nothing to write.
  2. InvStep: nothing to write either: the verifier unfolds Next, Due and Inv by itself and does
     the / and % arithmetic by the constants (R1). If it runs out of resource, look at the form
     of your Inv's refresh line (SKELETON · Inv, checkpoints), or assert what one cycle does to
     the quotient: (s.now + 1) / tREFI is s.now / tREFI plus Due(s.now). If that is not enough,
     prove the pointer line and the refresh line in two lemmas of your own, the refresh line for
     one i at a time. The solution does this, only for speed.
  3. InvSafe. Safe is a forall over rows; your refresh fact is a forall over REF numbers. Prove
     each row with a forall statement, forall r | 0 <= r < ROWS ensures … { … }, and in its body
     name the REF number that refreshed row r last: the one among the last ROWS REFs whose row
     is r. The verifier never picks an index for a forall by itself: mention the term with an
     assert about it. That index may be negative (row r not refreshed since power-up): the same
     arithmetic still works, because every stamp is >= 0. Check on paper that line 1 is what
     makes the 88 come out.                                                                R1, R4
  4. InvRun: as M197's SimRun. If cmds != [], call InvStep(s, cmds[0]), then InvRun on
     Next(s, cmds[0]) and cmds[1..].                                                           R5
  5. RunSafe: call InvRun at power-up, then InvSafe at the end state After(…). The verifier
     finds Inv at power-up by itself (that is InvInit's statement); calling InvInit() first does
     no harm.                                                                                  W1
  Checkpoints. The stub as given (Inv still true, empty bodies): two errors, "a postcondition
  could not be proved on this return path", at InvSafe's ensures Safe(s) and at RunSafe's
  ensures. InvInit, InvStep and InvRun already verify, because any lemma about true does: they
  are not done until Inv is. The rest are each one change to the solution. InvSafe with an
  empty body: "a postcondition could not be proved on this return path" at ensures Safe(s)
  (related location: Safe's body). InvSafe without the witness assert: "possible violation of
  postcondition of forall statement" at its forall ensures. InvRun with an empty body, or
  without its recursive call: "a postcondition could not be proved on this return path" at
  ensures Inv(After(s, cmds)), printed three times, with related locations your lines 1, 2
  and 3 (the summary line says 3 errors). InvRun without the InvStep call still verifies with
  the three-line Inv of SKELETON · Inv (line 2 calling Issued(s)), because the verifier redoes
  InvStep's proof inside InvRun; with Issued's body pasted into line 2 in place of the call it
  then runs out of resource (InvRun), and the call fixes it. RunSafe without the InvRun call:
  "a precondition for this call could not be proved" at the InvSafe call, printed three times
  (related locations: requires Inv(s), and your lines 1, 2 and 3; the summary says 3 errors).
  RunSafe without the InvSafe call: one error at ensures Safe(After(…)).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma RunSafe(cmds: seq<Cmd>)
  requires Runs(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds)
  ensures Safe(After(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds))
// END SPEC
{
  InvRun(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds);
  InvSafe(After(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safe is about rows, but the controller works in REF numbers: REF 0, 1, 2, … refreshes rows
    0, 1, …, 7, 0, … in turn. Count the REFs issued so far from now and owed (R2), say where REF
    number i went and how early it could have run (it needs a REF owed), and keep the pointer in
    step with the count (R3). Safe for row r then looks at the last REF that went to row r: one
    of the last ROWS, and the verifier needs its number named (R4). InvRun and RunSafe are R5
    and W1, as in M197.
H2. Issued(s) = s.now / tREFI - s.owed. Inv: owed <= MaxOwed; ptr == Issued(s) % ROWS; and for
    every REF number i below Issued(s), lastRef[i % ROWS] >= (i + 1) * tREFI (REF i needed
    now / tREFI >= i + 1 when it ran). InvInit and InvStep then have empty bodies. InvSafe: for
    row r take i := Issued(s) - ROWS + (r - s.ptr) % ROWS; i % ROWS == r, and
    now < (Issued(s) + MaxOwed + 1) * tREFI <= (i + 1) * tREFI + 88.
H3. ghost function Issued(s: Ctl): int { s.now / tREFI - s.owed }
    Inv:  && s.owed <= MaxOwed
          && s.ptr == Issued(s) % ROWS
          && (forall i :: 0 <= i < Issued(s) ==> s.lastRef[i % ROWS] >= (i + 1) * tREFI)
    InvSafe: forall r | 0 <= r < ROWS
               ensures s.now - s.lastRef[r] < (ROWS + MaxOwed) * tREFI
             {
               var i := Issued(s) - ROWS + (r - s.ptr) % ROWS;
               assert i % ROWS == r;
             }
    RunSafe: InvRun(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds);
             InvSafe(After(Ctl(0, 0, 0, seq(ROWS, r => 0)), cmds));
*/
