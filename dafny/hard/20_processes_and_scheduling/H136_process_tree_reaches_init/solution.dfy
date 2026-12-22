// H136 | Process tree: every process reaches init | 30-60 min | ghost datatype field, rank invariant, fuel-indexed function, fuel monotonicity lemma, decreases on a rank, {:induction false}, exists witness, learner-written inductive invariant, induction over a trace, forall statement, milestones, state machine, processes
// GOAL
//   A kernel keeps its processes in a slot table procs: seq<Slot>, and a process's PID is its
//   slot index. A slot is Free, or Used(parent, status): parent is the PID of the process's
//   parent, and status is Running or Zombie(code) (the process exited with exit code `code` and
//   its parent has not reaped it yet). INIT = 1 is the init process, which never exits.
//   IsChild(s, p): slot s holds a child of process p. NoDangling(procs) says every used slot
//   other than INIT has a parent that is an in-range used slot other than itself. A state
//   St(procs, born, clock) adds clock, the kernel's tick counter, and born, one entry per slot:
//   born[k] is the tick at which the process in slot k was forked (Linux's task start_time;
//   ghost bookkeeping, so only specs and proofs read it; for a Free slot it means nothing).
//   Up(s, p, n) is the PID reached from p by following parent links at most n times (n is
//   fuel), stopping early at INIT or at a PID that holds no process (out of range, or Free).
//   Init: every slot Free except INIT, which is Used(0, Running) (its parent field 0 stands for
//   Linux's idle task, which the table does not model), every born entry 0, clock 1. Steps,
//   Linux's fork/exit/wait reduced to this subset: Fork(p, c): a running process p forks a child
//   into any Free slot c (PIDs are reused), born at the current tick, and the clock advances;
//   Exit(p, code): a running process p other than INIT becomes Zombie(code) and every child of
//   p is reparented to INIT (forget_original_parent); Reap(p, c): a running process p reaps its
//   zombie child c, whose slot becomes Free. Each step is one atomic step under the kernel lock:
//   nothing else runs meanwhile. No subreapers, no ptrace, no threads, no SIGCHLD. Next(s, s'):
//   one step leads from s to s'. IsTrace(tr): tr[0] satisfies Init, and every two consecutive
//   states are one Next step apart. Safety(s): INIT is used and running, NoDangling holds, no
//   process has a zombie parent, and every used slot p reaches INIT: Up(procs, p, n) == INIT
//   for some n. Prove Safe: Safety holds in every state of every trace. Safety is not
//   inductive: you write the inductive invariant Inv (its body is the hole). PIDs are reused,
//   so a parent's PID can be larger than its child's. The milestones UpMono, InvReach and
//   InvAt carry {:induction false}: Dafny assumes no induction hypothesis for you, so you make
//   the recursive call yourself.
//
// GUIDE
//   Entries R1–R4, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const INIT: int := 1

// A process's status: running, or exited with an exit code and not yet reaped.
datatype Status = Running | Zombie(code: int)
// A slot of the process table: free, or a process with its parent's PID and its status.
datatype Slot = Free | Used(parent: int, status: Status)

// Slot s holds a child of process p.
predicate IsChild(s: Slot, p: int)
{
  s.Used? && s.parent == p
}

// Every used slot other than INIT has a parent: an in-range used slot other than itself.
ghost predicate NoDangling(s: seq<Slot>)
{
  forall c :: 0 <= c < |s| && c != INIT && s[c].Used? ==>
    0 <= s[c].parent < |s| && s[c].parent != c && s[s[c].parent].Used?
}

// The process table, each slot's fork tick (ghost bookkeeping), and the tick counter.
datatype St = St(procs: seq<Slot>, ghost born: seq<nat>, clock: nat)

// Follow parent links from p at most n times; stop early at INIT or at a PID with no process.
ghost function Up(s: seq<Slot>, p: int, n: nat): int
  decreases n
{
  if n == 0 || p == INIT || !(0 <= p < |s|) || s[p].Free? then p
  else Up(s, s[p].parent, n - 1)
}

// Boot: only INIT exists, every born entry is 0, and the clock is 1.
ghost predicate Init(s: St)
{
  && INIT < |s.procs| && |s.born| == |s.procs| && s.clock == 1
  && (forall k :: 0 <= k < |s.procs| ==>
        s.procs[k] == (if k == INIT then Used(0, Running) else Free) && s.born[k] == 0)
}

// Running process p forks a child into the free slot c, born at the current tick.
ghost predicate Fork(s: St, s': St, p: int, c: int)
{
  && 0 <= p < |s.procs| && s.procs[p].Used? && s.procs[p].status.Running?
  && 0 <= c < |s.procs| && |s.born| == |s.procs| && s.procs[c].Free?
  && s' == St(s.procs[c := Used(p, Running)], s.born[c := s.clock], s.clock + 1)
}

// Running process p (not INIT) exits: it becomes a zombie and its children go to INIT.
ghost predicate Exit(s: St, s': St, p: int, code: int)
{
  && 0 <= p < |s.procs| && p != INIT && s.procs[p].Used? && s.procs[p].status.Running?
  && |s'.procs| == |s.procs| && s'.born == s.born && s'.clock == s.clock
  && s'.procs[p] == Used(s.procs[p].parent, Zombie(code))
  && (forall k :: 0 <= k < |s.procs| && k != p ==>
        s'.procs[k] == (if IsChild(s.procs[k], p) then s.procs[k].(parent := INIT) else s.procs[k]))
}

// Running process p reaps its zombie child c: slot c becomes free.
ghost predicate Reap(s: St, s': St, p: int, c: int)
{
  && 0 <= p < |s.procs| && s.procs[p].Used? && s.procs[p].status.Running?
  && 0 <= c < |s.procs| && IsChild(s.procs[c], p) && s.procs[c].status.Zombie?
  && s' == s.(procs := s.procs[c := Free])
}

// One step of some kind, with some parameters.
ghost predicate Next(s: St, s': St)
{
  || (exists p, c :: Fork(s, s', p, c))
  || (exists p, code :: Exit(s, s', p, code))
  || (exists p, c :: Reap(s, s', p, c))
}

// A run from boot: Init first, then one Next step between neighbours.
ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}

// INIT runs, no dangling parent, no zombie parent, and every process reaches INIT.
ghost predicate Safety(s: St)
{
  && INIT < |s.procs| && s.procs[INIT].Used? && s.procs[INIT].status.Running?
  && NoDangling(s.procs)
  && (forall c :: 0 <= c < |s.procs| && c != INIT && s.procs[c].Used? ==>
        s.procs[s.procs[c].parent].status.Running?)
  && (forall p :: 0 <= p < |s.procs| && s.procs[p].Used? ==>
        exists n: nat :: Up(s.procs, p, n) == INIT)
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a ghost predicate on one state, one conjunct per line, each with a comment
  naming its role, so that an error's related location points at the conjunct that fails.
  The solution's roles, in this order (the formulas are yours; H3 gives them):
    1. shape: the sizes and the index that the later conjuncts read;
    2. INIT: facts about INIT's own slot and its tick (Exit is the step that needs the tick: it
       makes INIT the parent of the orphans, and role 4 must hold for them too);
    3. parents: what kind of slot the parent of every other process is;
    4. the rank: an order between every process other than INIT and its parent that no step
       breaks (not the PID: PIDs are reused);
    5. the clock: how the born entries compare with the clock.
  Each role holds at Init. With all five, one Next step keeps Inv with no step of yours (see
  InvAt), and Safety follows from Inv through InvReach (see InvSafety).
  Checkpoints, each on a copy of your finished file. The results below are for the solution's
  wording of the roles; yours can change a count, and the text says where it changes more. Without
  role 2: four errors (three with some wordings), "a postcondition could not be proved on this
  return path": at InvAt's `if i > 0` line, related location role 3, and at InvSafety's `{`,
  related locations Safety's two INIT conjuncts. Without INIT's tick in role 2, one of two
  results, depending on your wording: "Verification out of resource (InvAt)" at InvAt's name,
  counted as 0 errors, 1 out of resource (the solution's wording), or one error at InvAt's
  `if i > 0`, related location role 4 (Traps: how to find the step that breaks it). With role 3
  weakened so that a zombie may still be a parent: two errors, one at InvAt's `if i > 0`, related
  location role 3, and one at InvSafety's `{`, related location Safety's no-zombie-parent
  conjunct. Without role 4: three errors: "decreases clause might not decrease" at InvReach's
  recursive call; one at InvAt's `if i > 0`, related location role 3; one at InvSafety's `{`,
  related location NoDangling's forall (its part parent != c is the one that is lost; if your role
  3 says parent != c itself, for example through NoDangling, only the first error is left).
  Without role 5: one error at InvAt's `if i > 0`, related location role 4. Without role 1: about
  a dozen errors, most of them "index out of range", the first inside Inv.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

ghost predicate Inv(s: St)
{
  // 1. shape
  && INIT < |s.procs| && |s.born| == |s.procs|
  // 2. INIT is used, running, born at tick 0
  && s.procs[INIT].Used? && s.procs[INIT].status.Running? && s.born[INIT] == 0
  // 3. every other process has an in-range, used, running parent
  && (forall c :: 0 <= c < |s.procs| && c != INIT && s.procs[c].Used? ==>
        0 <= s.procs[c].parent < |s.procs| && s.procs[s.procs[c].parent].Used?
        && s.procs[s.procs[c].parent].status.Running?)
  // 4. rank: the parent was born strictly earlier
  && (forall c :: 0 <= c < |s.procs| && c != INIT && s.procs[c].Used? ==>
        s.born[s.procs[c].parent] < s.born[c])
  // 5. clock: every process was born before the current tick
  && (forall c :: 0 <= c < |s.procs| && s.procs[c].Used? ==> s.born[c] < s.clock)
}

/* SKELETON · UpMono
  1. Induction on the fuel n. In the case where Up takes a step (n > 0, p is not INIT, p is an
     in-range used slot), call UpMono at the parent with n - 1 and m - 1 (the induction
     hypothesis). Every other case stops at p for any fuel: no call.                         R1
  2. The default termination measure is the parameters in order (s, p, n, m), and p changes
     arbitrarily: add `decreases n`.                                                        R2
  Checkpoints. Without the call: one error, "a postcondition could not be proved on this
  return path", at the `if` line, related location the ensures. With the call but without
  `decreases n`: "cannot prove termination; try supplying a decreases clause" at the call.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} UpMono(s: seq<Slot>, p: int, n: nat, m: nat)
  requires Up(s, p, n) == INIT && n <= m
  ensures Up(s, p, m) == INIT
  decreases n
{
  if n > 0 && p != INIT && 0 <= p < |s| && s[p].Used? {
    UpMono(s, s[p].parent, n - 1, m - 1);
  }
}

/* SKELETON · InvReach
  1. Induction on the rank born[p], not on p: `decreases s.born[p]`. INIT reaches itself with
     no step. For p != INIT, name the parent q; role 4 orders q before p.                    R2
  2. Call InvReach at q (the induction hypothesis: q reaches INIT with fuel born[q] + 1).    R2
  3. Up from p takes one step to q, so p needs fuel born[q] + 1 from q, and has born[p], which
     is at least as much: UpMono from born[q] + 1 to born[p].                           R1, W1
  Checkpoints, each on a copy of the solution. Without the UpMono call: one error, "a
  postcondition could not be proved on this return path" at the `if p != INIT` line, related
  location the ensures. Without the recursive call: "a precondition for this call could not
  be proved" at the UpMono call, related location its requires Up(s, p, n) == INIT. Without
  `decreases s.born[p]`: "cannot prove termination; try supplying a decreases clause" at the
  recursive call.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} InvReach(s: St, p: int)
  requires Inv(s) && 0 <= p < |s.procs| && s.procs[p].Used?
  ensures Up(s.procs, p, s.born[p] + 1) == INIT
  decreases s.born[p]  // WHY: p changes arbitrarily (PIDs are reused); the rank born[p] goes down
{
  if p != INIT {
    var q := s.procs[p].parent;
    InvReach(s, q);
    UpMono(s.procs, q, s.born[q] + 1, s.born[p]);  // WHY: q's fuel born[q] + 1 is at most p's remaining born[p]
  }
}

/* SKELETON · InvAt
  1. Induction on i: if i > 0, call InvAt at i - 1 (the induction hypothesis). That is the
     whole body: Init gives Inv at i == 0 with no step, and IsTrace's Next step from tr[i - 1]
     to tr[i] keeps your Inv with no step lemma: the verifier opens Next's three exists and
     each step's effect by itself. If your Inv is not inductive, the error lands here, at
     `if i > 0`, with the related location naming the conjunct a step breaks.               R4, W2
  Checkpoint. Empty body: five errors, "a postcondition could not be proved on this return
  path" at InvAt's `{`, related locations ensures Inv(tr[i]) and, one each, born's length in
  role 1, the three parts of role 2, and role 3.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} InvAt(tr: seq<St>, i: int)
  requires IsTrace(tr) && 0 <= i < |tr|
  ensures Inv(tr[i])
{
  if i > 0 {
    InvAt(tr, i - 1);
  }
}

/* SKELETON · InvSafety
  1. INIT runs, NoDangling and no zombie parent follow from roles 1-4 with no step (role 4
     gives parent != c: a strict order is irreflexive).
  2. Reaching INIT: one forall statement over the used slots p, with ensures
     exists n: nat :: Up(s.procs, p, n) == INIT. In its body, call InvReach at p: its ensures
     mentions Up(s.procs, p, s.born[p] + 1), which is the witness.                      R3, W3
  Checkpoints. Without the InvReach call: one error, "possible violation of postcondition of
  forall statement" at the forall statement's ensures line. Empty body: one error, "a
  postcondition could not be proved on this return path" at InvSafety's `{`, related
  locations ensures Safety(s) and Safety's last conjunct (every used slot reaches INIT).
*/

// MILESTONE (optional: change or delete)
lemma InvSafety(s: St)
  requires Inv(s)
  ensures Safety(s)
{
  forall p | 0 <= p < |s.procs| && s.procs[p].Used?
    ensures exists n: nat :: Up(s.procs, p, n) == INIT
  {
    InvReach(s, p);
  }
}

/* SKELETON · Safe
  1. One forall statement over 0 <= i < |tr| with ensures Safety(tr[i]); in its body, InvAt at
     i, then InvSafety at tr[i].                                                             W3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path" at Safe's `{`, related location the ensures. Without the InvSafety call: one error,
  "possible violation of postcondition of forall statement" at the forall statement's ensures
  line, related location Safety's last conjunct. Without the InvAt call: five errors, "a
  precondition for this call could not be proved" at the InvSafety call, related locations its
  requires Inv(s) and one conjunct each (the two parts of role 1, the three of role 2).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr|
    ensures Safety(tr[i])
  {
    InvAt(tr, i);
    InvSafety(tr[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (Inv SKELETON). Safety's "every process reaches INIT" is not a fact about
    one step: build it from a local rank. PIDs are reused, so the PID is no rank; the frozen
    ghost born is. Then UpMono is R1 (fuel monotonicity), InvReach is R2 (induction on a rank)
    plus UpMono, InvAt is R4, InvSafety is R3 + W3, and Safe is W3 again.
H2. Inv: INIT is a slot and born matches procs in length; INIT is Used, Running and born 0;
    every other used slot's parent is in range, Used and Running; that parent's born is smaller;
    every used slot's born is below clock. Fork needs the clock conjunct (the child's tick
    beats its parent's), Exit needs born[INIT] == 0 (orphans go to INIT;
    born[INIT] below every other used slot's born also works), Reap needs the running-parent
    conjunct (a zombie has no children to leave dangling).
H3. && INIT < |s.procs| && |s.born| == |s.procs|
    && s.procs[INIT].Used? && s.procs[INIT].status.Running? && s.born[INIT] == 0
    && (forall c :: 0 <= c < |s.procs| && c != INIT && s.procs[c].Used? ==>
          0 <= s.procs[c].parent < |s.procs| && s.procs[s.procs[c].parent].Used?
          && s.procs[s.procs[c].parent].status.Running?)
    && (forall c :: 0 <= c < |s.procs| && c != INIT && s.procs[c].Used? ==>
          s.born[s.procs[c].parent] < s.born[c])
    && (forall c :: 0 <= c < |s.procs| && s.procs[c].Used? ==> s.born[c] < s.clock)
    UpMono:   if n > 0 && p != INIT && 0 <= p < |s| && s[p].Used? { UpMono(s, s[p].parent, n - 1, m - 1); }
    InvReach: decreases s.born[p]; if p != INIT { var q := s.procs[p].parent; InvReach(s, q);
              UpMono(s.procs, q, s.born[q] + 1, s.born[p]); }
    InvAt:    if i > 0 { InvAt(tr, i - 1); }
*/
