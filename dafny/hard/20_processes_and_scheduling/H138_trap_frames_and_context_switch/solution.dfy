// H138 | Trap frames and context switch restore user registers | 30-60 min | state machine, ghost datatype field, nested sequence updates, stack of frames, learner-written inductive invariant, current vs other thread, trace induction, induction along a trace segment, naming one step of a trace, forall statement, milestones, processes, trap frames, context switch, x86-64 pt_regs, xv6 swtch
// GOAL
//   One CPU runs NT = 3 threads (0..2). A frame is a seq<int> of NREGS = 8 registers (rax, rbx,
//   rcx, rdx, rsi, rdi, rsp, rip). St is the kernel state: cur, the running thread; mode, User
//   or Kernel; regs, the CPU's registers; kstack[t], thread t's kernel stack of saved frames,
//   bottom first (its length is t's trap nesting depth); ctx[t], the kernel registers that
//   Switch saved when t was switched out; userRegs[t], t's registers at its last entry from
//   User mode (a ghost field: proof bookkeeping, not kernel data); toUser, "the last step
//   returned to User mode". Shape(s): every table has one entry per thread and cur names one.
//   Steps, each one atomic step of the CPU: Trap (an interrupt, exception or system call, in
//   either mode: a trap in Kernel mode nests) pushes regs onto kstack[cur] and enters Kernel
//   mode, and from User mode it also records userRegs[cur] := regs; KernelWork(r) and
//   UserWork(r) let kernel or user code leave any 8 registers r; Iret pops the top frame into
//   regs and, if that empties the stack, returns to User mode; Switch(t), in Kernel mode, saves
//   regs into ctx[cur], loads ctx[t] and makes t the running thread. toUser is true exactly
//   after an Iret that empties the stack. Init: thread 0 runs in User mode with
//   regs == userRegs[0] and an empty kernel stack; threads 1 and 2 were preempted earlier, so
//   each has its user frame on its stack. Next(s, s'): some step leads from s to s'.
//   IsTrace(tr): tr[0] satisfies Init and every two neighbours are one Next step apart.
//   Safety(s): Shape, and after a return to User mode the registers are exactly the running
//   thread's registers at its last entry from User mode. Prove Safe: every state of every
//   trace satisfies Safety. Then prove RoundTrip, which mentions no bookkeeping: if the thread
//   c running at index i traps from User mode, and index j is c's next time in User mode, then
//   tr[j].regs == tr[i].regs. Safety is not kept by the steps on its own: you design the
//   inductive invariant Inv (its body is the hole). The milestones are InvAt (Inv at every
//   index of a trace) and UserRegsKept (userRegs[c] does not change while c is not running
//   in User mode). Named subset, modeled on x86-64 interrupt entry (the CPU and entry code
//   push the interrupted registers as a pt_regs frame on the thread's kernel stack; iret pops
//   it), with ctx as xv6-riscv's struct context saved and loaded by swtch (xv6 itself keeps
//   user registers in a per-process trapframe page, saved by uservec and restored by userret,
//   not on the kernel stack): one frame holds all 8 registers (no hardware/software halves,
//   no FPU state, no flags), one CPU, no address-space switch, no signals.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The number of threads, 0..2.
const NT: int := 3
// The number of registers in a frame: rax, rbx, rcx, rdx, rsi, rdi, rsp, rip are indices 0..7.
const NREGS: int := 8

// The CPU runs user code or kernel code.
datatype Mode = User | Kernel

// The kernel state; userRegs is proof bookkeeping (ghost).
datatype St = St(cur: int, mode: Mode, regs: seq<int>, kstack: seq<seq<seq<int>>>,
                 ctx: seq<seq<int>>, ghost userRegs: seq<seq<int>>, toUser: bool)

// One entry per thread in every table, and cur names a thread.
ghost predicate Shape(s: St)
{
  |s.kstack| == NT && |s.ctx| == NT && |s.userRegs| == NT && 0 <= s.cur < NT
}

// Thread 0 runs in User mode; threads 1 and 2 were preempted, each with its user frame saved.
ghost predicate Init(s: St)
{
  && Shape(s)
  && s.cur == 0 && s.mode == User && !s.toUser
  && (forall t :: 0 <= t < NT ==> |s.userRegs[t]| == NREGS)
  && s.regs == s.userRegs[0]
  && s.kstack[0] == []
  && (forall t :: 0 < t < NT ==> s.kstack[t] == [s.userRegs[t]])
}

// A trap pushes the registers as a frame; from User mode it also records them in userRegs.
ghost predicate Trap(s: St, s': St)
{
  && Shape(s)
  && s' == s.(mode := Kernel,
              kstack := s.kstack[s.cur := s.kstack[s.cur] + [s.regs]],
              userRegs := if s.mode == User then s.userRegs[s.cur := s.regs] else s.userRegs,
              toUser := false)
}

// Kernel code runs and may leave any registers.
ghost predicate KernelWork(s: St, s': St, r: seq<int>)
{
  Shape(s) && s.mode == Kernel && |r| == NREGS && s' == s.(regs := r, toUser := false)
}

// User code runs and may leave any registers.
ghost predicate UserWork(s: St, s': St, r: seq<int>)
{
  Shape(s) && s.mode == User && |r| == NREGS && s' == s.(regs := r, toUser := false)
}

// iret pops the top frame into the registers; popping the last frame returns to User mode.
ghost predicate Iret(s: St, s': St)
{
  && Shape(s) && s.mode == Kernel && s.kstack[s.cur] != []
  && var st := s.kstack[s.cur];
     var rest := st[..|st| - 1];
     s' == s.(regs := st[|st| - 1], kstack := s.kstack[s.cur := rest],
              mode := if rest == [] then User else Kernel, toUser := rest == [])
}

// switch_to(t): save the kernel registers of the running thread in ctx, load t's.
ghost predicate Switch(s: St, s': St, t: int)
{
  && Shape(s) && s.mode == Kernel && 0 <= t < NT && t != s.cur
  && s' == s.(ctx := s.ctx[s.cur := s.regs], regs := s.ctx[t], cur := t, toUser := false)
}

ghost predicate Next(s: St, s': St)
{
  || Trap(s, s') || Iret(s, s')
  || (exists r :: KernelWork(s, s', r)) || (exists r :: UserWork(s, s', r))
  || (exists t :: Switch(s, s', t))
}

// After a return to User mode, the registers are the ones the thread entered the kernel with.
ghost predicate Safety(s: St)
{
  Shape(s) && (s.toUser ==> s.regs == s.userRegs[s.cur])
}

ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept: from a state where the running thread's kernel stack
  holds one frame that is NOT its userRegs, Iret returns to User mode with the wrong registers.
  No run reaches that state, but Safety does not say so. Write one conjunct per line, with a
  comment naming its role, so that an error's related location points at the one a step broke.
  Dafny checks that every step keeps Inv by itself (inside InvAt below): with a good Inv no
  step needs a proof line. Push, pop and one-entry updates of the nested sequences are known
  without help (R1, R2); W1 is a pop worked through. The solution's Inv has five roles; three
  are given here, and finding the other two is the exercise.
  1. Shape, first, so that the lines below index the tables safely.                          R2
  2. The mode tells the running thread's nesting depth: User exactly when its stack is
     empty.                                                                                   R1
  5. Safety's second half, last.
  3, 4. Roles 1, 2 and 5 are not inductive. With them alone (and the other bodies from the
     solution): 2 errors, "a postcondition could not be proved on this return path" in InvAt
     at `if k > 0 {`, related locations InvAt's ensures and roles 2 and 5. The related
     location is the conjunct a step BROKE, not the missing one (R4): for each, ask which step
     breaks it, from which state your Inv still allows that no run reaches, and add one
     conjunct that rules that state out. Both missing roles are about the stacks of threads
     that are not running now (R3); W1 shows the kind of fact that carries a frame through a
     pop. Each one you add removes one of the 2 errors, and the solution needs no other
     line for it.                                                                     R3, R1, R2
  Checkpoints, with every other body from the solution. Inv left `true` (the stub's): 7
  errors, all "a postcondition could not be proved on this return path": 5 in UserRegsKept at
  `if k > lo {` (related location Shape's body: `true` gives no Shape), 1 in Safe and 1 in
  RoundTrip. The solution's Inv (H3) without role 1: 11 errors, "index out of range" on each
  table index in roles 2-5 (5), the same 5 in UserRegsKept, and 1 in Safe. Roles 1, 2 and 5
  only: the 2 errors above. Roles 1, 2, 4 and 5: 1 error there, related location role 2.
  Roles 1, 2, 3 and 5: 1 error there, related location role 5. All five without role 2: 2
  errors there, related locations roles 3 and 4. All five without role 5: 2 errors,
  in Safe and in RoundTrip.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

ghost predicate Inv(s: St)
{
  // 1. shape
  && Shape(s)
  // 2. User mode exactly when the running thread has no frame
  && (s.mode == User <==> s.kstack[s.cur] == [])
  // 3. every thread that is not running has a frame
  // WHY: Switch(t) has no guard on t's stack; this is what keeps role 2 true after it.
  && (forall t :: 0 <= t < NT && t != s.cur ==> s.kstack[t] != [])
  // 4. every bottom frame is that thread's registers at its last entry from User mode
  && (forall t :: 0 <= t < NT && s.kstack[t] != [] ==> s.kstack[t][0] == s.userRegs[t])
  // 5. Safety's second half
  && (s.toUser ==> s.regs == s.userRegs[s.cur])
}

/* SKELETON · InvAt
  1. Induction on k. For k > 0, the recursive call InvAt(tr, k - 1) is the induction
     hypothesis; IsTrace gives the Next step from tr[k - 1] to tr[k], and Dafny shows that the
     step keeps Inv by itself (with a good Inv): no further line. For k == 0, Init gives Inv:
     no step.                                                                                 R4
  Checkpoint. Without the recursive call: 5 errors, one per conjunct of Inv, "a postcondition
  could not be proved on this return path" at `if k > 0 {`, related locations InvAt's ensures
  and that conjunct.
*/

// MILESTONE (optional: change or delete)
lemma InvAt(tr: seq<St>, k: int)
  requires IsTrace(tr) && 0 <= k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    InvAt(tr, k - 1);
  }
}

/* SKELETON · UserRegsKept
  1. InvAt at k: it gives Shape(tr[k]) (role 1), so the ensures is well-formed at k.          R4
  2. Induction on k down to lo. For k > lo, call UserRegsKept at k - 1: its requires is the
     caller's with a shorter range, and its ensures gives Shape(tr[lo]) and userRegs[c] at
     k - 1. The step from k - 1 to k is not c running in User mode (the requires at m = k - 1),
     and only a Trap from User mode by the running thread writes userRegs: no further line.
     For k == lo, step 1 already gives everything.                                            R5
  Checkpoints. Without the InvAt call: 5 errors, "a postcondition could not be proved on this
  return path" at `if k > lo {`, related locations the ensures and Shape's body. Without the
  recursive call: the same 5 errors, one of them pointing only at the ensures (the userRegs
  equality).
*/

// MILESTONE (optional: change or delete)
lemma UserRegsKept(tr: seq<St>, c: int, lo: int, k: int)
  requires IsTrace(tr) && 0 <= c < NT && 0 <= lo <= k < |tr|
  requires forall m :: lo <= m < k ==> !(tr[m].mode == User && tr[m].cur == c)
  ensures Shape(tr[lo]) && Shape(tr[k]) && tr[k].userRegs[c] == tr[lo].userRegs[c]
{
  InvAt(tr, k);
  if k > lo {
    UserRegsKept(tr, c, lo, k - 1);
  }
}

/* SKELETON · Safe
  1. One forall statement over the indices of tr, calling InvAt at each. Its body is one lemma
     call, so it needs no `ensures`. Inv(tr[i]) gives Safety(tr[i]) with no step (roles 1 and
     5).                                                                                      R6
  Checkpoint. The empty body: one error, "a postcondition could not be proved on this return
  path", related location Safe's ensures.
*/

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    InvAt(tr, i);
  }
}

/* SKELETON · RoundTrip
  Let c be tr[i].cur. Three facts, one line each:
  1. InvAt at j: Safety's half of Inv (role 5) at j.                                          R4
  2. UserRegsKept from i + 1 to j: userRegs[c] is the same at i + 1 and at j. At i + 1 it is
     tr[i].regs: the step from i (User) to i + 1 (Kernel) can only be a Trap, which records
     the registers. No line for that: tr[i] and tr[i + 1] appear in the requires, so Dafny
     uses IsTrace's link from i to i + 1 and rules out the other steps by itself.         R5, W2
  3. The step into tr[j]: tr[j - 1] is not c in User mode (the requires at k = j - 1), tr[j]
     is, and the only step that enters User mode is an Iret that empties the stack, which
     sets toUser. Dafny does that case analysis by itself, but only once the link from j - 1
     to j is in the proof: name it with one assert.                                           R7
  Then fact 1 at j gives tr[j].regs == userRegs[c], and fact 2 makes that tr[i].regs.
  Checkpoints, with every other body from the solution. The empty body: one error, "a
  postcondition could not be proved on this return path", related location the ensures.
  Without any one of the three lines: the same single error.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma RoundTrip(tr: seq<St>, i: int, j: int)
  requires IsTrace(tr) && 0 <= i < j < |tr|
  requires tr[i].mode == User && tr[i + 1].mode == Kernel
  requires tr[j].mode == User && tr[j].cur == tr[i].cur
  requires forall k :: i < k < j ==> !(tr[k].mode == User && tr[k].cur == tr[i].cur)
  ensures tr[j].regs == tr[i].regs
// END SPEC
{
  InvAt(tr, j);
  // WHY: the step from i into Kernel mode was a Trap, which recorded userRegs[c] := tr[i].regs.
  UserRegsKept(tr, tr[i].cur, i + 1, j);
  // WHY: puts the last link into the proof; only an emptying Iret enters User mode, so toUser.
  assert Next(tr[j - 1], tr[j]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety is about the running thread only, but Switch makes another thread the running
    one, and Iret then returns IT to User mode. So Inv must describe every thread's kernel
    stack, not only cur's (R3): which threads have frames, and what the bottom frame is
    (R1, R2, W1). InvAt is R4, UserRegsKept is R5 (W2), Safe is R6; RoundTrip combines R4, R5
    and one named step of the trace (R7).
H2. Inv: Shape; mode == User exactly when kstack[cur] is empty; every t != cur has a
    nonempty stack; every nonempty stack's bottom frame kstack[t][0] is userRegs[t]; and
    toUser ==> regs == userRegs[cur]. InvAt: `if k > 0 { InvAt(tr, k - 1); }`. UserRegsKept:
    InvAt at k, then the same recursion on k. Safe: a forall statement over InvAt.
H3. && Shape(s)
    && (s.mode == User <==> s.kstack[s.cur] == [])
    && (forall t :: 0 <= t < NT && t != s.cur ==> s.kstack[t] != [])
    && (forall t :: 0 <= t < NT && s.kstack[t] != [] ==> s.kstack[t][0] == s.userRegs[t])
    && (s.toUser ==> s.regs == s.userRegs[s.cur])
    RoundTrip: InvAt(tr, j); UserRegsKept(tr, tr[i].cur, i + 1, j);
               assert Next(tr[j - 1], tr[j]);
*/
