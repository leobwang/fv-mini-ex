// H141 | Futex mutex: mutual exclusion and no lost wakeup | 60-120 min | ghost state machine, threads as seq of pcs, exists introduction and elimination, such-that, if-such-that, forall statement, frame lemma, intermediate state, learner-written inductive invariant, trace induction, milestones, processes, futex, Drepper take 3
// GOAL
//   Three threads share one mutex built on a Linux futex, as in Drepper's "Futexes Are Tricky",
//   mutex take 3 (the xchg version). val is the lock word: 0 free, 1 locked, 2 locked with
//   possible waiters. pcs[t] is thread t's pc (program counter: the step it runs next). Each step
//   is atomic (at most one instruction on val), under sequential consistency (every thread sees
//   one global order of steps; no weak memory). Lock: L0 c := cmpxchg(val, 0, 1) (write 1 if val
//   is 0; return the old val): c == 0 enters CS, c == 2 goes to L2, any other c to L1. L1 and L3:
//   c := xchg(val, 2) (write 2, return the old val): c == 0 enters CS, else L2. L2:
//   futex_wait(val, 2), one atomic check-and-sleep in the kernel: if val == 2 the thread sleeps
//   (Sleep, on the futex's wait queue), otherwise it returns at once to L3. CS is the critical
//   section; leaving it starts unlock at U0. Unlock: U0 old := atomic_dec(val) (subtract 1,
//   return the old val): old == 1 means no waiters, done (back to L0); otherwise U1 val := 0,
//   then U2 futex_wake(val, 1): one sleeping thread w, any one, resumes at L3 (WakeOne), or
//   nobody if none sleeps (WakeNone); done. Not modelled: spurious wakeups, signals, timeouts,
//   waking more than one thread, and integer wraparound (val is an int). St is the state;
//   ThreadStep(s, s', t): thread t takes one step from s to s'; Next(s, s'): some thread does.
//   IsTrace(tr): tr[0] satisfies Init (val 0, all three threads at L0) and every two neighbours
//   are one Next step apart. Any(s, p): some thread is at pc p. Owner(p): p is CS or U0.
//   Safety(s) is MutualExclusion (at most one thread is at CS or U0) and NoLostWakeup: if some
//   thread sleeps, then val == 2 while a thread is at CS or U0 (its atomic_dec will see 2 and
//   take the wake path), or a thread is at U1 or U2 (a wake is on its way), or a thread is at L3
//   (a woken thread has not yet retaken val). Prove Safe: every state of every trace is safe.
//   Safety is not inductive: you design the inductive invariant Inv (its body is the hole). The
//   milestones are a frame lemma for Any (one thread moved), the step lemma InvStep (Inv before
//   a Next step gives Inv after it), InvSafe (Inv gives Safety) and InvAt (Inv at every index of
//   a trace; its base case is Init ==> Inv, which Dafny proves by itself).
//
// GUIDE
//   Entries R1–R6, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A thread's next step. Lock: L0 cmpxchg, L1 xchg, L2 futex_wait, Sleep on the futex queue,
// L3 xchg after waking. CS: the critical section. Unlock: U0 atomic_dec, U1 store 0, U2 wake.
datatype Pc = L0 | L1 | L2 | L3 | Sleep | CS | U0 | U1 | U2

// val: the lock word (0 free, 1 locked, 2 locked with possible waiters); pcs[t]: thread t's pc
datatype St = St(val: int, pcs: seq<Pc>)

ghost predicate Init(s: St)
{
  s == St(0, [L0, L0, L0])
}

// L0: c := cmpxchg(val, 0, 1). c == 0: the lock was free and is ours; c == 2: wait; else L1.
ghost predicate Cmpxchg(s: St, s': St, t: int)
{
  && 0 <= t < |s.pcs| && s.pcs[t] == L0
  && s' == if s.val == 0 then St(1, s.pcs[t := CS])
           else s.(pcs := s.pcs[t := if s.val == 2 then L2 else L1])
}

// L1 and L3: c := xchg(val, 2). c == 0: the lock was free and is ours; else wait.
ghost predicate Xchg(s: St, s': St, t: int)
{
  && 0 <= t < |s.pcs| && (s.pcs[t] == L1 || s.pcs[t] == L3)
  && s' == St(2, s.pcs[t := if s.val == 0 then CS else L2])
}

// L2: futex_wait(val, 2), atomically: sleep if val == 2, else return at once.
ghost predicate Wait(s: St, s': St, t: int)
{
  && 0 <= t < |s.pcs| && s.pcs[t] == L2
  && s' == s.(pcs := s.pcs[t := if s.val == 2 then Sleep else L3])
}

// CS: leave the critical section and start unlock.
ghost predicate Leave(s: St, s': St, t: int)
{
  0 <= t < |s.pcs| && s.pcs[t] == CS && s' == s.(pcs := s.pcs[t := U0])
}

// U0: old := atomic_dec(val). old == 1: nobody waits, done; else go on to U1.
ghost predicate Dec(s: St, s': St, t: int)
{
  && 0 <= t < |s.pcs| && s.pcs[t] == U0
  && s' == St(s.val - 1, s.pcs[t := if s.val == 1 then L0 else U1])
}

// U1: val := 0.
ghost predicate Store(s: St, s': St, t: int)
{
  0 <= t < |s.pcs| && s.pcs[t] == U1 && s' == St(0, s.pcs[t := U2])
}

// U2: futex_wake(val, 1) wakes the sleeping thread w, which resumes at L3; t is done.
ghost predicate WakeOne(s: St, s': St, t: int, w: int)
{
  && 0 <= t < |s.pcs| && s.pcs[t] == U2
  && 0 <= w < |s.pcs| && s.pcs[w] == Sleep
  && s' == s.(pcs := s.pcs[t := L0][w := L3])
}

// U2 when no thread sleeps: futex_wake wakes nobody; t is done.
ghost predicate WakeNone(s: St, s': St, t: int)
{
  && 0 <= t < |s.pcs| && s.pcs[t] == U2
  && (forall w :: 0 <= w < |s.pcs| ==> s.pcs[w] != Sleep)
  && s' == s.(pcs := s.pcs[t := L0])
}

ghost predicate ThreadStep(s: St, s': St, t: int)
{
  || Cmpxchg(s, s', t) || Xchg(s, s', t) || Wait(s, s', t) || Leave(s, s', t)
  || Dec(s, s', t) || Store(s, s', t) || WakeNone(s, s', t)
  || (exists w :: WakeOne(s, s', t, w))
}

ghost predicate Next(s: St, s': St)
{
  exists t :: ThreadStep(s, s', t)
}

// some thread is at pc p
ghost predicate Any(s: St, p: Pc)
{
  exists i :: 0 <= i < |s.pcs| && s.pcs[i] == p
}

// the thread owns the mutex: inside the critical section, or about to release it
predicate Owner(p: Pc) { p == CS || p == U0 }

ghost predicate MutualExclusion(s: St)
{
  forall i, j :: 0 <= i < |s.pcs| && 0 <= j < |s.pcs| && Owner(s.pcs[i]) && Owner(s.pcs[j]) ==> i == j
}

// a sleeping thread is not forgotten: an owner's atomic_dec will see 2, or a wake is on its
// way, or a woken thread has not yet retaken val
ghost predicate NoLostWakeup(s: St)
{
  Any(s, Sleep) ==> (s.val == 2 && (Any(s, CS) || Any(s, U0))) || Any(s, U1) || Any(s, U2) || Any(s, L3)
}

ghost predicate Safety(s: St)
{
  MutualExclusion(s) && NoLostWakeup(s)
}

ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours: a predicate on one state that holds at Init, is kept by every Next step, and
  gives Safety. Safety alone is not kept. From a state with one thread at CS and val == 0, a
  cmpxchg at L0 succeeds and puts a second thread in CS; no run reaches that state, but Safety
  does not say so. Inv must tie val to where the threads are. Its roles, one conjunct per line,
  each with a comment naming its role, so that an error's related location points at the one
  that fails (the formulas are yours; H3 gives them):
    1. at most one thread HOLDS the lock, where "holds" is a set of pcs you choose, at least the
       owners CS and U0: the pcs at which val records that this thread has the lock;
    2. a thread that holds the lock makes val nonzero;
    3. a nonzero val has a thread that holds the lock (state it with Any, so that the frame
       milestone below covers it);
    4. no lost wakeup.
  Write "holds" as your own predicate on a Pc, outside the spec. Dafny checks Init ==> Inv by
  itself (InvAt's base case), and InvSafe below needs no step either, if your roles are right.
  The file as you get it (Inv `true`, every body empty) shows four errors: two at InvSafe's `{`,
  one at AnyFrame's and one at Safe's. InvStep and InvAt pass there only because Inv is `true`;
  they start to fail once you write a real Inv.
  Checkpoints, with every other body from the solution (InvStep laid out as its SKELETON). All
  errors say "a postcondition could not be proved on this return path". Inv left `true` (the
  stub's): two errors at InvSafe's `{`, related locations MutualExclusion and NoLostWakeup.
  Inv := Safety alone: two errors in InvStep at `} else {`, related locations MutualExclusion and
  NoLostWakeup (Safety is not kept). "Holds" = the owners CS and U0 and nothing else (role 3
  over Any(s, CS) || Any(s, U0)): two errors at `} else {`, related locations roles 2 and 3; some
  step reaches a state your roles do not describe. Without role 1: one error at `} else {`
  (role 2) and one at InvSafe's `{` (MutualExclusion). Without role 2: one error at `} else {`,
  role 1. Without role 3: one error at `} else {`, role 4. Without role 4: one error at
  InvSafe's `{` (NoLostWakeup).
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// the thread holds the lock: val records it until the U1 store (atomic_dec of a 2 leaves 1)
predicate Holds(p: Pc) { p == CS || p == U0 || p == U1 }

ghost predicate Inv(s: St)
{
  // 1. at most one holder
  && (forall i, j :: 0 <= i < |s.pcs| && 0 <= j < |s.pcs| && Holds(s.pcs[i]) && Holds(s.pcs[j]) ==> i == j)
  // 2. a holder makes val nonzero
  && (forall i :: 0 <= i < |s.pcs| && Holds(s.pcs[i]) ==> s.val != 0)
  // 3. a nonzero val has a holder
  && (s.val != 0 ==> Any(s, CS) || Any(s, U0) || Any(s, U1))
  // 4. no lost wakeup
  && NoLostWakeup(s)
}

/* SKELETON · AnyFrame
  When thread t moves and nobody else does, Any changes only at the pcs t left and entered.
  1. Forward (the second ensures): a forall statement over every p other than t's old pc with
     Any(s, p), with ensures Any(s', p). In its body, name the thread at p with :| (exists
     elimination), then give Dafny the witness term in s' with an assert (exists
     introduction): that thread is not t, so it is still at p.                        R1, R2, R3
  The first ensures (t's new pc is occupied) and the third (backward: a pc occupied in s' other
  than t's new one was occupied in s) need no step. In both, the term that names the witness
  is already in the proof: s'.pcs[t] in the first, and in the third the hypothesis Any(s', p)
  hands Dafny a thread k with s'.pcs[k] == p, from which it reads s.pcs[k] itself.       W1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path" at AnyFrame's `{`, related location the second ensures. Step 1 without its assert:
  "possible violation of postcondition of forall statement" at the forall's ensures line,
  related location Any's body.
*/

// MILESTONE (optional: change or delete)
lemma AnyFrame(s: St, s': St, t: int)
  requires 0 <= t < |s.pcs| == |s'.pcs| && s'.pcs == s.pcs[t := s'.pcs[t]]
  ensures Any(s', s'.pcs[t])
  ensures forall p :: p != s.pcs[t] && Any(s, p) ==> Any(s', p)
  ensures forall p :: p != s'.pcs[t] && Any(s', p) ==> Any(s, p)
{
  forall p | p != s.pcs[t] && Any(s, p)
    ensures Any(s', p)
  {
    var k :| 0 <= k < |s.pcs| && s.pcs[k] == p;
    // WHY: Dafny never invents a witness; this puts s'.pcs[k] into the proof.
    assert s'.pcs[k] == p;
  }
}

/* SKELETON · InvStep
  1. Next(s, s') says only that SOME thread steps. Name it: var t :| ThreadStep(s, s', t);  R4
  2. WakeOne moves two threads, and it hides a second exists (the woken thread w). Split on it
     with `if w :| WakeOne(s, s', t, w) { … } else { … }`: inside the then-branch w is named;
     in the else-branch every other step moves t alone.                                    R5
  3. else-branch: AnyFrame(s, s', t). Then Dafny unfolds the step and Inv by itself.     W2
  4. then-branch: two moves in a row, t's and then w's. Name the state m between them (t is
     done, w still asleep) and call AnyFrame once per move.                              R6, W2
  Checkpoints, on a copy of the solution. Empty body: two errors, "a postcondition could not be
  proved on this return path" at InvStep's `{`, related locations roles 3 and 4 of Inv. Without
  the else-branch call: the same two errors at `} else {`. Without the split (just
  AnyFrame(s, s', t) after step 1): "a precondition for this call could not be proved"
  (WakeOne's s' is not a one-thread update) plus one postcondition error, role 4. Without the
  call from m to s': two errors at the `if w :|` line, roles 3 and 4. Without the call from s
  to m: one error there, role 3.
*/

// MILESTONE (optional: change or delete)
lemma InvStep(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  var t :| ThreadStep(s, s', t);
  if w :| WakeOne(s, s', t, w) {
    // WHY: two threads move; split the update so each half is a one-thread move.
    var m := s.(pcs := s.pcs[t := L0]);
    AnyFrame(s, m, t);
    AnyFrame(m, s', w);
  } else {
    AnyFrame(s, s', t);
  }
}

/* SKELETON · InvSafe
  No step: Dafny unfolds Inv and Safety by itself. Role 1 covers MutualExclusion (every owner
  holds), role 4 is NoLostWakeup. This lemma is where an Inv too weak for Safety shows up, at its
  `{`, with the failing part of Safety as the related location (see Inv's checkpoints).
*/

// MILESTONE (optional: change or delete)
lemma InvSafe(s: St)
  requires Inv(s)
  ensures Safety(s)
{
  // WHY: no step: role 1 gives MutualExclusion (owners hold), role 4 is NoLostWakeup.
}

/* SKELETON · InvAt
  1. Induction on k with an if on k == 0. k == 0: Init gives Inv by itself (no step). k > 0:
     InvAt at k - 1 (the induction hypothesis), then InvStep on the pair (tr[k - 1], tr[k]),
     which IsTrace links by Next.                                                        W3
  Checkpoints. Without the call at k - 1: "a precondition for this call could not be proved"
  at the InvStep call, once per Inv conjunct (four). Without the InvStep call: two errors,
  "a postcondition could not be proved on this return path" at the `if k > 0` line, related
  locations roles 3 and 4.
*/

// MILESTONE (optional: change or delete)
lemma InvAt(tr: seq<St>, k: int)
  requires IsTrace(tr) && 0 <= k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    InvAt(tr, k - 1);
    InvStep(tr[k - 1], tr[k]);
  }
}

/* SKELETON · Safe
  1. One forall statement over 0 <= i < |tr| with `ensures Safety(tr[i])`; its body is InvAt at
     i, then InvSafe at tr[i]. The body has two calls, so the forall needs its `ensures`
     (without it, Dafny concludes nothing).                                           R3, W3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path" at Safe's `{`, related location the ensures. Without the InvAt call: "a precondition for
  this call could not be proved" at the InvSafe call, once per Inv conjunct (four). Without the
  InvSafe call it still verifies with the solution's Inv (Dafny unfolds Inv itself), but an Inv
  without role 1 or without role 4 then fails here too, not only at InvSafe: "possible violation
  of postcondition of forall statement" at the forall's ensures line.
  Try a checkpoint on a copy: tools/check-file <copy>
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
    InvSafe(tr[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (its SKELETON). Ask which states the steps must never meet: a holder with
    val == 0 (a cmpxchg or xchg would succeed), two holders, and val != 0 with nobody to clear
    it. Then AnyFrame is R2 + R1 inside R3, InvStep is R4 + R5 + R6 as in W2, InvAt and
    Safe are W3 (Safe's forall with an R3 `ensures`).
H2. "Holds" must include U1. After atomic_dec turns 2 into 1, the unlocking thread is no longer
    an owner, but val is still nonzero until its store at U1. If U1 does not hold the lock, a
    thread at U1 and an owner can coexist (val 1 or 2), and the store then leaves the owner with
    val == 0. Role 3 makes val == 2 imply a holder at CS, U0 or U1, so with a sleeper either
    NoLostWakeup's first disjunct or its U1 disjunct holds.
H3. predicate Holds(p: Pc) { p == CS || p == U0 || p == U1 }
    Inv roles 1-4:
      forall i, j :: 0 <= i < |s.pcs| && 0 <= j < |s.pcs| && Holds(s.pcs[i]) && Holds(s.pcs[j]) ==> i == j
      forall i :: 0 <= i < |s.pcs| && Holds(s.pcs[i]) ==> s.val != 0
      s.val != 0 ==> Any(s, CS) || Any(s, U0) || Any(s, U1)
      NoLostWakeup(s)
    AnyFrame forward body: var k :| 0 <= k < |s.pcs| && s.pcs[k] == p; assert s'.pcs[k] == p;
    InvStep: var t :| ThreadStep(s, s', t);
             if w :| WakeOne(s, s', t, w) { var m := s.(pcs := s.pcs[t := L0]);
               AnyFrame(s, m, t); AnyFrame(m, s', w); } else { AnyFrame(s, s', t); }
    Safe: forall i | 0 <= i < |tr| ensures Safety(tr[i]) { InvAt(tr, i); InvSafe(tr[i]); }
*/
