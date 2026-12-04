// H063 | Safety is a greatest fixpoint | 45-90 min | greatest predicate, greatest lemma, coinduction over every successor, function-valued parameter, lambda, induction along a run, generic lemma in an abstract module, refines, existential witness, milestones
// GOAL
//   A transition system has states S, a step relation Next(s, s') (s' is one possible next state
//   of s; a state may have many next states, or none) and a state property Safe. In
//   `type S(!new)`, the characteristic (!new) promises that values of S hold no heap references,
//   which the forall over states in SafeFrom and AllRunsSafe needs. SafetyGfp says
//   "safe forever" in two ways. SafeFrom(s) is a greatest predicate: the GREATEST (largest)
//   predicate with SafeFrom(s) == (Safe(s) && SafeFrom(t) for every t with Next(s, t)), so Safe
//   holds at s and along every path from s, forever. AllRunsSafe(s) uses finite runs instead: a
//   run r is a seq of states with |r| >= 1 and Next(r[i], r[i + 1]) between neighbours
//   (IsRun(r)), and every run with r[0] == s is Safe at every index. In the abstract module
//   SafetyGfp, where Next and Safe have no bodies, prove three generic lemmas: InvSafeFrom (a
//   predicate Inv, passed as a function value S -> bool, that holds at s, implies Safe and is
//   kept by every step, gives SafeFrom(s)), SafeFromRuns (SafeFrom(r[0]) makes every state of
//   the run r Safe) and RunsSafeFrom (the converse: AllRunsSafe(s) gives SafeFrom(s)). They
//   carry {:induction false}: Dafny's own (co)induction is off, so every recursive call is yours.
//   Then Spin3 refines SafetyGfp with a test-and-set spinlock: a shared bit lock and, per thread
//   i, a program counter pc[i] that is Idle, Spin (waiting for the lock) or Crit (in the critical
//   section). Step(s, s', i) is one atomic step of thread i: Idle -> Spin; Spin -> Crit when lock
//   is false, setting lock (the test-and-set succeeds; when it fails nothing changes, so that is
//   not a step); Crit -> Idle, clearing lock. Next(s, s') is a step of some thread,
//   exists i: nat :: Step(s, s', i). Init has 3 Idle threads and lock false. Safe says no two
//   threads are in Crit. Write the invariant Inv, then prove SpinSafe and SpinRuns with the
//   generic lemmas.
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma with a hole below has a SKELETON: the order in which those entries are used.
//   Inv and each MILESTONE have their own short SKELETON.

// BEGIN SPEC
abstract module SafetyGfp {
  type S(!new)

  ghost predicate Next(s: S, s': S)

  ghost predicate Safe(s: S)

  greatest predicate SafeFrom(s: S)
  {
    Safe(s) && forall s' :: Next(s, s') ==> SafeFrom(s')
  }

  ghost predicate IsRun(r: seq<S>)
  {
    |r| >= 1 && forall i :: 0 <= i < |r| - 1 ==> Next(r[i], r[i + 1])
  }

  ghost predicate AllRunsSafe(s: S)
  {
    forall r :: IsRun(r) && r[0] == s ==> forall i :: 0 <= i < |r| ==> Safe(r[i])
  }
// END SPEC

/* SKELETON · InvSafeFrom
  1. The goal SafeFrom(s) unfolds once: Safe(s), which the first two requires give, and
     SafeFrom at EVERY next state of s. Next has no body here, so the next states cannot be
     listed: they are "every s' with Next(s, s')".                                           R1
  2. A forall statement over those s', with ensures SafeFrom(s'); its body is the co-call at
     s'. The requires hold there: Inv(s') follows from the third requires.               R2, R3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related locations the ensures and "this proposition could not be proved" at
  Safe(s) && forall s' :: Next(s, s') ==> SafeFrom(s') in SafeFrom's body. The forall statement
  with the call at s instead of s': one error, "possible violation of postcondition of forall
  statement", at the forall line.
*/

// BEGIN SPEC
  greatest lemma {:induction false} InvSafeFrom(s: S, Inv: S -> bool)
    requires Inv(s)
    requires forall x :: Inv(x) ==> Safe(x)
    requires forall x, y :: Inv(x) && Next(x, y) ==> Inv(y)
    ensures SafeFrom(s)
// END SPEC
  {
    forall s' | Next(s, s') ensures SafeFrom(s') {
      InvSafeFrom(s', Inv);
    }
  }

/* SKELETON · SafeFromRuns
  1. Induction on the run: when |r| > 1, the run without its first state, r[1..], is a run
     too (the verifier sees that by itself), and it starts at r[1].                         R4
  2. The known SafeFrom(r[0]) unfolds once by itself: Safe(r[0]), and SafeFrom(r[1]) because
     IsRun(r) gives Next(r[0], r[1]). So the recursive call at r[1..] has its requires, and
     its ensures covers the indices 1 .. |r| - 1. No assert is needed.                    R1, R4
  Checkpoints. Empty body, or the if without its call: one error, "a postcondition could not be
  proved on this return path", related location the ensures (at the if when it is there).
*/

// BEGIN SPEC
  lemma {:induction false} SafeFromRuns(r: seq<S>)
    requires IsRun(r) && SafeFrom(r[0])
    ensures forall i :: 0 <= i < |r| ==> Safe(r[i])
// END SPEC
  {
    if |r| > 1 {
      SafeFromRuns(r[1..]);
    }
  }

  // MILESTONE (optional: change or delete)
  // The first half of the converse: a state all of whose runs are safe is safe.
  /* SKELETON · RunsHere (milestone)
    1. AllRunsSafe(s) is a forall over runs: the verifier uses it only at a run it sees. Show
       it the run of length one that starts at s.                                            R5
    Checkpoint. Empty body: "a postcondition could not be proved on this return path", related
    location the ensures.
  */
  lemma RunsHere(s: S)
    requires AllRunsSafe(s)
    ensures Safe(s)
  {
    assert IsRun([s]);
  }

  // MILESTONE (optional: change or delete)
  // The second half: one step keeps "every run is safe".
  /* SKELETON · RunsNext (milestone)
    1. AllRunsSafe(s') is a forall over runs r from s': prove it with a forall statement whose
       ensures is the safety of r.                                                           R6
    2. In its body, put s in front of r. That is a run from s (assert it), so AllRunsSafe(s)
       applies to it; then say that index i + 1 of the longer run is index i of r.            R5, R6
    Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
    locations the ensures and "this proposition could not be proved" at AllRunsSafe's body.
    The forall statement with one of its two asserts missing, or both: one error, "possible
    violation of postcondition of forall statement", at the forall line.
  */
  lemma RunsNext(s: S, s': S)
    requires AllRunsSafe(s) && Next(s, s')
    ensures AllRunsSafe(s')
  {
    forall r | IsRun(r) && r[0] == s' ensures forall i :: 0 <= i < |r| ==> Safe(r[i]) {
      assert IsRun([s] + r);
      assert forall i :: 0 <= i < |r| ==> ([s] + r)[i + 1] == r[i];
    }
  }

/* SKELETON · RunsSafeFrom
  1. The shape of InvSafeFrom: SafeFrom(s) unfolds to Safe(s) and SafeFrom at every next
     state. Safe(s) is RunsHere.                                                       R1, R5
  2. A forall statement over every s' with Next(s, s'). Its body first gives the co-call its
     requires, AllRunsSafe(s') (RunsNext), then makes the co-call at s'. W2 is this shape on
     the guide's hop counter.                                                        R2, R6, W2
  3. No `:|` anywhere in SafetyGfp: Dafny 4.11 crashes on it in a module that is refined (see
     Traps). Everything here works with asserts and forall statements.
  Checkpoints. Empty body: two errors, both "a postcondition could not be proved on this return
  path" with "this proposition could not be proved" at SafeFrom's body: one per side of the &&
  in that body. Without the RunsHere call: one of them. Without the RunsNext call: "a
  precondition for this call could not be proved" at the co-call, related locations
  requires AllRunsSafe(s) and AllRunsSafe's body. Without the co-call: "possible violation of
  postcondition of forall statement" at the forall line.
*/

// BEGIN SPEC
  greatest lemma {:induction false} RunsSafeFrom(s: S)
    requires AllRunsSafe(s)
    ensures SafeFrom(s)
// END SPEC
  {
    RunsHere(s);
    forall s' | Next(s, s') ensures SafeFrom(s') {
      RunsNext(s, s');
      RunsSafeFrom(s');
    }
  }
}

// BEGIN SPEC
module Spin3 refines SafetyGfp {
  datatype PC = Idle | Spin | Crit

  datatype L = L(lock: bool, pc: seq<PC>)

  type S = L

  ghost predicate Init(s: S)
  {
    !s.lock && s.pc == [Idle, Idle, Idle]
  }

  ghost predicate Step(s: S, s': S, i: nat)
  {
    i < |s.pc| &&
    ((s.pc[i] == Idle && s' == L(s.lock, s.pc[i := Spin])) ||
     (s.pc[i] == Spin && !s.lock && s' == L(true, s.pc[i := Crit])) ||
     (s.pc[i] == Crit && s' == L(false, s.pc[i := Idle])))
  }

  ghost predicate Next(s: S, s': S)
  {
    exists i: nat :: Step(s, s', i)
  }

  ghost predicate Safe(s: S)
  {
    forall i, j :: 0 <= i < j < |s.pc| ==> !(s.pc[i] == Crit && s.pc[j] == Crit)
  }
// END SPEC

  /* SKELETON · Inv
    Inv is yours. It must hold at Init, imply Safe, and be kept by every Step: an inductive
    invariant. Safe alone is not kept: a thread in Spin can enter Crit while another thread is
    already there, as far as Safe knows. Two conjuncts:
      (a) Safe itself (then "Inv implies Safe" needs nothing);
      (b) a fact that ties the lock bit to the program counters, so that a successful
          test-and-set (lock false) can only happen when no thread is in Crit, and a release
          leaves the fact true again.
    Checkpoints, measured with SpinStep's body still EMPTY (write Inv first) and the solution's
    SpinSafe. The stub true: SpinStep verifies (true is kept by anything), and SpinSafe gets
    "a precondition for this call could not be proved" at the InvSafeFrom call, related
    locations requires forall x :: Inv(x) ==> Safe(x) and "refining module" at Spin3. Safe(s)
    alone: one error, SpinStep's "a postcondition could not be proved on this return path" at
    its opening brace, related "this proposition could not be proved" at Safe(s) in Inv's body
    and at the forall in Safe's body. Both conjuncts: what happens next depends on how (b) is
    written. A working (b) that is a forall over threads can verify with SpinStep still empty
    (measured); a (b) that contains an exists over threads leaves one SpinStep error until
    SpinStep gives that exists its witnesses (SpinStep's SKELETON).
  */
  ghost predicate Inv(s: S)
  {
    Safe(s) && (s.lock <==> exists i :: 0 <= i < |s.pc| && s.pc[i] == Crit)
  }

  // MILESTONE (optional: change or delete)
  // Inv is kept by every step of every thread.
  /* SKELETON · SpinStep (milestone)
    1. Next(s, s') is an exists: name the thread that moved.                                 R8
    2. Split on what thread i did (the three cases of Step). In each case the verifier knows
       s'.pc == s.pc[i := …]; if your Inv has an exists, give it its witness in s': the thread
       now in Crit, or (when the lock stays set) the thread that was in Crit before.          R8
    Checkpoints, with an Inv whose (b) contains an exists over threads (the solution's does; with
    a forall-only (b) the empty body may already verify, see Inv's SKELETON). Empty body, or
    only the name step: one error, "a postcondition could not be proved on this return path" at
    the opening brace, related "this proposition could not be proved" at the conjunct of Inv's
    body that holds the exists. The case where thread i enters Crit, without its witness: the
    same error, at that case's if. The case where thread i leaves Idle while the lock is set,
    without its witness: the same, at that case's else if.
  */
  lemma SpinStep(s: S, s': S)
    requires Inv(s) && Next(s, s')
    ensures Inv(s')
  {
    var i: nat :| Step(s, s', i);
    if s.pc[i] == Spin {
      assert s'.pc[i] == Crit;
    } else if s.pc[i] == Idle && s.lock {
      var j :| 0 <= j < |s.pc| && s.pc[j] == Crit;
      assert s'.pc[j] == Crit;
    }
  }

/* SKELETON · SpinSafe
  1. InvSafeFrom is inherited from SafetyGfp: call it here, at s, with your invariant as the
     function value (x => Inv(x)). Its requires are now about Spin3's own bodies.     R3, R7, W1
  2. Its first two requires hold by themselves (Init gives Inv, Inv gives Safe). The third is
     a forall over two states: prove it first with a forall statement over x, y, shaped like
     R2's, whose body is the call SpinStep(x, y).                                        R2, R7
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  "this proposition could not be proved" at SafeFrom's body and "refining module". The call
  without the forall statement: "a precondition for this call could not be proved", related
  locations requires forall x, y :: Inv(x) && Next(x, y) ==> Inv(y) and "refining module".
*/

// BEGIN SPEC
  lemma SpinSafe(s: S)
    requires Init(s)
    ensures SafeFrom(s)
// END SPEC
  {
    forall x, y | Inv(x) && Next(x, y) ensures Inv(y) {
      SpinStep(x, y);
    }
    InvSafeFrom(s, x => Inv(x));
  }

/* SKELETON · SpinRuns
  1. Two inherited facts in a row: SpinSafe at the run's first state, then SafeFromRuns.     R7
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location the ensures; the same with SpinSafe alone. SafeFromRuns without SpinSafe first: "a
  precondition for this call could not be proved", related requires IsRun(r) && SafeFrom(r[0]),
  SafeFrom's body and "refining module".
*/

// BEGIN SPEC
  lemma SpinRuns(r: seq<S>)
    requires IsRun(r) && Init(r[0])
    ensures forall i :: 0 <= i < |r| ==> Safe(r[i])
// END SPEC
  {
    SpinSafe(r[0]);
    SafeFromRuns(r);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SafeFrom unfolds to Safe here and SafeFrom at every next state (R1). The greatest lemmas
    prove the second part with a forall statement over those next states and a co-call in it
    (R2, W2); SafeFromRuns is an ordinary induction along r (R4). The converse needs facts about
    runs you build: [s], and s put in front of a run (R5, R6).
H2. InvSafeFrom: the co-call at every s' keeps the same Inv. RunsSafeFrom: RunsHere for Safe(s),
    then per s': RunsNext, co-call (W2 is the same shape on the guide's Hop system). Spin3: Inv
    = Safe plus "lock is set exactly when some thread is in Crit"; SpinStep names the thread with
    `var i: nat :| Step(s, s', i);` and gives the exists its witness (R8); SpinSafe calls
    InvSafeFrom with x => Inv(x) after a forall statement over SpinStep (R3, R7, W1).
H3. InvSafeFrom:  forall s' | Next(s, s') ensures SafeFrom(s') { InvSafeFrom(s', Inv); }
    SafeFromRuns: if |r| > 1 { SafeFromRuns(r[1..]); }
    RunsHere:     assert IsRun([s]);
    RunsNext:     forall r | IsRun(r) && r[0] == s' ensures forall i :: 0 <= i < |r| ==> Safe(r[i])
                  { assert IsRun([s] + r); assert forall i :: 0 <= i < |r| ==> ([s] + r)[i + 1] == r[i]; }
    Inv:          Safe(s) && (s.lock <==> exists i :: 0 <= i < |s.pc| && s.pc[i] == Crit)
    SpinStep:     var i: nat :| Step(s, s', i);
                  if s.pc[i] == Spin { assert s'.pc[i] == Crit; }
                  else if s.pc[i] == Idle && s.lock { var j :| 0 <= j < |s.pc| && s.pc[j] == Crit; assert s'.pc[j] == Crit; }
    SpinSafe:     forall x, y | Inv(x) && Next(x, y) ensures Inv(y) { SpinStep(x, y); }
                  InvSafeFrom(s, x => Inv(x));
    SpinRuns:     SpinSafe(r[0]); SafeFromRuns(r);
*/
