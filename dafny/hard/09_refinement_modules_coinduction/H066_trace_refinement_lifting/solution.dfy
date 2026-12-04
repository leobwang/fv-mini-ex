// H066 | Lifting step refinement to infinite traces | 45-75 min | abstract module, refines, generic theorem, bodiless lemma, greatest predicate, greatest lemma, coinduction over a trace, inductive invariant, induction on a cycle index, milestones
// GOAL
//   A refinement proof checks one step at a time. Prove, once and for every system, that it
//   then holds for whole infinite runs, and use that for a per-CPU counter.
//   A Stream<T> is an infinite sequence Cons(head, tail); Nth(t, n) is its element at cycle n.
//   Abstract module Refinement describes a low-level system (states of type L, start states
//   LInit, steps LNext) and a high-level spec (states of type H, HInit, HNext), linked by an
//   abstraction function Abs from L to H and an invariant Inv on L. Its two bodiless lemmas are
//   the obligations every instance proves: InitRefines (a start state satisfies Inv and maps to
//   a high-level start state) and StepRefines (from a state that satisfies Inv, a low step keeps
//   Inv and maps to a high step or to a stutter, a step that leaves the abstract state
//   unchanged). LTrace(t) says that every two neighbouring states of t are an LNext step;
//   HTrace(t) says the same for HNext, stutters allowed. MapAbs(t) applies Abs at every cycle.
//   Prove Behaviour in Refinement: a low run from a start state maps to a high run from a
//   start state. It is proved from the two obligations only, so it holds in every refinement.
//   The frozen module CounterItself, a second refinement (the spec counter refining itself),
//   enforces that: it inherits every lemma of Refinement, and a bodiless lemma you add to
//   Refinement has no proof there.
//   PerCpuCounter refines Refinement: a counter split over 3 CPUs, one slot each (like Linux's
//   per-CPU counters). CPU i increments only its own slot, in two steps: Load copies the slot
//   into the CPU's register r, Store writes r + 1 back. A thread stays on its CPU from its Load
//   to its Store (preemption off, as Linux's this_cpu_inc does); migration is out of scope. A
//   reader that sums the slots changes nothing (the step s' == s). Which CPU moves is a free
//   choice: LNext(s, s') is exists i: nat :: Step(s, s', i). Abs is the sum of the slots; the
//   spec is a counter that starts at 0 and goes up by 1. Write Inv, prove InitRefines and StepRefines for it, then
//   CountMonotone: on every run, the count a reader sees never goes down. Safety only.
//   Each MILESTONE carries {:induction false}, which turns off Dafny's own (co)induction: on
//   Lift it would supply the recursive call by itself. Every lemma you add carries it too
//   (review rule; ./check cannot enforce it).
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
module StreamM {
  codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

  function Nth<T>(s: Stream<T>, n: nat): T
  {
    if n == 0 then s.head else Nth(s.tail, n - 1)
  }
}

abstract module Refinement {
  import opened StreamM

  type L
  type H

  ghost predicate LInit(s: L)
  ghost predicate LNext(s: L, s': L)
  ghost predicate HInit(h: H)
  ghost predicate HNext(h: H, h': H)
  ghost function Abs(s: L): H
  ghost predicate Inv(s: L)

  lemma InitRefines(s: L)
    requires LInit(s)
    ensures Inv(s) && HInit(Abs(s))

  lemma StepRefines(s: L, s': L)
    requires Inv(s) && LNext(s, s')
    ensures Inv(s') && (HNext(Abs(s), Abs(s')) || Abs(s') == Abs(s))

  greatest predicate LTrace(t: Stream<L>)
  {
    LNext(t.head, t.tail.head) && LTrace(t.tail)
  }

  greatest predicate HTrace(t: Stream<H>)
  {
    (HNext(t.head, t.tail.head) || t.tail.head == t.head) && HTrace(t.tail)
  }

  ghost function MapAbs(t: Stream<L>): Stream<H>
  {
    Cons(Abs(t.head), MapAbs(t.tail))
  }
// END SPEC

  // MILESTONE (optional: change or delete)
  // A run that starts in ANY state satisfying Inv maps to a high-level run.
  /* SKELETON · Lift (milestone)
    1. HTrace(MapAbs(t)) unfolds once: the head part is HNext(Abs(t.head), Abs(t.tail.head))
       or a stutter (MapAbs unfolds by itself), and the tail part is HTrace(MapAbs(t.tail)).   R2
    2. The head part is StepRefines at the first two states of t: call it. Its requires are
       Inv(t.head), given, and LNext(t.head, t.tail.head), from the known LTrace(t).       R1, W1
    3. The tail part: the recursive call at t.tail. Its requires: LTrace(t.tail) unfolds from
       LTrace(t); Inv(t.tail.head) is what the StepRefines call gave. That is why Lift's
       requires is Inv and not LInit: LInit holds at cycle 0 only.                          R2, W1
    Checkpoints. An empty body: two errors, "a postcondition could not be proved on this
    return path", with related locations the ensures and "this proposition could not be
    proved" at the || of HTrace's body (the head part) and at HTrace(t.tail) (the tail part).
    Without the StepRefines call: the head-part error, and "a precondition for this call could
    not be proved" at the recursive call (related location: Inv(t.head) && LTrace(t)). Without
    the recursive call, or with Lift(t) for Lift(t.tail): one error, the tail part. LInit for
    Inv in the requires (with InitRefines called first): "a precondition for this call could
    not be proved" at the recursive call.
  */
  greatest lemma {:induction false} Lift(t: Stream<L>)
    requires Inv(t.head) && LTrace(t)
    ensures HTrace(MapAbs(t))
  {
    StepRefines(t.head, t.tail.head);
    Lift(t.tail);
  }

/* SKELETON · Behaviour
  1. Behaviour is two facts. HInit(MapAbs(t).head): MapAbs's head is Abs(t.head), and
     InitRefines at t.head gives HInit of it, and Inv(t.head) too.                              R1
  2. HTrace(MapAbs(t)): Lift at t (the milestone). Its requires Inv(t.head) is what step 1
     gave; LTrace(t) is given.                                                                R1, R2
  Checkpoints. An empty body: three errors at Behaviour's {, "a postcondition could not be
  proved on this return path": one with related location HInit(MapAbs(t).head), and two
  HTrace errors, the head part and the tail part, as an empty Lift gives (related locations
  the || of HTrace's body and HTrace(t.tail)). Without the InitRefines call: the HInit
  error, and "a precondition for this call could not be proved" at Lift(t). Without the Lift
  call: the two HTrace errors.
*/

// BEGIN SPEC
  lemma Behaviour(t: Stream<L>)
    requires LInit(t.head) && LTrace(t)
    ensures HInit(MapAbs(t).head) && HTrace(MapAbs(t))
// END SPEC
  {
    InitRefines(t.head);
    Lift(t);
  }
}

// BEGIN SPEC
module PerCpuCounter refines Refinement {
  datatype Cpu = Idle | Loaded(r: nat)
  datatype St = St(slot: seq<nat>, cpu: seq<Cpu>)

  type L = St
  type H = nat

  function Sum(s: seq<nat>): nat
  {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  ghost predicate LInit(s: L)
  {
    s.slot == [0, 0, 0] && s.cpu == [Idle, Idle, Idle]
  }

  ghost predicate Load(s: L, s': L, i: nat)
  {
    i < |s.slot| && i < |s.cpu| && s.cpu[i] == Idle
    && s' == St(s.slot, s.cpu[i := Loaded(s.slot[i])])
  }

  ghost predicate Store(s: L, s': L, i: nat)
  {
    i < |s.slot| && i < |s.cpu| && s.cpu[i].Loaded?
    && s' == St(s.slot[i := s.cpu[i].r + 1], s.cpu[i := Idle])
  }

  ghost predicate Step(s: L, s': L, i: nat)
  {
    Load(s, s', i) || Store(s, s', i) || s' == s
  }

  ghost predicate LNext(s: L, s': L)
  {
    exists i: nat :: Step(s, s', i)
  }

  ghost predicate HInit(h: H) { h == 0 }

  ghost predicate HNext(h: H, h': H) { h' == h + 1 }

  ghost function Abs(s: L): H { Sum(s.slot) }
// END SPEC

/* SKELETON · Inv
  Inv is a bodiless predicate of Refinement; you write its body (the signature must stay as
  it is). It is pinned from both sides: InitRefines needs it in the start state, and
  StepRefines needs it to be kept by every step and to be strong enough that every Store adds
  exactly 1 to the sum.                                                                        R1
  1. Start from the Store case: Store writes r + 1 into slot i. Ask what must be true of r
     for that to add exactly 1 to the sum, and why no step can break it while CPU i holds r.
     With Inv true, a state that no run reaches, in which it fails, is the counterexample.
  2. The essential role of Inv: what each loaded CPU's register is, for every CPU. Every
     index it reads must be in range: fix the sizes, or guard the index in the forall; either
     works.
  Checkpoints (with the other holes solved). The stub true, or the sizes alone: one error, "a
  postcondition could not be proved on this return path", in StepRefines at the Store case
  (related location: the || of StepRefines' ensures). false: one error in InitRefines,
  related location "this proposition could not be proved" at false.
*/
  ghost predicate Inv(s: L)
  {
    |s.slot| == 3 && |s.cpu| == 3
    && forall i :: 0 <= i < 3 && s.cpu[i].Loaded? ==> s.cpu[i].r == s.slot[i]
  }

/* SKELETON · InitRefines
  The redeclaration of a bodiless lemma of Refinement: its requires and ensures are inherited,
  and this body must prove them for PerCpuCounter's states.                                   R1
  1. LInit(s) gives s.slot == [0, 0, 0] and s.cpu == [Idle, Idle, Idle], and Inv(s) follows
     by itself. HInit(Abs(s)) is Sum(s.slot) == 0. On a variable the verifier unfolds Sum
     about two levels, not the four that three elements need; a literal it evaluates. One
     assert about Sum of the literal.                                                           R3
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", related locations Inv(s) && HInit(Abs(s)) and "this proposition could not be proved"
  at h == 0 in HInit's body. assert Sum(s.slot) == 0; instead: "assertion might not hold" at
  that assert.
*/

// BEGIN SPEC
  lemma InitRefines(s: L)
// END SPEC
  {
    assert Sum([0, 0, 0]) == 0;
  }

  // MILESTONE (optional: change or delete)
  // Adding 1 to one slot adds 1 to the sum.
  /* SKELETON · SumUpdate (milestone)
    1. Induction on i, following Sum, which peels off s[0]. i == 0: the update is at the head,
       and Sum unfolds once on each side by itself. i > 0: the head is unchanged and the update
       sits in s[1..] at i - 1: one recursive call there. No other step.
    Checkpoints. An empty body: "a postcondition could not be proved on this return path"
    (related location: Sum(s[i := s[i] + 1]) == Sum(s) + 1). Without the recursive call: the
    same error, on the i > 0 path.
  */
  lemma {:induction false} SumUpdate(s: seq<nat>, i: nat)
    requires i < |s|
    ensures Sum(s[i := s[i] + 1]) == Sum(s) + 1
  {
    if i > 0 {
      SumUpdate(s[1..], i - 1);
    }
  }

/* SKELETON · StepRefines
  The redeclaration of the other bodiless lemma: requires Inv(s) && LNext(s, s'), ensures
  Inv(s') and a high step or a stutter.                                                        R1
  1. LNext(s, s') is an exists: name the CPU that moved with var i: nat :| Step(s, s', i);
     (as in M041).
  2. Three cases. Load and the reader leave the slots alone: a stutter, no step needed. Store
     writes r + 1 into slot i, and Inv says r is slot i's value: that is SumUpdate at slot i.
     Call it in the Store case only: there Store gives its requires i < |s|.
  3. Inv(s') needs no step: the verifier compares the slots and CPUs of s' with those of s
     one index at a time.
  Checkpoints. An empty body, or the :| line alone: one error, "a postcondition could not be
  proved on this return path", related location the || of the ensures (HNext(Abs(s), Abs(s'))
  || Abs(s') == Abs(s)). SumUpdate called outside the Store case: "a precondition for this
  call could not be proved", related location i < |s|.
*/

// BEGIN SPEC
  lemma StepRefines(s: L, s': L)
// END SPEC
  {
    var i: nat :| Step(s, s', i);
    if Store(s, s', i) {
      SumUpdate(s.slot, i);
    }
  }

  // MILESTONE (optional: change or delete)
  // On a high-level run of this counter, the value at cycle n is at most the value at n + 1.
  /* SKELETON · HTraceMono (milestone)
    1. Induction on the cycle n (M113). n == 0: Nth unfolds to t.head and t.tail.head, and the
       head part of the known HTrace(t) is h' == h + 1 or a stutter h' == h. n > 0: one call
       at (t.tail, n - 1); its requires HTrace(t.tail) comes from unfolding HTrace(t).          W2
    Checkpoint. An empty body: "a postcondition could not be proved on this return path"
    (related location: Nth(t, n) <= Nth(t, n + 1)).
  */
  lemma {:induction false} HTraceMono(t: Stream<H>, n: nat)
    requires HTrace(t)
    ensures Nth(t, n) <= Nth(t, n + 1)
  {
    if n > 0 {
      HTraceMono(t.tail, n - 1);
    }
  }

/* SKELETON · CountMonotone
  1. Behaviour, inherited from Refinement, at t: now HTrace(MapAbs(t)) is known. Behaviour
     holds here because InitRefines and StepRefines do.                                         W2
  2. A forall statement over n: nat whose ensures is the claim at n, with HTraceMono at
     (MapAbs(t), n) in its body.                                                               W2
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path" (related location: the forall of the ensures). Without the Behaviour call: two
  errors, "a precondition for this call could not be proved" at the HTraceMono call, with
  related locations HTrace(t), the || of HTrace's body or HTrace(t.tail), and "refining
  module" at PerCpuCounter's header. The forall statement with an empty body: "possible
  violation of postcondition of forall statement".
*/

// BEGIN SPEC
  lemma CountMonotone(t: Stream<L>)
    requires LInit(t.head) && LTrace(t)
    ensures forall n: nat :: Nth(MapAbs(t), n) <= Nth(MapAbs(t), n + 1)
// END SPEC
  {
    Behaviour(t);
    forall n: nat
      ensures Nth(MapAbs(t), n) <= Nth(MapAbs(t), n + 1)
    {
      HTraceMono(MapAbs(t), n);
    }
  }
}

// A second instance, frozen: the spec counter refines itself (L = H = nat, Abs is the identity).
// It inherits every lemma of Refinement, so a bodiless lemma added to Refinement has no proof
// here and fails the check: Behaviour must be proved in Refinement, from the two obligations.
// BEGIN SPEC
module CounterItself refines Refinement {
  type L = nat
  type H = nat

  ghost predicate LInit(s: L) { s == 0 }

  ghost predicate LNext(s: L, s': L) { s' == s + 1 || s' == s }

  ghost predicate HInit(h: H) { h == 0 }

  ghost predicate HNext(h: H, h': H) { h' == h + 1 }

  ghost function Abs(s: L): H { s }

  ghost predicate Inv(s: L) { true }

  lemma InitRefines(s: L) { }

  lemma StepRefines(s: L, s': L) { }
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Behaviour is two facts: HInit at cycle 0, which InitRefines gives, and HTrace forever, a
    greatest lemma (Lift). Lift's requires must hold again at t.tail, so it is Inv, which
    StepRefines carries from one state to the next (R2, W1). In PerCpuCounter, Inv is what a
    Store needs in order to add exactly 1 (R1); InitRefines needs Sum of a literal (R3).
H2. Lift: StepRefines at the first two states, then the recursive call at t.tail, as W1 does
    with FlipOk. Behaviour: InitRefines, then Lift. Inv: the sizes, and every loaded CPU's r
    equals its slot. StepRefines: name the CPU with :|, and call SumUpdate in the Store case.
    CountMonotone: Behaviour, then a forall statement that calls HTraceMono (W2).
H3. Inv:          |s.slot| == 3 && |s.cpu| == 3
                  && forall i :: 0 <= i < 3 && s.cpu[i].Loaded? ==> s.cpu[i].r == s.slot[i]
    Lift:         StepRefines(t.head, t.tail.head); Lift(t.tail);
    Behaviour:    InitRefines(t.head); Lift(t);
    InitRefines:  assert Sum([0, 0, 0]) == 0;
    StepRefines:  var i: nat :| Step(s, s', i); if Store(s, s', i) { SumUpdate(s.slot, i); }
    SumUpdate:    if i > 0 { SumUpdate(s[1..], i - 1); }     (HTraceMono: the same shape on n)
*/
