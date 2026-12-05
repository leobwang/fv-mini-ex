// H082 | Alternating-bit protocol over a lossy FIFO | 45-75 min | state machine, LossyFifo, inductive invariant, phase invariant, block-shaped channel, sequence indices, trace induction, forall statement, milestones, network protocols
// GOAL
//   The alternating-bit protocol (ABP) moves a stream of values from a sender to a receiver over
//   two unreliable queues, and numbers each data message with ONE bit. Prove that the receiver
//   never delivers a wrong value. Bit(k) is k % 2 == 1 (false for even k, true for odd k). A
//   message is D(b, v), data with bit b and value v, or A(b), an ack of bit b. A State has
//   input, the stream to transfer (any sequence, fixed for the run), i, the index of the item
//   the sender is on, out, the values the receiver has delivered so far, dc, the data queue
//   (sender to receiver), and ac, the ack queue (receiver to sender).
//   Channel model: LossyFifo. dc and ac are queues: sending appends (c + [m]), receiving takes
//   the head c[0] and leaves c[1..], and at any time DropAt(c, c', j) may lose the element at
//   index j (c' == c[..j] + c[j + 1..]). A queue never duplicates or reorders, so the only
//   copies are the sender's own retransmissions.
//   Init: i = 0, and out, dc and ac are empty. Send: while i < |input|, the sender (re)sends
//   D(Bit(i), input[i]) on dc, any number of times. Deliver: the receiver takes the head m of
//   dc (a D); it appends m.v to out if m.b == Bit(|out|) (the bit it expects next), drops the
//   value otherwise, and sends A(m.b) on ac either way. GetAck: the sender takes the head of ac
//   (an A); if i < |input| and its bit is Bit(i), it moves on to i + 1, otherwise it ignores
//   it. LoseData(j), LoseAck(j): dc or ac loses its element j. Next(s, s'): some step leads
//   from s to s'. IsTrace(t): t[0] satisfies Init and each state of t is one Next step after
//   the one before. Safety: out is a prefix of input (out <= input).
//   Prove TraceSafe: Safety holds at every state of every trace. You design the inductive
//   invariant Inv (a hole below). The MILESTONEs are optional helpers stated with it: InvInit
//   (Init ==> Inv), InvNext (Inv and a Next step ==> Inv after it), InvSafe (Inv ==> Safety),
//   TwoBlocks, a shape a queue can have, and TraceInv (Inv at every index of a trace).
//   TraceSafe and TraceInv carry {:induction false}, which turns off Dafny's own induction: the
//   induction over the trace is a call you write.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
function Bit(k: int): bool { k % 2 == 1 }

datatype Msg = D(b: bool, v: int) | A(b: bool)

datatype State = State(input: seq<int>, i: nat, out: seq<int>, dc: seq<Msg>, ac: seq<Msg>)

ghost predicate Init(s: State)
{
  s.i == 0 && s.out == [] && s.dc == [] && s.ac == []
}

ghost predicate DropAt(c: seq<Msg>, c': seq<Msg>, j: nat)
{
  j < |c| && c' == c[..j] + c[j + 1..]
}

ghost predicate Send(s: State, s': State)
{
  && s.i < |s.input|
  && s' == s.(dc := s.dc + [D(Bit(s.i), s.input[s.i])])
}

ghost predicate Deliver(s: State, s': State)
{
  && s.dc != []
  && s.dc[0].D?
  && var m := s.dc[0];
     s' == s.(out := if m.b == Bit(|s.out|) then s.out + [m.v] else s.out,
              dc := s.dc[1..],
              ac := s.ac + [A(m.b)])
}

ghost predicate GetAck(s: State, s': State)
{
  && s.ac != []
  && s.ac[0].A?
  && s' == s.(i := if s.i < |s.input| && s.ac[0].b == Bit(s.i) then s.i + 1 else s.i,
              ac := s.ac[1..])
}

ghost predicate LoseData(s: State, s': State, j: nat)
{
  && DropAt(s.dc, s'.dc, j)
  && s' == s.(dc := s'.dc)
}

ghost predicate LoseAck(s: State, s': State, j: nat)
{
  && DropAt(s.ac, s'.ac, j)
  && s' == s.(ac := s'.ac)
}

ghost predicate Next(s: State, s': State)
{
  || Send(s, s')
  || Deliver(s, s')
  || GetAck(s, s')
  || (exists j: nat :: LoseData(s, s', j))
  || (exists j: nat :: LoseAck(s, s', j))
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}

ghost predicate Safety(s: State)
{
  s.out <= s.input
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at Init, is kept by every step, and gives Safety.
  Safety alone is not kept (try it: InvNext fails). Its roles, one or more conjuncts each:
  1. Safety itself.
  2. Data copies tell the truth: a copy in dc that the receiver could still accept carries
     the item the sender is on, and so that item exists. Which bit makes a copy acceptable?
  3. Where the receiver stands against the sender (|out| against i). It is not always the
     same, and what the queues hold depends on it: split into cases with ||, one per
     case.                                                                                  R3
  4. In each case, what each queue holds and in which order: which bits can still be in dc
     and in ac, and whether a copy with an old bit can come after one with the new bit.
     TwoBlocks below names that shape.                                                  R1, R2
  Work from the failures: Inv := Safety, then add what InvNext asks for. The related
  location names the conjunct a step BROKE, not the one that is missing.                     R4
  Checkpoints (the solution with one part deleted; run tools/check-file on a copy, which prints
  every error: plain ./check shows only the last 25 lines and can hide one of 3). The stub:
  2 errors, "a postcondition could not be proved on this return path", in InvSafe (related
  location Safety's body) and in TraceSafe. Inv := Safety: 1 such error, in InvNext (related
  locations Inv's body and Safety's body). The solution without the role-1 conjunct: 1 error,
  in InvSafe (related location Safety's body). Without role 2: 1 error, in InvNext, related
  location the role-1 conjunct (a wrong value would be delivered). Without the dc order of the
  first case, or the ac order of the second: 1 error, in InvNext, related location the first
  line of the LAST disjunct: when a disjunction fails, Dafny points there, never inside it.
  Without the ac fact of the first case: 2 errors, in InvNext (related locations the role-2
  conjunct and the last disjunct). Without the dc fact of the second case: 3 errors, in
  InvNext (related locations the role-1 conjunct, the role-2 conjunct and the last disjunct).
*/
ghost predicate Inv(s: State)
{
  && s.out <= s.input
  // WHY: only a copy with the sender's bit can be accepted, so only its value matters.
  && (forall m :: m in s.dc && m.b == Bit(s.i) ==> s.i < |s.input| && m == D(Bit(s.i), s.input[s.i]))
  // WHY: Safety is not inductive by itself; the queues' contents depend on the phase.
  && (|| (&& |s.out| == s.i
          && TwoBlocks(s.dc, Bit(s.i))
          && (forall m :: m in s.ac ==> m.b != Bit(s.i)))
      || (&& |s.out| == s.i + 1
          && (forall m :: m in s.dc ==> m.b == Bit(s.i))
          && TwoBlocks(s.ac, Bit(s.i))))
}

// MILESTONE (optional: change or delete)
// The bits in c: some copies with bit !y, then some copies with bit y (either part may be empty).
/* SKELETON · TwoBlocks (milestone)
  1. A fact about every pair of positions j < l: a message with bit y is never followed by one
     with bit !y. Dafny keeps such a fact through every queue operation (append a y, take the
     head, drop one) by itself.                                                         R2, R1
  Checkpoint. The solution with TwoBlocks left `true`: 1 error, "a postcondition could not be
  proved on this return path", in InvNext (related location the last disjunct of Inv).
*/
ghost predicate TwoBlocks(c: seq<Msg>, y: bool)
{
  forall j, l :: 0 <= j < l < |c| && c[j].b == y ==> c[l].b == y
}

// MILESTONE (optional: change or delete)
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · InvNext (milestone)
  1. With the reference Inv the body stays empty: Next is in the requires, and Dafny unfolds
     every action and checks every conjunct of Inv by itself. Yours may need a step: if a
     membership conjunct (forall m :: m in c ==> ...) is reported broken after a receive or a
     loss, try R1's assert in the case of that action.                                 R4, R1
  2. While Inv is not right, read each failure as "which step breaks this conjunct, from
     which state my Inv allows?". Find such a state that no run reaches, and add the fact
     that rules it out. When the related location is a disjunct, Dafny does not say which
     fact inside it failed: in a copy, assert the fact you suspect for one case and one
     action, `if <case of s> && <Action>(s, s') { assert <fact about s'>; }`.               R3, R4
  Checkpoints. Inv := Safety: 1 error, "a postcondition could not be proved on this return
  path", related locations Inv's body and Safety's body. On the solution without the dc
  order of the first case, asserting the second case's dc fact for that case and Deliver:
  1 error, "assertion might not hold" at the assert, and the postcondition error goes.
*/
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}

// MILESTONE (optional: change or delete)
// Inv holds at every state of a trace.
/* SKELETON · TraceInv (milestone)
  1. Induction on k: at k == 0 from Init (InvInit); at k > 0 from this lemma at k - 1 (the
     recursive call) and the Next step between t[k - 1] and t[k] (InvNext).             R5, W1
  Checkpoints (on the solution, whose Inv has 3 top-level conjuncts). An empty body: 3 errors,
  "a postcondition could not be proved on this return path", one per conjunct of Inv (related
  locations the ensures and that conjunct). Without the recursive call: 3 errors, "a precondition for this call could not be proved" at
  the InvNext call, one per conjunct of Inv (without the InvNext call too: 3 postcondition
  errors instead). With an Inv for which InvNext verifies empty, Dafny unfolds Init, Next and
  Inv by itself, and the InvInit and InvNext calls can go; the recursive call cannot.
*/
lemma {:induction false} TraceInv(t: seq<State>, k: nat)
  requires IsTrace(t) && k < |t|
  ensures Inv(t[k])
{
  if k == 0 {
    InvInit(t[0]);
  } else {
    // WHY: the induction hypothesis; IsTrace links t[k - 1] to t[k] by Next.
    TraceInv(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  1. One forall statement over the indices of t, calling TraceInv and then InvSafe at each.
     A body of two calls concludes nothing by itself: the statement needs its own
     `ensures` (W1_safe in the guide). A body that is one call needs none.              R5, W1
  Checkpoints (on the solution, whose forall statement has `ensures Safety(t[k])`). An empty
  body: 1 error, "a postcondition could not be proved on this return path", related location
  the ensures. The forall statement with its ensures and an empty body: 1 error, "possible
  violation of postcondition of forall statement" (related location Safety's body). Without
  its ensures: 1 error, "a postcondition could not be proved on this return path" (related
  location TraceSafe's ensures), plus two warnings on the forall line, "the conclusion of the
  body of this forall statement will not be known outside the forall statement" and "Could
  not find a trigger for this quantifier" (warnings fail the checker). Without the TraceInv
  call: 3 errors, "a precondition for this call could not be proved" at the InvSafe call, one
  per conjunct of Inv. Without the InvSafe call it still verifies, with or without the
  ensures: the body is then one call, and Dafny unfolds Inv and gets Safety by itself.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safety(t[k])
// END SPEC
{
  forall k | 0 <= k < |t| ensures Safety(t[k]) {
    TraceInv(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Draw the two queues for a run of input [10, 20] and watch the bits. Over a FIFO queue an
    old bit can only sit IN FRONT of the new one, never behind it (R2). The receiver is either
    level with the sender (|out| == i) or one ahead (|out| == i + 1): a case split (R3).
H2. Case |out| == i (item i not yet delivered): dc is old-bit copies then new-bit copies, and
    every ack in ac carries the old bit. Case |out| == i + 1 (delivered, not yet acked): every
    copy in dc carries the new bit Bit(i), and ac is old-bit acks then new-bit acks. In both
    cases a dc copy with bit Bit(i) is exactly D(Bit(i), input[i]). Then TraceSafe: R5 and W1.
H3. && s.out <= s.input
    && (forall m :: m in s.dc && m.b == Bit(s.i) ==> s.i < |s.input| && m == D(Bit(s.i), s.input[s.i]))
    && (|| (|s.out| == s.i && TwoBlocks(s.dc, Bit(s.i)) && (forall m :: m in s.ac ==> m.b != Bit(s.i)))
        || (|s.out| == s.i + 1 && (forall m :: m in s.dc ==> m.b == Bit(s.i)) && TwoBlocks(s.ac, Bit(s.i))))
    TwoBlocks(c, y): forall j, l :: 0 <= j < l < |c| && c[j].b == y ==> c[l].b == y
*/
