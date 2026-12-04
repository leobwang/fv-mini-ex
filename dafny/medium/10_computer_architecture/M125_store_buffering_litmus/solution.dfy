// M125 | Store buffering: SC forbids, TSO allows | 15-20 min | inductive invariant, interleaving semantics, exists witness, store buffer, sequence equations inside a datatype, computer architecture
// GOAL
//   Litmus test SB (store buffering). Two threads share the memory locations x and y, both 0 at
//   the start. T0 runs  x := 1; r0 := y  and T1 runs  y := 1; r1 := x  (r0, r1 are registers).
//   pc0 and pc1 count the instructions each thread has run (2 = done). Can both loads read 0?
//   SC (sequential consistency): one step runs one whole instruction of one thread, directly on
//   memory. Which thread steps is the argument t of SCStep, so a lemma for every t covers every
//   interleaving. Write Inv, an inductive invariant of SC. The three obligations are frozen with
//   empty bodies, so your Inv alone must make them verify: SCInitInv (the start state satisfies
//   Inv), SCNextInv (every step keeps Inv) and SCSafety (Inv and both threads done ==> not both
//   r0 == 0 and r1 == 0). SCForbids, proved from them, says no SC schedule ends with r0 = r1 = 0.
//   TSO (a named subset of x86-TSO: no fences, no read-modify-write): a store goes into its
//   thread's store buffer (sb0 or sb1, a FIFO seq<W> of pending writes, oldest first). A load
//   takes the youngest pending write to its location in its OWN buffer (Lookup), else memory.
//   Drain(t) writes the oldest entry of t's buffer to memory. TSORun applies a seq<Ev> of events;
//   it gives None as soon as one is disabled (Exec of a done thread, Drain of an empty buffer).
//   Prove TSOAllows: some event trace from TSOInit ends with both threads done, both buffers
//   empty, r0 == 0 and r1 == 0 (Ends00). Option is defined here: Dafny's standard libraries
//   are not enabled under the checker.
//
// GUIDE
//   Entries R1–R3, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate and the lemma below each have a SKELETON: the order in which those entries are
//   used.

/* SKELETON · Inv
  1. Start from what SCSafety needs: when both threads are done, r0 and r1 are not both 0.
     Alone, that conjunct is not inductive: SCNextInv fails, and the state it fails on is
     one that no schedule reaches.                                                             R1
  2. Find that state. Which thread runs the last instruction, which location does its load
     read, and what does that location hold if the other thread has already stored? Add one
     conjunct per thread that ties a memory location to that thread's pc (has its store run
     yet?).                                                                                R1, W1
  The frozen lemmas have empty bodies, so every conjunct must be a plain fact about the fields
  of s (no exists, no history) that the verifier can check by itself.
  Checkpoints. Inv still true: one error, "a postcondition could not be proved on this return
  path", at ensures !(s.r0 == 0 && s.r1 == 0) of SCSafety. Inv = step 1's conjunct only: the
  same error at ensures Inv(SCStep(s, t)) of SCNextInv, related location that conjunct. Only
  one of step 2's conjuncts: the same error, same place. Inv false: the same error at ensures
  Inv(SCInit) of SCInitInv. Try them on a copy with tools/check-file <copy>.
*/

// BEGIN SPEC
datatype Tid = T0 | T1

// x, y: memory. pc0, pc1: instructions run. r0, r1: registers.
datatype SC = SC(x: int, y: int, pc0: nat, pc1: nat, r0: int, r1: int)

const SCInit := SC(0, 0, 0, 0, 0, 0)

// One atomic instruction of thread t. A finished thread stutters.
function SCStep(s: SC, t: Tid): SC
{
  match t
  case T0 =>
    if s.pc0 == 0 then s.(x := 1, pc0 := 1)
    else if s.pc0 == 1 then s.(r0 := s.y, pc0 := 2)
    else s
  case T1 =>
    if s.pc1 == 0 then s.(y := 1, pc1 := 1)
    else if s.pc1 == 1 then s.(r1 := s.x, pc1 := 2)
    else s
}

// The schedule ts: ts[k] is the thread that runs step k.
function SCRun(s: SC, ts: seq<Tid>): SC
  decreases |ts|
{
  if |ts| == 0 then s else SCRun(SCStep(s, ts[0]), ts[1..])
}

ghost predicate SCDone(s: SC)
{
  s.pc0 == 2 && s.pc1 == 2
}

ghost predicate Inv(s: SC)
// END SPEC
{
  && (s.pc0 >= 1 ==> s.x == 1)
  && (s.pc1 >= 1 ==> s.y == 1)
  && (SCDone(s) ==> !(s.r0 == 0 && s.r1 == 0))
}

// BEGIN SPEC
lemma SCInitInv()
  ensures Inv(SCInit)
{
}

lemma SCNextInv(s: SC, t: Tid)
  requires Inv(s)
  ensures Inv(SCStep(s, t))
{
}

lemma SCSafety(s: SC)
  requires Inv(s) && SCDone(s)
  ensures !(s.r0 == 0 && s.r1 == 0)
{
}

lemma {:induction false} SCRunInv(s: SC, ts: seq<Tid>)
  requires Inv(s)
  ensures Inv(SCRun(s, ts))
  decreases |ts|
{
  if |ts| > 0 {
    SCNextInv(s, ts[0]);
    SCRunInv(SCStep(s, ts[0]), ts[1..]);
  }
}

lemma SCForbids(ts: seq<Tid>)
  ensures SCDone(SCRun(SCInit, ts)) ==> !(SCRun(SCInit, ts).r0 == 0 && SCRun(SCInit, ts).r1 == 0)
{
  SCInitInv();
  SCRunInv(SCInit, ts);
  if SCDone(SCRun(SCInit, ts)) {
    SCSafety(SCRun(SCInit, ts));
  }
}
// END SPEC

/* SKELETON · TSOAllows
  1. Choose the trace on paper, as a list of events. Under TSO a store waits in its own
     buffer until a Drain, and only its own thread's loads see it there. Write down the
     eight fields of the state after every event.
  2. Name those states (var s1 := TSO(…);) and assert every step, TSOStep(s0, e) == Some(s1),
     so that an error points at one event. Two kinds of step need help: a store into an
     empty buffer computes [] + [w], and a drain of a one-entry buffer computes [w][1..].
     Inside Some(TSO(…)) the verifier does not compare those with [w] and [] element by
     element: assert each sequence equation on the line before its step.                   R3, W2
  3. The goal is an exists, and the verifier never invents a trace: assert Ends00 at your
     literal trace. After step 2's asserts it follows; TSORun alone is not evaluated that far
     (see the Trap "Name the states").                                                         R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", at
  ensures exists es: seq<Ev> :: Ends00(es). Without step 3's assert: the same. A step assert
  whose sequence equation is missing: "assertion might not hold" on that step. A trace that
  drains T0's store before T1's load: "assertion might not hold" at the Ends00 assert, related
  location the r1 == 0 conjunct of Ends00.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

datatype Loc = X | Y

// A pending write: location a gets value v.
datatype W = W(a: Loc, v: int)

datatype Ev = Exec(t: Tid) | Drain(t: Tid)

datatype TSO = TSO(x: int, y: int, pc0: nat, pc1: nat, r0: int, r1: int, sb0: seq<W>, sb1: seq<W>)

const TSOInit := TSO(0, 0, 0, 0, 0, 0, [], [])

// What a load of a sees: the youngest write to a in the buffer sb, else the memory value m.
function Lookup(sb: seq<W>, a: Loc, m: int): int
  decreases |sb|
{
  if |sb| == 0 then m
  else if sb[|sb| - 1].a == a then sb[|sb| - 1].v
  else Lookup(sb[..|sb| - 1], a, m)
}

function Write(s: TSO, w: W): TSO
{
  if w.a == X then s.(x := w.v) else s.(y := w.v)
}

function TSOStep(s: TSO, e: Ev): Option<TSO>
{
  match e
  case Exec(T0) =>
    if s.pc0 == 0 then Some(s.(sb0 := s.sb0 + [W(X, 1)], pc0 := 1))
    else if s.pc0 == 1 then Some(s.(r0 := Lookup(s.sb0, Y, s.y), pc0 := 2))
    else None
  case Exec(T1) =>
    if s.pc1 == 0 then Some(s.(sb1 := s.sb1 + [W(Y, 1)], pc1 := 1))
    else if s.pc1 == 1 then Some(s.(r1 := Lookup(s.sb1, X, s.x), pc1 := 2))
    else None
  case Drain(T0) =>
    if |s.sb0| == 0 then None else Some(Write(s, s.sb0[0]).(sb0 := s.sb0[1..]))
  case Drain(T1) =>
    if |s.sb1| == 0 then None else Some(Write(s, s.sb1[0]).(sb1 := s.sb1[1..]))
}

function TSORun(s: TSO, es: seq<Ev>): Option<TSO>
  decreases |es|
{
  if |es| == 0 then Some(s)
  else match TSOStep(s, es[0])
    case None => None
    case Some(s1) => TSORun(s1, es[1..])
}

ghost predicate Ends00(es: seq<Ev>)
{
  var o := TSORun(TSOInit, es);
  && o.Some?
  && o.val.pc0 == 2 && o.val.pc1 == 2
  && o.val.sb0 == [] && o.val.sb1 == []
  && o.val.r0 == 0 && o.val.r1 == 0
}

lemma TSOAllows()
  ensures exists es: seq<Ev> :: Ends00(es)
// END SPEC
{
  // Both stores wait in the buffers while both loads read memory; then both buffers drain.
  var s1 := TSO(0, 0, 1, 0, 0, 0, [W(X, 1)], []);
  var s2 := TSO(0, 0, 1, 1, 0, 0, [W(X, 1)], [W(Y, 1)]);
  var s3 := TSO(0, 0, 2, 1, 0, 0, [W(X, 1)], [W(Y, 1)]);
  var s4 := TSO(0, 0, 2, 2, 0, 0, [W(X, 1)], [W(Y, 1)]);
  var s5 := TSO(1, 0, 2, 2, 0, 0, [], [W(Y, 1)]);
  var s6 := TSO(1, 1, 2, 2, 0, 0, [], []);
  // WHY: inside Some(TSO(…)) a computed buffer such as [] + [w] is not compared element by
  // element with [w]: each sequence equation is asserted before the step that needs it.
  assert [] + [W(X, 1)] == [W(X, 1)];
  assert TSOStep(TSOInit, Exec(T0)) == Some(s1);
  assert [] + [W(Y, 1)] == [W(Y, 1)];
  assert TSOStep(s1, Exec(T1)) == Some(s2);
  assert TSOStep(s2, Exec(T0)) == Some(s3);
  assert TSOStep(s3, Exec(T1)) == Some(s4);
  assert [W(X, 1)][1..] == [];
  assert TSOStep(s4, Drain(T0)) == Some(s5);
  assert [W(Y, 1)][1..] == [];
  assert TSOStep(s5, Drain(T1)) == Some(s6);
  assert Ends00([Exec(T0), Exec(T1), Exec(T0), Exec(T1), Drain(T0), Drain(T1)]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SC: with only the safety conjunct, SCNextInv fails on a state where T1 is done but y is
    still 0, so T0's load reads 0 (R1, W1). TSO: a store sits in its buffer until a Drain, so
    the other thread's load reads memory (R2, W2).
H2. Inv: the safety conjunct, plus "once T0's store has run, x == 1" and "once T1's store has
    run, y == 1". TSO trace: both stores, then both loads, then both drains. When you assert
    the steps one by one, the two stores and the two drains are the steps that need R3's
    sequence equations.
H3. Inv:  && (s.pc0 >= 1 ==> s.x == 1)
          && (s.pc1 >= 1 ==> s.y == 1)
          && (SCDone(s) ==> !(s.r0 == 0 && s.r1 == 0))
    TSOAllows:  var s1 := TSO(0, 0, 1, 0, 0, 0, [W(X, 1)], []);  … up to
                var s6 := TSO(1, 1, 2, 2, 0, 0, [], []);
                assert [] + [W(X, 1)] == [W(X, 1)];  assert TSOStep(TSOInit, Exec(T0)) == Some(s1);
                …  assert [W(Y, 1)][1..] == [];  assert TSOStep(s5, Drain(T1)) == Some(s6);
                assert Ends00([Exec(T0), Exec(T1), Exec(T0), Exec(T1), Drain(T0), Drain(T1)]);
*/
