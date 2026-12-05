// M143 | Incremental credits are conserved | 8-12 min | state machine, reliable FIFO channel, inductive invariant, conservation law, recursive spec function, sequence extensionality, induction, helper lemma, such-that [R47]
// GOAL
//   Incremental credit-based flow control (as in Fibre Channel buffer-to-buffer credits or HTTP/2
//   WINDOW_UPDATE): one sender, one receiver, a receive buffer of B = 4 slots. A credit is the
//   sender's permission to fill one free slot: the sender transmits only while it holds one.
//   Channel model: ReliableFifo, one channel each way: wire carries packets (int payloads) to
//   the receiver, ret carries Credit(n) messages back. On a channel ch, sending a message m
//   appends it (ch + [m]); receiving takes the head ch[0] and leaves ch[1..]. So nothing is
//   lost, duplicated or reordered, but a message may wait any number of steps.
//   State: credits (the sender's count), wire, buf (the packets in the receive buffer, oldest
//   first) and ret. Init: 4 credits, everything else empty. Send(v): with credits > 0, spend one
//   and put v on wire. Arrive: the head of wire goes to the end of buf (no capacity check, so the
//   model could overflow). Free(n): the application reads the oldest n packets (0 < n <= |buf|)
//   and the receiver returns all n slots in one Credit(n) (incremental, batched credits).
//   Return: the sender takes the head Credit(n) of ret and adds n to credits. Next is one step
//   of any of the four kinds. Safety: |buf| <= B.
//   Sum(ret) adds up the credits in flight, head first. The inductive invariant Inv is frozen: the
//   conservation law credits + |wire| + |buf| + Sum(ret) == B (each slot is accounted for
//   exactly once: an unspent credit, a packet on the wire, a full slot, or a credit on its way
//   back). InvInit (Init ==> Inv) and InvSafe (Inv ==> Safety) are already proved. Prove InvNext:
//   Inv and one Next step give Inv after the step.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const B := 4

datatype Credit = Credit(n: nat)

datatype State = State(credits: nat, wire: seq<int>, buf: seq<int>, ret: seq<Credit>)

ghost function Sum(cs: seq<Credit>): nat
{
  if |cs| == 0 then 0 else cs[0].n + Sum(cs[1..])
}

ghost predicate Init(s: State)
{
  s == State(B, [], [], [])
}

ghost predicate Send(s: State, s': State, v: int)
{
  && s.credits > 0
  && s' == s.(credits := s.credits - 1, wire := s.wire + [v])
}

ghost predicate Arrive(s: State, s': State)
{
  && |s.wire| > 0
  && s' == s.(wire := s.wire[1..], buf := s.buf + [s.wire[0]])
}

ghost predicate Free(s: State, s': State, n: nat)
{
  && 0 < n <= |s.buf|
  && s' == s.(buf := s.buf[n..], ret := s.ret + [Credit(n)])
}

ghost predicate Return(s: State, s': State)
{
  && |s.ret| > 0
  && s' == s.(credits := s.credits + s.ret[0].n, ret := s.ret[1..])
}

ghost predicate Next(s: State, s': State)
{
  || (exists v: int :: Send(s, s', v))
  || Arrive(s, s')
  || (exists n: nat :: Free(s, s', n))
  || Return(s, s')
}

ghost predicate Safety(s: State)
{
  |s.buf| <= B
}

ghost predicate Inv(s: State)
{
  s.credits + |s.wire| + |s.buf| + Sum(s.ret) == B
}

lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

lemma InvSafe(s: State)
  requires Inv(s)
  ensures Safety(s)
{
}
// END SPEC

lemma {:induction false} SumAppend(cs: seq<Credit>, x: Credit)
  ensures Sum(cs + [x]) == Sum(cs) + x.n
{
  if |cs| > 0 {
    // WHY: Sum unfolds (cs + [x]) to its head plus Sum((cs + [x])[1..]); the recursive call is
    // about cs[1..] + [x]. Dafny compares those two sequences only when asked.
    assert (cs + [x])[1..] == cs[1..] + [x];
    SumAppend(cs[1..], x);
  }
}

/* SKELETON · InvNext
  1. Find the action Dafny cannot check by itself. Sum peels ret at its head, and Dafny unfolds
     it one level there with no help. Ask which action changes ret somewhere other than the
     head: that action's Sum is the fact still missing.
  2. State a helper lemma outside the spec (here, above InvNext) that gives Sum of the changed
     channel in terms of Sum of the old one. Declare it `lemma {:induction false}`, so the
     induction is your own call. Its body is an induction along the channel: when it is
     nonempty, line up the changed channel's tail with the rest of the old one, which is an
     extensionality step (R1), then call the helper on the rest (R2).                      R1, R2
  3. In InvNext, that action's parameter is hidden under an `exists` inside Next. Name it with
     a guarded such-that (R3) and call the helper at it.                                   R3, W1
  Checkpoints. Empty InvNext body (the stub): "a postcondition could not be proved on this
  return path" at the body's `{`, related locations ensures Inv(s') and the `==` of Inv; one
  error. The helper without its extensionality step, or without its recursive call: one such
  error at the helper's `if`, related location the helper's ensures. Steps 1–2 without step 3:
  the stub's error. `var n: nat :| …;` with no `if`: "cannot establish the existence of LHS
  values that satisfy the such-that predicate".
*/

// BEGIN SPEC
lemma InvNext(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  // WHY: `var n :| Free(s, s', n);` would need a Free step to exist, and Next may be any of the
  // four actions; the `if` form names n only on the Free path.
  if n: nat :| Free(s, s', n) {
    SumAppend(s.ret, Credit(n));
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only Free fails: it puts Credit(n) at the END of ret, and Sum is defined from the head, so
    Dafny does not know Sum(s.ret + [Credit(n)]). Prove that fact once, in a helper (R1, R2),
    and use it in the Free case (R3).
H2. lemma {:induction false} SumAppend(cs: seq<Credit>, x: Credit)
    ensures Sum(cs + [x]) == Sum(cs) + x.n, by induction on cs (R2_concat has the same
    shape, with [x] for t). In InvNext, name Free's n as R3_glue names its t.
H3. The helper's extensionality step (R1) is  assert (cs + [x])[1..] == cs[1..] + [x];
    and InvNext names Free's parameter (R3) with  if n: nat :| Free(s, s', n) { … }
*/
