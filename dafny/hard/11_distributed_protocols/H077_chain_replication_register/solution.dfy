// H077 | Chain replication refines a register | 60-90 min | chain replication, refinement, labelled steps, stuttering, abstraction function, sequence prefix, message invariant, induction over the chain, behaviors, trace inclusion, seq constructor, forall statement, milestones
// GOAL
//   Chain replication (van Renesse and Schneider, 2004) keeps one value on a chain of servers:
//   writes enter at the head, travel down the chain, and reads are answered by the tail. Prove
//   that every run of the chain looks, from outside, like a run of ONE register.
//   Protocol: c: Constants fixes the chain length c.n >= 2 for a run; servers are 0 (the head)
//   .. c.n - 1 (the tail). hist[i] is the sequence of writes server i has applied, in order.
//   net is the set of every message ever sent: a send adds to it and a receive never removes,
//   so messages may be lost (never received) or reordered, and a server may send the same entry
//   any number of times (Apply's idx guard below makes a stale or repeated copy unusable). There
//   is no crash step: a crashed server simply stops stepping. Init: every hist[i] and net are
//   empty. ClientWrite(v): the head appends v. Forward(j, k): server j (not the tail) sends its
//   entry k to server j + 1 as Fwd(j + 1, k, hist[j][k]), any entry, any number of times.
//   Apply(m): server m.dst (not the head) receives m and appends m.val, only when
//   m.idx == |hist[m.dst]| (m is the next entry it lacks). TailRead(v): the tail answers a read
//   with its last entry, Last(hist[c.n - 1]) (0 when it has none).
//   Each step has a label, what an observer outside sees: Submit(v) for ClientWrite(v), Commit
//   for an Apply at the tail, Read(v) for TailRead(v), and Internal for a Forward or an Apply at
//   any other server. Next(c, s, s', l) is one step with label l.
//   Spec machine (the register): SpecState(value, pending), where pending holds the writes
//   submitted and not yet committed. SpecInit: value 0, pending empty. Submit(v) appends v to
//   pending; Commit moves pending[0] into value (pending must be nonempty); Read(v) requires
//   v == value; Internal changes nothing (a stutter).
//   A behavior b with labels ls is a run of the chain: Init(c, b[0]), and b[i] steps to b[i + 1]
//   with label ls[i]. Prove ChainRefinesRegister: for every behavior, return a run a of the
//   spec machine with the SAME labels. So every read returns the last committed write, and
//   writes commit in the order they were submitted.
//   You design an invariant Inv and an abstraction function Abs from chain states to spec states
//   (both are holes below). The MILESTONEs are optional helpers stated with them.
//
// GUIDE
//   Entries R1–R5, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
datatype Constants = Constants(n: nat)

type Value = int

// "Server dst - 1 says: my entry idx is val."
datatype Msg = Fwd(dst: nat, idx: nat, val: Value)

datatype State = State(hist: seq<seq<Value>>, net: set<Msg>)

ghost predicate WF(c: Constants, s: State)
{
  c.n >= 2 && |s.hist| == c.n
}

ghost predicate Init(c: Constants, s: State)
{
  && WF(c, s)
  && (forall i :: 0 <= i < c.n ==> s.hist[i] == [])
  && s.net == {}
}

ghost predicate ClientWrite(c: Constants, s: State, s': State, v: Value)
{
  && WF(c, s)
  && s' == s.(hist := s.hist[0 := s.hist[0] + [v]])
}

ghost predicate Forward(c: Constants, s: State, s': State, j: nat, k: nat)
{
  && WF(c, s)
  && j + 1 < c.n
  && k < |s.hist[j]|
  && s' == s.(net := s.net + {Fwd(j + 1, k, s.hist[j][k])})
}

ghost predicate Apply(c: Constants, s: State, s': State, m: Msg)
{
  && WF(c, s)
  && m in s.net
  && 0 < m.dst < c.n
  && m.idx == |s.hist[m.dst]|
  && s' == s.(hist := s.hist[m.dst := s.hist[m.dst] + [m.val]])
}

function Last(t: seq<Value>): Value
{
  if |t| == 0 then 0 else t[|t| - 1]
}

ghost predicate TailRead(c: Constants, s: State, s': State, v: Value)
{
  && WF(c, s)
  && v == Last(s.hist[c.n - 1])
  && s' == s
}

datatype Label = Submit(v: Value) | Commit | Read(v: Value) | Internal

ghost predicate Next(c: Constants, s: State, s': State, l: Label)
{
  match l
  case Submit(v) => ClientWrite(c, s, s', v)
  case Commit => exists m: Msg :: m.dst == c.n - 1 && Apply(c, s, s', m)
  case Read(v) => TailRead(c, s, s', v)
  case Internal =>
    || (exists j: nat, k: nat :: Forward(c, s, s', j, k))
    || (exists m: Msg :: m.dst < c.n - 1 && Apply(c, s, s', m))
}

ghost predicate IsBehavior(c: Constants, b: seq<State>, ls: seq<Label>)
{
  && |b| == |ls| + 1
  && Init(c, b[0])
  && (forall i :: 0 <= i < |ls| ==> Next(c, b[i], b[i + 1], ls[i]))
}

// The spec machine: one register, and the writes submitted but not yet committed.
datatype SpecState = SpecState(value: Value, pending: seq<Value>)

ghost predicate SpecInit(a: SpecState)
{
  a == SpecState(0, [])
}

ghost predicate SpecNext(a: SpecState, a': SpecState, l: Label)
{
  match l
  case Submit(v) => a' == a.(pending := a.pending + [v])
  case Commit => |a.pending| > 0 && a' == SpecState(a.pending[0], a.pending[1..])
  case Read(v) => v == a.value && a' == a
  case Internal => a' == a
}

ghost predicate IsSpecBehavior(a: seq<SpecState>, ls: seq<Label>)
{
  && |a| == |ls| + 1
  && SpecInit(a[0])
  && (forall i :: 0 <= i < |ls| ==> SpecNext(a[i], a[i + 1], ls[i]))
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at Init, is kept by every step, and is strong enough
  for Abs and for every spec step. It has three roles, one conjunct each:
  1. The sizes: the state is well-formed. Every index into hist, in Inv, in the milestones'
     statements and in Abs, needs it.
  2. The chain is ordered: a server has applied only writes the server before it applied, in
     the same order (it copies them from that server). ChainPrefix below carries this role,
     server by server, all the way to the head.                                          R1, R2
  3. Messages tell the truth: what a message in net says about its sender (see Msg) is so.
     For that to make sense, its sender must be a real server.
  With a role missing, look for the counterexample to induction (E108): a state satisfying
  your Inv, unreachable, from which one step breaks it.
  Checkpoints (the solution with one conjunct deleted). Without the sizes: 5 errors, 4 "index
  out of range" (two in Inv itself, one in ChainPrefix's ensures, one in Abs) and "value does
  not satisfy the subset constraints of 'nat'" in Abs. Without the messages conjunct: 4
  errors, "a postcondition could not be proved on this return path": 3 in RefinesStep (related
  locations the chain conjunct, through Inv(c, s') of its ensures, and the two halves of
  SpecNext's Commit case, |a.pending| > 0 and a' == SpecState(…)), and one in BehaviorInv
  (the chain conjunct): an Apply of an untrue message breaks the order. Without the chain
  conjunct: 2 errors, in ChainPrefix and at RefinesStep's Submit case. An index written
  before the bound that guards it: one error, "index out of range", in Inv.
*/
ghost predicate Inv(c: Constants, s: State)
{
  && WF(c, s)
  // the chain is ordered: each history is a prefix of the one before it
  && (forall j :: 0 < j < c.n ==> s.hist[j] <= s.hist[j - 1])
  // messages tell the truth: Fwd(d, k, v) carries entry k of server d - 1
  && (forall m :: m in s.net ==>
        0 < m.dst < c.n && m.idx < |s.hist[m.dst - 1]| && s.hist[m.dst - 1][m.idx] == m.val)
}

// MILESTONE (optional: change or delete)
// Every server's history is a prefix of the head's.
/* SKELETON · ChainPrefix (milestone)
  1. Induction on j: the head itself (j == 0) needs nothing; for j > 0, the recursive call at
     j - 1 gives the server before j, and Inv's chain conjunct at j does the rest (prefix is
     transitive with no step). {:induction false} turns off Dafny's own induction, as in
     every lemma here whose proof is a recursive call.                                      R1, R2
  Checkpoint. An empty body: one error, "a postcondition could not be proved on this return
  path" (related location: s.hist[j] <= s.hist[0]).
*/
lemma {:induction false} ChainPrefix(c: Constants, s: State, j: nat)
  requires Inv(c, s) && j < c.n
  ensures s.hist[j] <= s.hist[0]
{
  if j > 0 {
    ChainPrefix(c, s, j - 1);
  }
}

/* SKELETON · Abs
  Yours to write: the spec state a chain state stands for. Inv(c, s) may be assumed (requires).
  1. value: a Read(v) of the chain must be a Read(v) of the register. Which server answers
     reads, and with what?
  2. pending: the writes submitted and not yet committed, oldest first. A write is submitted
     when it enters the chain and committed when it is applied at the end of it. Which
     servers' histories tell the two apart?
  3. Every index or slice in the body must be in range under Inv alone. When a bound needs the
     induction of ChainPrefix, call the lemma inside the body first, then give the value.    R3
  Checkpoint. In the solution, without the lemma call: one error, "lower bound out of range",
  at the slice.
*/
ghost function Abs(c: Constants, s: State): SpecState
  requires Inv(c, s)
{
  // WHY: the slice needs |tail| <= |head|, which only the induction over the chain gives
  ChainPrefix(c, s, c.n - 1);
  SpecState(Last(s.hist[c.n - 1]), s.hist[0][|s.hist[c.n - 1]|..])
}

// MILESTONE (optional: change or delete)
// One chain step is a spec step with the same label (Internal: a stutter).
/* SKELETON · RefinesStep (milestone)
  1. Inv(c, s'): no step, once Inv is right. The verifier unfolds Next by the label and checks
     each conjunct for each step.
  2. Submit(v): pending must grow by v at its end. A slice of a history with v appended is the
     old slice + [v] only when the slice's bound is known to be in range here, and Abs's
     definition does not export the fact its own lemma call gave.                             W1
  3. Commit: the tail applies a message, and Inv says its value is the sender's entry. The
     register needs it to be the first pending write. Which milestone fact, at which server,
     connects the two? Check whether it also gives step 2's bound. The message needs no
     name: the verifier unfolds Next's exists m by itself, and the lemma call alone closes
     the case. (Naming it, `if l.Commit? { var m: Msg :| m.dst == c.n - 1 && Apply(…); }`,
     verifies but adds nothing.)                                                          R1, W1
  4. Read and Internal need no step.
  Checkpoints. An empty body: 3 errors, "a postcondition could not be proved on this return
  path", related location the SpecNext of the ensures and "this proposition could not be
  proved" at a' == a.(pending := …) (Submit), at |a.pending| > 0 and at a' == SpecState(…)
  (Commit). ChainPrefix at the tail alone: the Submit error goes, the two Commit errors remain,
  whether or not the message is named. Naming it as `var m :| …` with no type: a resolution
  error, "type of the receiver is not fully determined at this program point", at m.dst.
  Naming it outside `if l.Commit?`: one error, "cannot establish the existence of LHS values
  that satisfy the such-that predicate".
*/
lemma RefinesStep(c: Constants, s: State, s': State, l: Label)
  requires Inv(c, s) && Next(c, s, s', l)
  ensures Inv(c, s') && SpecNext(Abs(c, s), Abs(c, s'), l)
{
  // WHY: Commit applies an entry of server c.n - 2 at the tail; it is the head's entry (the
  // first pending write) only because hist[c.n - 2] is a prefix of hist[0]. The same call
  // gives Submit its slice bound |hist[c.n - 1]| <= |hist[0]|.
  ChainPrefix(c, s, c.n - 2);
}

// MILESTONE (optional: change or delete)
// Inv holds at every state of a behavior.
/* SKELETON · BehaviorInv (milestone)
  1. Induction on i: b[0] satisfies Init; for i > 0, the recursive call at i - 1 gives Inv of
     b[i - 1], and the step b[i - 1] to b[i] keeps it with no further step.                      W2
  Checkpoint. An empty body: 3 errors, "a postcondition could not be proved on this return
  path", one per conjunct of Inv (related locations: WF's body, the chain conjunct, the
  messages conjunct).
*/
lemma {:induction false} BehaviorInv(c: Constants, b: seq<State>, ls: seq<Label>, i: nat)
  requires IsBehavior(c, b, ls) && i < |b|
  ensures Inv(c, b[i])
{
  if i > 0 {
    BehaviorInv(c, b, ls, i - 1);
  }
}

/* SKELETON · ChainRefinesRegister
  The spec run is Abs at every state of the behavior.
  1. Abs(c, b[i]) needs Inv(c, b[i]) at every i: a forall statement whose body calls
     BehaviorInv.                                                                          R4, W3
  2. a := seq(|b|, …), with Abs(c, b[i]) at index i. The lambda's body is checked with the
     facts known before the line, so step 1 supplies Abs's requires.                         R5, W3
  3. SpecInit(a[0]) needs no step. Each spec step a[i] to a[i + 1]: a second forall statement,
     whose body calls RefinesStep at i.                                                    R4, W3
  Checkpoints. An empty body: 4 errors, 3 "a postcondition could not be proved on this return
  path", with related locations |a| == |ls| + 1, SpecInit(a[0]) and the forall of
  IsSpecBehavior, then "out-parameter 'a' … might be uninitialized". Without step 1: 5
  errors, 3 "function precondition could not be proved" at the seq line (related location
  requires Inv(c, s) of Abs, and one conjunct of Inv each) and 2 "a precondition for this call
  could not be proved" at RefinesStep. Step 1 with an empty body: 3 "possible violation of
  postcondition of forall statement". Without step 3: one error, related location the forall
  of IsSpecBehavior.
*/

// BEGIN SPEC
lemma ChainRefinesRegister(c: Constants, b: seq<State>, ls: seq<Label>) returns (a: seq<SpecState>)
  requires IsBehavior(c, b, ls)
  ensures IsSpecBehavior(a, ls)
// END SPEC
{
  // WHY: Abs(c, b[i]) inside the lambda needs Inv(c, b[i]) for every i, known before the seq
  forall i | 0 <= i < |b| ensures Inv(c, b[i]) {
    BehaviorInv(c, b, ls, i);
  }
  a := seq(|b|, i requires 0 <= i < |b| => Abs(c, b[i]));
  forall i | 0 <= i < |ls| ensures SpecNext(a[i], a[i + 1], ls[i]) {
    RefinesStep(c, b[i], b[i + 1], ls[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Abs is the key idea: the register's value is what the tail answers, and pending is what
    the head has applied and the tail has not. Inv must make that well-formed and keep it
    right: the histories form a chain of prefixes, and messages carry true entries (R1).
    ChainPrefix and BehaviorInv are inductions (R2, W2); the main lemma maps Abs over the
    behavior (R4, R5, W3).
H2. Inv in words: WF; each server's history (after the head) is a prefix of the history of
    the server before it; every message goes to a server after the head, its index lies inside
    its sender's history, and its value is the sender's entry there. Abs: the tail's Last, and
    the head's history from the tail's length on, after a ChainPrefix call that bounds that
    length (R3). RefinesStep: a tail Apply appends the sender's entry and the register pops the
    head's, so call ChainPrefix at the sender of the tail's messages (W1). Main lemma: Inv at
    every index first (R4), then the seq (R5), then each spec step (R4).
H3. Inv:     && WF(c, s) && (forall j :: 0 < j < c.n ==> s.hist[j] <= s.hist[j - 1])
             && (forall m :: m in s.net ==> 0 < m.dst < c.n && m.idx < |s.hist[m.dst - 1]|
                                             && s.hist[m.dst - 1][m.idx] == m.val)
    Abs:     ChainPrefix(c, s, c.n - 1);
             SpecState(Last(s.hist[c.n - 1]), s.hist[0][|s.hist[c.n - 1]|..])
*/
