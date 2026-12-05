// H088 | DHCP leases never double-assign an address | 60-100 min | state machine, SetNetwork, integer clock, timed invariant, fresh transaction ids, in-flight message invariant, inductive invariant design, trace induction, forall statement, milestones, network protocols
// GOAL
//   DHCP (RFC 2131) lets a server lend IP addresses to clients for a limited time, a lease. Prove
//   that two clients never hold the same address at once. The model is a subset: one server,
//   NC = 3 clients (type Client: 0 .. 2), NA = 2 addresses (type Addr: 0 .. 1), no RENEW or
//   REBIND, and one global clock now (an integer tick count, no drift) that only Tick advances.
//   A State has now; nextXid, a counter that stands for the clients' random choice of
//   transaction ids (xid), so no xid is used twice; cl, where cl[c] is client c's state: Idle,
//   Pending(xid, sentAt) (it sent a request with id xid at time sentAt and waits for the
//   answer) or Bound(addr, exp) (it may use addr while now < exp); lease, the server's table,
//   where lease[a] is None (never lent) or Some(Lease(owner, exp)); and net. WF(s): cl has NC
//   entries and lease has NA.
//   Channel model: SetNetwork. net is the set of every message ever sent; sending adds to it,
//   receiving needs m in net and never removes it (so messages may be lost, duplicated,
//   reordered or delayed).
//   Init: now = 0, nextXid = 0, every client Idle, nothing lent, net empty. Steps: Tick: now
//   goes up by 1. SendRequest(c): client c, in any state, starts over: it sends
//   Request(c, nextXid) and becomes Pending(nextXid, now). Grant(m, a, dur): the server answers
//   a Request m in net with an address a that is Free (never lent, or now >= its lease's exp)
//   and any lease time dur: lease[a] := Lease(m.c, now + dur), and it sends Ack(m.c, m.xid, a,
//   dur). Bind(m): a client Pending with the xid of an Ack m in net becomes
//   Bound(m.a, sentAt + m.dur): it measures the lease from when it SENT its request.
//   Next(s, s'): some step leads from s to s'. Holds(s, c, a): c is Bound to a and now < exp.
//   Safety: WF, and Holds(s, c1, a) && Holds(s, c2, a) ==> c1 == c2 for all clients c1, c2
//   and addresses a. IsTrace(t): t[0] satisfies Init and each state of t is one Next step
//   after the one before.
//   Prove TraceSafe: Safety holds at every state of every trace. You design the inductive
//   invariant Inv (a hole below). The MILESTONEs are optional helpers stated with it: Covered,
//   InvInit (Init ==> Inv), InvNext (Inv and a Next step ==> Inv after it), InvSafe
//   (Inv ==> Safety) and InvAt. TraceSafe carries {:induction false}, which turns off Dafny's
//   own induction: the induction over the trace is a call you write.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. Inv, Covered and InvNext have their own SKELETON; InvAt's steps are in TraceSafe's;
//   InvInit and InvSafe have none (once Inv is right, both verify with an empty body).

// BEGIN SPEC
datatype Option<T> = None | Some(val: T)

const NC := 3
const NA := 2
type Client = c: int | 0 <= c < NC
type Addr = a: int | 0 <= a < NA

datatype CState = Idle | Pending(xid: nat, sentAt: nat) | Bound(addr: Addr, exp: nat)

datatype Lease = Lease(owner: Client, exp: nat)

datatype Msg = Request(c: Client, xid: nat) | Ack(c: Client, xid: nat, a: Addr, dur: nat)

datatype State = State(now: nat, nextXid: nat, cl: seq<CState>, lease: seq<Option<Lease>>, net: set<Msg>)

ghost predicate WF(s: State)
{
  |s.cl| == NC && |s.lease| == NA
}

ghost predicate Init(s: State)
{
  s == State(0, 0, [Idle, Idle, Idle], [None, None], {})
}

ghost predicate Tick(s: State, s': State)
{
  && WF(s)
  && s' == s.(now := s.now + 1)
}

ghost predicate SendRequest(s: State, s': State, c: Client)
{
  && WF(s)
  && s' == s.(nextXid := s.nextXid + 1,
              cl := s.cl[c := Pending(s.nextXid, s.now)],
              net := s.net + {Request(c, s.nextXid)})
}

ghost predicate Free(s: State, a: Addr)
  requires WF(s)
{
  s.lease[a] == None || s.now >= s.lease[a].val.exp
}

ghost predicate Grant(s: State, s': State, m: Msg, a: Addr, dur: nat)
{
  && WF(s)
  && m in s.net
  && m.Request?
  && Free(s, a)
  && s' == s.(lease := s.lease[a := Some(Lease(m.c, s.now + dur))],
              net := s.net + {Ack(m.c, m.xid, a, dur)})
}

ghost predicate Bind(s: State, s': State, m: Msg)
{
  && WF(s)
  && m in s.net
  && m.Ack?
  && s.cl[m.c].Pending?
  && s.cl[m.c].xid == m.xid
  && s' == s.(cl := s.cl[m.c := Bound(m.a, s.cl[m.c].sentAt + m.dur)])
}

ghost predicate Next(s: State, s': State)
{
  || Tick(s, s')
  || (exists c: Client :: SendRequest(s, s', c))
  || (exists m: Msg, a: Addr, dur: nat :: Grant(s, s', m, a, dur))
  || (exists m: Msg :: Bind(s, s', m))
}

ghost predicate Holds(s: State, c: Client, a: Addr)
  requires WF(s)
{
  s.cl[c].Bound? && s.cl[c].addr == a && s.now < s.cl[c].exp
}

ghost predicate Safety(s: State)
{
  && WF(s)
  && forall c1: Client, c2: Client, a: Addr :: Holds(s, c1, a) && Holds(s, c2, a) ==> c1 == c2
}

ghost predicate IsTrace(t: seq<State>)
{
  |t| >= 1 && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Yours to write: a predicate that holds at Init, is kept by every step, and gives Safety.
  Safety alone is not kept (try it: InvNext fails). Write one conjunct per line, so that an
  error's related location names one role. The roles (the formulas are yours):
  1. The lengths (WF), first, so that later conjuncts may index cl and lease.
  2. A Bound client is harmless: the expiry it believes for its address is Covered (the
     milestone below). Safety follows from this alone.                                 R1
  3. An Ack in flight that its client would still accept is harmless when it arrives: the
     expiry the client would then compute is Covered for that Ack's address.            R1
  4. A Pending client's recorded send time is not in the future.                        R3
  5. Every xid in net is below nextXid, so a new request's xid matches no old message. R2
  Work from the failures: Inv := Safety, then add what InvNext asks for. The related location
  names the conjunct a step BROKE, not the one that is missing; the InvNext SKELETON shows how
  to find which step.                                                                    R4
  Checkpoints (the solution with one part deleted; run tools/check-file on a copy). The stub:
  4 errors, "a postcondition could not be proved on this return path": 3 in InvSafe (related
  locations the two halves of WF's body and Safety's forall) and 1 in TraceSafe. Inv :=
  Safety(s): 1 such error, in InvNext (related locations Inv's body and Safety's forall).
  Without role 2: 1 error, in InvSafe (related location Safety's forall). Without role 3: 1
  error, in InvNext, related location role 2. Without role 4, or without role 5: 1 error, in
  InvNext, related location role 3. Without role 1: 7 errors, "index out of range" and
  "function precondition could not be proved" inside Inv, and 2 in InvSafe.
*/
ghost predicate Inv(s: State)
{
  && WF(s)
  // a Bound client's belief is harmless
  && (forall c: Client :: s.cl[c].Bound? ==> Covered(s, c, s.cl[c].addr, s.cl[c].exp))
  // WHY: Safety alone is not kept: Bind turns an Ack into a belief, so every Ack the client
  // would still accept must already be harmless, with the expiry Bind will compute.
  && (forall m :: m in s.net && m.Ack? && s.cl[m.c].Pending? && s.cl[m.c].xid == m.xid
        ==> Covered(s, m.c, m.a, s.cl[m.c].sentAt + m.dur))
  // WHY: Grant at time now gives exp now + dur; the Ack is harmless only if sentAt <= now.
  && (forall c: Client :: s.cl[c].Pending? ==> s.cl[c].sentAt <= s.now)
  // WHY: SendRequest makes a new Pending xid; no old Ack may carry it (fresh ids).
  && (forall m :: m in s.net ==> m.xid < s.nextXid)
}

// MILESTONE (optional: change or delete)
// Covered(s, c, a, e): client c believing that it may use address a until time e cannot clash
// with any other client.
/* SKELETON · Covered (milestone)
  1. Two cases, joined by ||. One is about the clock alone: a Tick keeps it, since now only
     grows. The other is about the server's record lease[a] (who owns it, and until when).
     When Grant re-lends a, its guard Free says the old record has run out; that must move
     the old owner's belief into the first case.                                         R1
  Checkpoint. The solution with Covered left `true`: 1 error, "a postcondition could not be
  proved on this return path", in InvSafe (related location Safety's forall).
*/
ghost predicate Covered(s: State, c: Client, a: Addr, e: nat)
  requires WF(s)
{
  // WHY: the first case survives Tick; Free moves the old owner from the second case to it.
  e <= s.now || (s.lease[a].Some? && s.lease[a].val.owner == c && e <= s.lease[a].val.exp)
}

// MILESTONE (optional: change or delete)
lemma InvInit(s: State)
  requires Init(s)
  ensures Inv(s)
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · InvNext (milestone)
  1. Once Inv is right, the body stays empty: Next is in the requires, and Dafny unfolds every
     action and checks every conjunct of Inv by itself.                                    R1
  2. While Inv is not right, the error names the conjunct that broke but not the step that
     broke it. In a copy, give each action its own branch with its own assert, such as
     `if exists m: Msg :: Bind(s, s', m) { assert Inv(s'); }`: the failing assert is in the
     branch of the step that breaks it. Then find a state that your Inv allows but no run
     reaches, from which that step breaks the conjunct, and add a fact that rules that state
     out.                                                                          R4, R3, R2
  Checkpoints. On the solution with four branches (Tick, SendRequest, Grant, Bind), each
  `{ assert Inv(s'); }`: without role 4, 1 error, "assertion might not hold" in the Grant
  branch (related location role 3); without role 5, the same in the SendRequest branch;
  without role 3, the same in the Bind branch (related location role 2). The postcondition
  error goes: a failed assert is assumed after it. Use the branches once role 2 is in: with
  Inv := Safety every branch fails, even Tick's, because Dafny does not match Holds after a
  step with Holds before it.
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
lemma {:induction false} InvAt(t: seq<State>, k: nat)
  requires IsTrace(t) && k < |t|
  ensures Inv(t[k])
{
  if k > 0 {
    InvAt(t, k - 1);
    InvNext(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  1. InvAt, by induction on k: at k == 0 from Init (InvInit), at k > 0 from InvAt at k - 1 (the
     recursive call) and the Next step between t[k - 1] and t[k] (InvNext).               R5, W1
  2. In TraceSafe: one forall statement over the indices of t, calling InvAt and then InvSafe
     at each.                                                                             R5, W1
  Checkpoints (on the solution). An empty body: 1 error, "a postcondition could not be proved
  on this return path", related location the ensures. InvAt without the recursive call: 4
  errors, "a precondition for this call could not be proved" at the InvNext call, one per
  conjunct after WF. InvAt with an empty body: 5 postcondition errors, one per conjunct of Inv
  (the same without {:induction false}: Dafny does not find this induction itself). The
  forall statement without the InvAt call: 5 precondition errors at the InvSafe call (Dafny
  lists at most five per lemma). With this Inv, InvNext and InvSafe verify empty, so Dafny
  unfolds them by itself and their calls can go; the recursive call cannot.
*/

// BEGIN SPEC
lemma {:induction false} TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safety(t[k])
// END SPEC
{
  forall k | 0 <= k < |t|
    ensures Safety(t[k])
  {
    InvAt(t, k);
    InvSafe(t[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the protocol by hand: client 0 asks at time 0 and gets address 0 for 1 tick, but the
    Ack is delayed; at time 1 the server lends address 0 to client 1. What must be true of the
    late Ack when client 0 finally takes it? That is why the client counts from sentAt (R1).
    Then follow the failures: which step breaks which conjunct (R4), and what rules out the
    bad state: a send time in the future (R3), or an old Ack that matches a new xid (R2).
H2. Covered(s, c, a, e): e is already past, or lease[a] is Some, owned by c, with exp no
    earlier than e. Inv: WF; every Bound client's (addr, exp) is Covered; every Ack m in net
    whose client is Pending with m.xid is Covered for (m.c, m.a, sentAt + m.dur); Pending send
    times are <= now; every message's xid is < nextXid. Then TraceSafe: R5 and W1.
H3. Covered: e <= s.now || (s.lease[a].Some? && s.lease[a].val.owner == c && e <= s.lease[a].val.exp)
    Inv:
    && WF(s)
    && (forall c: Client :: s.cl[c].Bound? ==> Covered(s, c, s.cl[c].addr, s.cl[c].exp))
    && (forall m :: m in s.net && m.Ack? && s.cl[m.c].Pending? && s.cl[m.c].xid == m.xid
          ==> Covered(s, m.c, m.a, s.cl[m.c].sentAt + m.dur))
    && (forall c: Client :: s.cl[c].Pending? ==> s.cl[c].sentAt <= s.now)
    && (forall m :: m in s.net ==> m.xid < s.nextXid)
    InvAt: if k > 0 { InvAt(t, k - 1); InvNext(t[k - 1], t[k]); }
*/
