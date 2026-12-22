// M202 | Look-aside cache with leases | 10-15 min | inductive invariant, set of messages, implication conjunct, exists witness, stepping-stone asserts, memory hierarchy
// GOAL
//   A look-aside cache sits BESIDE a database, not in front of it (memcache-style). A client that
//   misses reads the database itself, then asks the cache server to store what it read (a fill).
//   A write goes to the database and deletes the cached copy. The race: a fill can carry a value
//   read BEFORE a later write and install it AFTER that write's delete. Memcache's leases stop
//   it; here a lease is a version token. 16 addresses (Addr: an int a with 0 <= a < 16), one
//   word each, 3 clients (Client: an int c with 0 <= c < 3), no timing, no crashes. The state
//   Sys(db, ver, cache, net): db is the database and ver[a] the cache server's lease counter for
//   a (both hold every address: Full); cache is a partial map from Addr; net holds the messages
//   SetReq(c, a, v, tok) in flight.
//   Channel model: client-to-server messages form an unordered set<CMsg> (net), and each client
//   has at most one message of each kind in flight (Idle). Messages may be reordered, or never
//   taken (the client then stays busy), but are not duplicated: Fill removes its message. The
//   server sends no messages here.
//   Ops (Enabled says when each may run): Read(a) on a hit returns cache[a]; Write(a, v) sets
//   db[a], bumps ver[a] and deletes cache[a], in one step; Miss(c, a) on a miss: client c reads
//   db[a] and takes the token ver[a] in one step, and sends SetReq; Fill(m) takes m out of net
//   and installs m.v only if m.tok == ver[m.a]; Evict(a) drops a line. NextL is a step WITH
//   leases, NextNL the same step without them (Fill always installs); Out is what a step returns
//   (Some for Read and Miss). The atomic steps simplify: a real client must take the lease
//   BEFORE it reads the database (a token taken after the read can postdate a write, and the
//   race returns), and a real write leaves a short stale window between update and delete.
//   1. Write Inv(s), an inductive invariant, so that the frozen lemmas verify with their EMPTY
//      bodies: InitInv (empty cache, no messages), InvStep (every enabled NextL step keeps Inv)
//      and InvSafe (under Inv, every value a step returns equals the database's).
//   2. Prove NoLeaseIsStale: from every start state, some run of NextNL leaves the cache Stale (a
//      cached value differs from the database). RunsNL(s, ops): every op is enabled where it
//      runs; AfterNL(s, ops): the state at the end. You give the run.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and NoLeaseIsStale below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N: int := 16
const NC: int := 3
type Addr = a: int | 0 <= a < N
type Client = c: int | 0 <= c < NC

datatype Option<T> = None | Some(val: T)

ghost predicate Full(m: map<Addr, int>)
{
  forall a: Addr :: a in m
}

// The one message kind: client c asks the cache server to install value v at a, with token tok.
datatype CMsg = SetReq(c: Client, a: Addr, v: int, tok: int)

// db: the database (every address). ver: the cache server's lease counter per address (every
// address). cache: the cached addresses. net: the client-to-server messages in flight.
datatype Sys = Sys(db: map<Addr, int>, ver: map<Addr, int>, cache: map<Addr, int>, net: set<CMsg>)

datatype Op = Read(a: Addr) | Write(a: Addr, v: int) | Miss(c: Client, a: Addr) | Fill(m: CMsg)
            | Evict(a: Addr)

// Client c has no message in flight.
ghost predicate Idle(net: set<CMsg>, c: Client)
{
  forall m :: m in net ==> m.c != c
}

ghost predicate Enabled(s: Sys, op: Op)
{
  match op
  case Read(a) => a in s.cache
  case Write(_, _) => true
  case Miss(c, a) => a !in s.cache && Idle(s.net, c)
  case Fill(m) => m in s.net
  case Evict(a) => a in s.cache
}

// With leases: Write updates the database, deletes the cached copy and bumps the lease counter;
// Miss reads the database and sends a SetReq with the current token; Fill installs the value
// only if its token still equals the counter, and removes the message either way.
ghost function NextL(s: Sys, op: Op): (s': Sys)
  requires Full(s.db) && Full(s.ver) && Enabled(s, op)
  ensures Full(s'.db) && Full(s'.ver)
{
  match op
  case Read(_) => s
  case Write(a, v) => Sys(s.db[a := v], s.ver[a := s.ver[a] + 1], s.cache - {a}, s.net)
  case Miss(c, a) => s.(net := s.net + {SetReq(c, a, s.db[a], s.ver[a])})
  case Fill(m) =>
    if m.tok == s.ver[m.a] then s.(cache := s.cache[m.a := m.v], net := s.net - {m})
    else s.(net := s.net - {m})
  case Evict(a) => s.(cache := s.cache - {a})
}

// Without leases: the same, except that Fill installs the value whatever its token.
ghost function NextNL(s: Sys, op: Op): (s': Sys)
  requires Full(s.db) && Full(s.ver) && Enabled(s, op)
  ensures Full(s'.db) && Full(s'.ver)
{
  if op.Fill? then s.(cache := s.cache[op.m.a := op.m.v], net := s.net - {op.m})
  else NextL(s, op)
}

// What a step returns to its client (the same on both machines): a Read the cached value, a Miss
// the database value.
ghost function Out(s: Sys, op: Op): Option<int>
  requires Full(s.db) && Enabled(s, op)
{
  match op
  case Read(a) => Some(s.cache[a])
  case Miss(_, a) => Some(s.db[a])
  case _ => None
}

// A run of the machine without leases. RunsNL: every op is enabled where it runs. AfterNL: the
// state at the end.
ghost predicate RunsNL(s: Sys, ops: seq<Op>)
  requires Full(s.db) && Full(s.ver)
  decreases |ops|
{
  ops == [] || (Enabled(s, ops[0]) && RunsNL(NextNL(s, ops[0]), ops[1..]))
}

ghost function AfterNL(s: Sys, ops: seq<Op>): (s': Sys)
  requires Full(s.db) && Full(s.ver) && RunsNL(s, ops)
  ensures Full(s'.db) && Full(s'.ver)
  decreases |ops|
{
  if ops == [] then s else AfterNL(NextNL(s, ops[0]), ops[1..])
}

// Some cached value differs from the database.
ghost predicate Stale(s: Sys)
  requires Full(s.db)
{
  exists a :: a in s.cache && s.cache[a] != s.db[a]
}
// END SPEC

/* SKELETON · Inv
  Inv is a list of conjuncts, && one per line: three lines. Its requires makes s.db[a] and
  s.ver[a] safe for every a: Addr. The frozen lemmas have empty bodies: they verify only if Inv
  says enough, and the error's related location tells you which line a step broke.
  1. Every cached value equals the database's: a forall over the cached addresses. InvSafe needs
     it (a Read returns the cached value). No type on the binder: the guard a in s.cache makes
     the lookups safe.                                                                         R1
  2. A Fill copies a message's value into the cache, so line 1 needs a promise about the
     messages: a forall over m in s.net, an implication whose guard is "m's token is the current
     counter for m.a" (R2). Not every message carries the current value: a Write changes db[a]
     while an older SetReq for a is still in flight. m.a is an Addr, so no type is needed.  R1, R2
  3. One more line, found from the failing step. Ask what Write does to ver[a], and which
     messages for a could then look current to a later Fill. (W1 shows the bound's other form,
     and when each fits.)                                                                  R3, W1
  Checkpoints. Inv = true (the stub): in this part one error, "a postcondition could not be
  proved on this return path" at InvSafe's ensures. Step 1 only: one error, the same message at
  InvStep's ensures Inv(NextL(s, op)) (related location: your step 1 line). Steps 1–2 only: the
  same error, related location your step 2 line. Step 2 without its guard (every message
  carries the current value): the same error, related location that line. Steps 2–3 without
  step 1: InvSafe's error again.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Inv(s: Sys)
  requires Full(s.db) && Full(s.ver)
// END SPEC
{
  && (forall a :: a in s.cache ==> s.cache[a] == s.db[a])
  // WHY: a Fill whose token is current installs a current value; older messages promise nothing.
  && (forall m :: m in s.net && m.tok == s.ver[m.a] ==> m.v == s.db[m.a])
  // WHY: tokens never run ahead of the counter, so after a Write's bump no old message is current.
  && (forall m :: m in s.net ==> m.tok <= s.ver[m.a])
}

// BEGIN SPEC
lemma InitInv(db: map<Addr, int>, ver: map<Addr, int>)
  requires Full(db) && Full(ver)
  ensures Inv(Sys(db, ver, map[], {}))
{
}

lemma InvStep(s: Sys, op: Op)
  requires Full(s.db) && Full(s.ver) && Inv(s) && Enabled(s, op)
  ensures Inv(NextL(s, op))
{
}

lemma InvSafe(s: Sys, op: Op)
  requires Full(s.db) && Full(s.ver) && Inv(s) && Enabled(s, op)
  ensures Out(s, op).Some? ==> Out(s, op).val == s.db[op.a]
{
}
// END SPEC

/* SKELETON · NoLeaseIsStale
  1. The run, the race in GOAL on one address: a miss by some client, then a write of a value
     that DIFFERS from db[a] (the start state is arbitrary, so write db[a] + 1), then the fill
     of the miss's message, written out with the start state's values as SetReq(c, a, db[a],
     ver[a]). Name it: var ops := [ …, …, … ];                                                R4
  2. Name the states: s0 the start state Sys(db, ver, map[], {}), then s1, s2, s3, each the
     NextNL step of the one before at ops[0], ops[1], ops[2].                                 R5
  3. Stepping stones from the end of the run back to its start: RunsNL at each suffix (s2 with
     ops[2..], s1 with ops[1..], s0 with ops), then AfterNL at each suffix, equal to s3. Some of
     the six turn out redundant; together they always verify.                              R5, W2
  4. Nothing more: the exists follows, with ops in the proof as its witness, and the verifier
     finds the stale address in s3 by itself.                                                 R4
  Checkpoints. The empty body (the stub): one error, "a postcondition could not be proved on
  this return path" at the ensures. Steps 1–2 only: the same error. Step 3 with only its last
  RunsNL and its last AfterNL assert: two errors, "assertion might not hold" on both (the first
  with related location RunsNL's body). Step 3 without the AfterNL asserts: the postcondition
  error. Write(0, db[0]) (the same value) in step 1: the postcondition error again, while every
  assert verifies: the run is legal but leaves nothing stale.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma NoLeaseIsStale(db: map<Addr, int>, ver: map<Addr, int>)
  requires Full(db) && Full(ver)
  ensures exists ops :: RunsNL(Sys(db, ver, map[], {}), ops)
                      && Stale(AfterNL(Sys(db, ver, map[], {}), ops))
// END SPEC
{
  // The race: client 0 reads db[0], a write changes it, then client 0's fill lands.
  var ops := [Miss(0, 0), Write(0, db[0] + 1), Fill(SetReq(0, 0, db[0], ver[0]))];
  var s0 := Sys(db, ver, map[], {});
  var s1 := NextNL(s0, ops[0]);
  var s2 := NextNL(s1, ops[1]);
  var s3 := NextNL(s2, ops[2]);
  // WHY: the verifier unfolds RunsNL and AfterNL only a level or two from a goal; work backwards.
  assert RunsNL(s2, ops[2..]);
  assert RunsNL(s1, ops[1..]);
  assert RunsNL(s0, ops);
  assert AfterNL(s2, ops[2..]) == s3;
  assert AfterNL(s1, ops[1..]) == s3;
  assert AfterNL(s0, ops) == s3;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv follows the failing step: InvSafe asks for line 1 (R1); a Fill copies a message's value
    into the cache, so add what a message with a current token promises (R2); a Write bumps the
    counter, so add what keeps that promise: a bound, as in R3 (W1 has the other form).
    NoLeaseIsStale is W2: a written run as the witness (R4), with stepping stones from its end (R5).
H2. A token is never ahead of its counter: Miss copies ver[a] into the message, and ver[a] only
    grows. So after a Write no message for a has the new counter as its token. The run is the
    race on address 0 by client 0: a miss, a write of db[0] + 1, then the fill of the message the
    miss sent, written with the start state's values.
H3. Inv: && (forall a :: a in s.cache ==> s.cache[a] == s.db[a])
         && (forall m :: m in s.net && m.tok == s.ver[m.a] ==> m.v == s.db[m.a])
         && (forall m :: m in s.net ==> m.tok <= s.ver[m.a])
    NoLeaseIsStale:
         var ops := [Miss(0, 0), Write(0, db[0] + 1), Fill(SetReq(0, 0, db[0], ver[0]))];
    then the states s0..s3 and the six stepping stones of its SKELETON's step 3.
*/
