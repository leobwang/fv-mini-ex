// H125 | Reader-writer lock from FETCH_ADD and CAS | 60-120 min | ghost predicate Next, such-that on a step label, function-typed parameter, counting function, count-under-update lemma, {:induction false}, learner-written inductive invariant, token counting, induction over a trace, milestones, rdma, InfiniBand RC, FETCH_ADD, CMP_SWAP
// GOAL
//   N >= 1 clients share a reader-writer lock: one lock word in a server's memory that they
//   take and release with one-sided RDMA atomics. InfiniBand subset: RC (reliable connected)
//   transport only. A QP (queue pair: one end of a connection, with a send and a receive queue)
//   has the states RESET, INIT, RTR (ready to receive), RTS (ready to send) and ERR; SQD and
//   SQE (send queue drained, send queue error) are omitted. ModifyQP (the call that moves a QP
//   to a new state) has the edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS,
//   any->RESET and any->ERR; PostSend is legal only in RTS, PostRecv in INIT, RTR or RTS. Here
//   every client's QP is connected and stays in RTS, so posting is always legal and the QP
//   state is not modelled. Two verbs, both 8-byte atomics that return the word's original
//   value: FETCH_ADD(a) (FetchAdd(a): add a) and CMP_SWAP(e, w) (CmpSwap(e, w): write w if the
//   word equals e). Not modelled: posts in ERR being flushed, memory windows, zero-length
//   requests, and the 2^64 wrap (the word is an unbounded int). Channel: q is a client's QP, a
//   FIFO of the verbs it posted that the responder has not executed yet. RC retransmission
//   hides loss and duplication (no Drop, no Dup), and a QP's verbs execute in post order; verbs
//   of different QPs interleave arbitrarily, and each executes atomically with respect to every
//   other verb on the word. WBIT = 2^32 is the writer bit; the word is meant to hold WBIT for a
//   writer plus the number of readers. Each Client has a fixed role (Reader or Writer), a
//   program counter pc, its QP q, and resp, the original word of its last executed verb on its
//   way back (Some(v)), or None. Every verb is signalled and a client waits for its response. A
//   reader: Acquire posts FETCH_ADD(+1); if the response shows the writer bit (>= WBIT) it
//   posts FETCH_ADD(-1) and backs off (BackingOff, then Idle to retry), else it is Reading;
//   Release posts FETCH_ADD(-1) (Leaving, then Idle). A writer: Acquire posts
//   CMP_SWAP(0, WBIT); the response 0 means the swap happened (Writing), anything else sends it
//   back to Idle; Release posts FETCH_ADD(-WBIT) (Leaving, then Idle). Steps (Step, NextStep):
//   Acquire(c), Exec(c) (the oldest verb of client c's QP executes), Complete(c) (c consumes
//   its response), Release(c). Next(s, s'): some step leads from s to s'. IsTrace(t): t[0]
//   satisfies Init and every two neighbours are one Next step apart. Safe(s): the word is >= 0,
//   no two clients are Writing, and no client is Writing while another is Reading. Prove
//   TraceSafe: every state of every trace is Safe. Safe is not inductive: you design the
//   inductive invariant Inv (its body is the hole). The milestones are the two counting lemmas
//   about the given ghost function Count(xs, p) (how many elements of xs satisfy the predicate
//   p) and the obligations InitInv (Init ==> Inv), InvStep (Inv before a Next step ==> Inv
//   after it) and InvAt (Inv at every index of a trace). The counting milestones carry
//   {:induction false}: Dafny assumes no induction hypothesis for you, so you make the
//   recursive call yourself.
//
// GUIDE
//   Entries R1–R6, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const WBIT := 0x1_0000_0000

datatype Role = Reader | Writer
datatype PC = Idle | Trying | BackingOff | Reading | Writing | Leaving
datatype Verb = FetchAdd(add: int) | CmpSwap(cmp: int, swap: int)
datatype Option<T> = None | Some(v: T)

// one client: its fixed role, its program counter, its QP (verbs posted and not yet executed,
// oldest first) and the response on its way back (the word's original value)
datatype Client = Client(role: Role, pc: PC, q: seq<Verb>, resp: Option<int>)

// word: the lock word in the server's memory; cl[c]: client c
datatype State = State(word: int, cl: seq<Client>)

ghost predicate Init(s: State)
{
  && s.word == 0
  && |s.cl| >= 1
  && forall c :: 0 <= c < |s.cl| ==> s.cl[c].pc == Idle && s.cl[c].q == [] && s.cl[c].resp == None
}

datatype Step = Acquire(c: nat) | Exec(c: nat) | Complete(c: nat) | Release(c: nat)

ghost predicate NextStep(s: State, s': State, st: Step)
{
  && st.c < |s.cl|
  && var me := s.cl[st.c];
     match st
     // an idle client posts its acquire verb: FETCH_ADD(+1) for a reader, CMP_SWAP(0, WBIT)
     // for a writer
     case Acquire(c) =>
       && me.pc == Idle
       && s' == s.(cl := s.cl[c := me.(pc := Trying,
                                        q := me.q + [if me.role == Reader then FetchAdd(1) else CmpSwap(0, WBIT)])])
     // the responder executes the OLDEST verb of c's QP, atomically on the word; the original
     // word goes back to c
     case Exec(c) =>
       && |me.q| > 0
       && s' == State(match me.q[0]
                      case FetchAdd(a) => s.word + a
                      case CmpSwap(e, w) => if s.word == e then w else s.word,
                      s.cl[c := me.(q := me.q[1..], resp := Some(s.word))])
     // c consumes its response: a reader that saw the writer bit backs off with FETCH_ADD(-1),
     // otherwise it reads; a writer that saw 0 writes, otherwise it is idle again; a client
     // that was backing off or leaving is idle again
     case Complete(c) =>
       && me.resp.Some?
       && (me.pc == Trying || me.pc == BackingOff || me.pc == Leaving)
       && s' == s.(cl := s.cl[c :=
            if me.pc == Trying && me.role == Reader && me.resp.v >= WBIT
              then me.(pc := BackingOff, q := me.q + [FetchAdd(-1)], resp := None)
            else if me.pc == Trying && me.role == Reader
              then me.(pc := Reading, resp := None)
            else if me.pc == Trying && me.resp.v == 0
              then me.(pc := Writing, resp := None)
            else me.(pc := Idle, resp := None)])
     // a reader releases with FETCH_ADD(-1), a writer with FETCH_ADD(-WBIT)
     case Release(c) =>
       && (me.pc == Reading || me.pc == Writing)
       && s' == s.(cl := s.cl[c := me.(pc := Leaving,
                                        q := me.q + [if me.pc == Reading then FetchAdd(-1) else FetchAdd(-WBIT)])])
}

ghost predicate Next(s: State, s': State)
{
  exists st :: NextStep(s, s', st)
}

ghost predicate IsTrace(t: seq<State>)
{
  0 < |t| && Init(t[0]) && forall k :: 0 <= k < |t| - 1 ==> Next(t[k], t[k + 1])
}

ghost predicate Safe(s: State)
{
  && s.word >= 0
  && (forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && s.cl[c].pc == Writing && s.cl[d].pc == Writing ==> c == d)
  && (forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && s.cl[c].pc == Writing ==> s.cl[d].pc != Reading)
}
// END SPEC

// ---- given: how many elements of xs satisfy p (it peels off the LAST element) -------------
ghost function Count(xs: seq<Client>, p: Client -> bool): nat
{
  if |xs| == 0 then 0 else Count(xs[..|xs| - 1], p) + (if p(xs[|xs| - 1]) then 1 else 0)
}

/* SKELETON · Inv
  Inv is yours. The idea: count TOKENS. Each client holds at most one, of one kind, and the
  word is their weighted sum. Define, outside the spec, one ghost predicate on a single Client
  for each of these (pass them to Count by name, R3):
    - writer token: a writer whose CMP_SWAP has executed and found 0, until its FETCH_ADD(-WBIT)
      executes;
    - reader token: a reader whose FETCH_ADD(+1) has executed, until its FETCH_ADD(-1) (back-off
      or release) executes;
    - entered reader: a reader that is Reading, or whose FETCH_ADD(+1) response is on its way
      and shows no writer bit;
    - local shape: the client is in one of its possible local states (which q and resp go with
      each pc; which pcs each role can reach).
  Write one conjunct per line, with a comment naming its role, so that an error's related
  location points at the one that fails. The solution's roles (the formulas are yours; H3 gives
  them):
    1. every client has the local shape;
    2. the word is WBIT times the number of writer tokens plus the number of reader tokens
       (WBIT * … is multiplication by a literal: linear, R4);
    3. at most one client holds a writer token;
    4. no client holds a writer token while some reader has entered.
  Each role holds at Init (no tokens, word 0), so InitInv needs only the two counts (its step 1).
  Checkpoints, with every other body from the solution (layout as in the solution: Inv's four
  lines in this order, InvStep as its SKELETON). Without role 1: three errors, one in InvStep at
  `case _ =>` (related location role 2) and two in TraceSafe ("possible violation of
  postcondition of forall statement", related locations Safe's two foralls). Without role 2:
  two errors in InvStep at `case Exec(_) =>` (related locations roles 3 and 4) and one in
  TraceSafe (`s.word >= 0`). Without role 3, or without role 4: one error in TraceSafe, at the
  Safe forall that the role gives. The tempting role 4 "no writer token while some reader holds
  a reader token": one error in InvStep at `case Exec(_) =>`, related location role 4 (a reader's
  +1 may execute while the writer holds the lock). A reader token that forgets BackingOff: one
  error in InvStep at `case _ =>`, related location role 2. A writer token that forgets Leaving:
  one error at `case Exec(_) =>`, related location role 2.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// a writer whose CMP_SWAP took the lock, until its FETCH_ADD(-WBIT) executes
ghost predicate WTok(l: Client)
{
  l.role == Writer && (l.pc == Writing || (l.pc == Trying && l.resp == Some(0)) || (l.pc == Leaving && l.q != []))
}

// a reader whose FETCH_ADD(+1) executed, until its FETCH_ADD(-1) executes
ghost predicate RTok(l: Client)
{
  l.role == Reader && (l.pc == Reading || (l.pc == Trying && l.resp.Some?) || ((l.pc == BackingOff || l.pc == Leaving) && l.q != []))
}

// a reader that is reading, or whose +1 saw no writer bit
ghost predicate Entered(l: Client)
{
  l.role == Reader && (l.pc == Reading || (l.pc == Trying && l.resp.Some? && l.resp.v < WBIT))
}

function AcqVerb(r: Role): Verb { if r == Reader then FetchAdd(1) else CmpSwap(0, WBIT) }
function RelVerb(r: Role): Verb { if r == Reader then FetchAdd(-1) else FetchAdd(-WBIT) }

// the possible local states: which q and resp go with each pc, and which role each pc needs
ghost predicate ClientOk(l: Client)
{
  match l.pc
  case Idle => l.q == [] && l.resp == None
  case Trying => (l.q == [AcqVerb(l.role)] && l.resp == None) || (l.q == [] && l.resp.Some?)
  case BackingOff => l.role == Reader && ((l.q == [FetchAdd(-1)] && l.resp == None) || (l.q == [] && l.resp.Some?))
  case Reading => l.role == Reader && l.q == [] && l.resp == None
  case Writing => l.role == Writer && l.q == [] && l.resp == None
  case Leaving => (l.q == [RelVerb(l.role)] && l.resp == None) || (l.q == [] && l.resp.Some?)
}

ghost predicate Inv(s: State)
{
  // 1. every client has the local shape
  && (forall c :: 0 <= c < |s.cl| ==> ClientOk(s.cl[c]))
  // 2. the word is the weighted token count
  && s.word == WBIT * Count(s.cl, WTok) + Count(s.cl, RTok)
  // 3. at most one writer token
  && (forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && WTok(s.cl[c]) && WTok(s.cl[d]) ==> c == d)
  // 4. an entered reader excludes every writer token
  && (forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && Entered(s.cl[c]) ==> !WTok(s.cl[d]))
}

/* SKELETON · CountUpdate
  1. Induction on the length of xs, which Count peels from the end. If i < |xs| - 1, index i is
     still inside the prefix xs[..|xs| - 1]: call CountUpdate on the prefix (the induction
     hypothesis). If i == |xs| - 1 the update hits the last element: no call. The prefix of
     xs[i := v] is the updated prefix by itself (no extensionality step).                   R1
  Checkpoint. Without the call: one error, "a postcondition could not be proved on this return
  path", at the `if` line, related location the ensures.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} CountUpdate(xs: seq<Client>, i: int, v: Client, p: Client -> bool)
  requires 0 <= i < |xs|
  ensures Count(xs[i := v], p) == Count(xs, p) - (if p(xs[i]) then 1 else 0) + (if p(v) then 1 else 0)
{
  if i < |xs| - 1 {
    CountUpdate(xs[..|xs| - 1], i, v, p);
  }
}

/* SKELETON · CountZero
  1. The same induction: if xs is not empty, call CountZero on xs[..|xs| - 1]. Both directions
     of the <==> then follow from the last element.                                         R2
  Checkpoint. Without the call: one error, "a postcondition could not be proved on this return
  path", at the `if` line, related location the ensures.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} CountZero(xs: seq<Client>, p: Client -> bool)
  ensures Count(xs, p) == 0 <==> forall i :: 0 <= i < |xs| ==> !p(xs[i])
{
  if |xs| > 0 {
    CountZero(xs[..|xs| - 1], p);
  }
}

/* SKELETON · InitInv
  1. At Init no client holds a token, but Count does not unfold over a sequence of unknown
     length. CountZero, right to left, gives Count == 0: call it at s.cl with each token
     predicate.                                                                             R2, W2
  Checkpoint. Without either call: one error, "a postcondition could not be proved on this
  return path", related locations ensures Inv(s) and role 2.
*/

// MILESTONE (optional: change or delete)
lemma InitInv(s: State)
  requires Init(s)
  ensures Inv(s)
{
  // WHY: Count does not unfold over a sequence of unknown length; CountZero does it for us.
  CountZero(s.cl, WTok);
  CountZero(s.cl, RTok);
}

/* SKELETON · InvStep
  1. Next(s, s') is an exists over step labels. Name the step with :|. Every Step constructor
     has the field c (the acting client), so st.c needs no case split.                        R5
  2. Only the actor's Client changes, so each count moves by what the actor's token does: call
     CountUpdate at s.cl, st.c and the actor's new Client s'.cl[st.c], once per token
     predicate.                                                                          R1, R3, W1
  3. Only Exec changes the word. Split with `match st { case Exec(_) => … case _ => }`, and in
     the Exec case call CountZero at s.cl, once per token predicate: a CMP_SWAP that succeeds
     saw the word 0, which by role 2 means no token at all; a FETCH_ADD(+1) that saw no writer
     bit (word < WBIT) means no writer token (R4). CountZero, left to right, turns each count
     of 0 into a fact about every client, which roles 3 and 4 need.                       R2, R4, W1
  Nothing else: with a good Inv the verifier unfolds NextStep's cases by itself.
  Checkpoints, each on a copy of the solution laid out as above. Empty body: three errors, "a
  postcondition could not be proved on this return path" at InvStep's `{`, related location
  ensures Inv(s') and one of roles 2, 3, 4 each. Without one CountUpdate call: one error at
  `case _ =>`, related location role 2. Without both CountZero calls: two errors at
  `case Exec(_) =>`, related locations roles 3 and 4. Without only the reader-token CountZero:
  one error there, role 4.
*/

// MILESTONE (optional: change or delete)
lemma InvStep(s: State, s': State)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
{
  var st :| NextStep(s, s', st);
  CountUpdate(s.cl, st.c, s'.cl[st.c], WTok);
  CountUpdate(s.cl, st.c, s'.cl[st.c], RTok);
  match st {
    case Exec(_) =>
      // WHY: a word of 0 (or below WBIT) says a count is 0; roles 3 and 4 need it per client.
      CountZero(s.cl, WTok);
      CountZero(s.cl, RTok);
    case _ =>
  }
}

/* SKELETON · InvAt
  1. Induction on k with an if on k == 0. k == 0: InitInv at t[0]. k > 0: InvAt at k - 1 (the
     induction hypothesis), then InvStep at the pair (t[k - 1], t[k]), which IsTrace links by
     Next.                                                                                 R6, W2
  Checkpoints. Without the InitInv call: one error at the `if k == 0` line, related location
  role 2. Without the call at k - 1: "a precondition for this call could not be proved" at the
  InvStep call, once per Inv conjunct (four). Without the InvStep call: three errors at
  `} else {`, related locations roles 2, 3, 4.
*/

// MILESTONE (optional: change or delete)
lemma InvAt(t: seq<State>, k: int)
  requires IsTrace(t) && 0 <= k < |t|
  ensures Inv(t[k])
{
  if k == 0 {
    InitInv(t[0]);
  } else {
    InvAt(t, k - 1);
    InvStep(t[k - 1], t[k]);
  }
}

/* SKELETON · TraceSafe
  1. One forall statement over 0 <= k < |t| with ensures Safe(t[k]); in its body, InvAt at k.
     With the solution's Inv, Safe(t[k]) then follows by itself: roles 3 and 4 are Safe's two
     foralls in token form, and role 2 gives the word >= 0. (If yours does not, prove a lemma
     InvSafe: Inv(s) ensures Safe(s), and call it too.)                                         W3
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", related location the ensures. Without the InvAt call: three errors, "possible
  violation of postcondition of forall statement" at the forall statement's ensures line,
  related locations Safe's three conjuncts.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma TraceSafe(t: seq<State>)
  requires IsTrace(t)
  ensures forall k :: 0 <= k < |t| ==> Safe(t[k])
// END SPEC
{
  forall k | 0 <= k < |t|
    ensures Safe(t[k])
  {
    InvAt(t, k);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv: tokens (Inv SKELETON). A client holds a token exactly while its successful
    "+" verb has executed and its "-" verb has not: a reader's FETCH_ADD(+1) always succeeds, a
    writer's CMP_SWAP only when it found 0 (a failed one added nothing and sends no "-" verb).
    Then CountUpdate and CountZero are R1 and R2, InitInv is CountZero twice, InvStep is R5 + W1 (name the step, update both counts at the actor,
    CountZero in the Exec case), InvAt is R6/W2 and TraceSafe is W3.
H2. Writer token: Writing, or Trying with response Some(0), or Leaving with its FETCH_ADD(-WBIT)
    still queued. Reader token: Reading, or Trying with any response, or BackingOff or Leaving
    with its FETCH_ADD(-1) still queued. Entered reader: Reading, or Trying with a response
    below WBIT. Local shape: Idle has q == [] and no response; Trying, BackingOff and Leaving
    have either exactly their one verb queued and no response, or q == [] and a response;
    Reading and Writing have q == [] and no response. BackingOff and Reading belong to a
    Reader only, Writing to a Writer only: a Writer in BackingOff with FETCH_ADD(-1) queued
    holds no token, yet its Exec lowers the word.
H3. ghost predicate WTok(l: Client) { l.role == Writer && (l.pc == Writing
      || (l.pc == Trying && l.resp == Some(0)) || (l.pc == Leaving && l.q != [])) }
    ghost predicate RTok(l: Client) { l.role == Reader && (l.pc == Reading
      || (l.pc == Trying && l.resp.Some?) || ((l.pc == BackingOff || l.pc == Leaving) && l.q != [])) }
    ghost predicate Entered(l: Client) { l.role == Reader
      && (l.pc == Reading || (l.pc == Trying && l.resp.Some? && l.resp.v < WBIT)) }
    function AcqVerb(r: Role): Verb { if r == Reader then FetchAdd(1) else CmpSwap(0, WBIT) }
    function RelVerb(r: Role): Verb { if r == Reader then FetchAdd(-1) else FetchAdd(-WBIT) }
    ghost predicate ClientOk(l: Client) { match l.pc
      case Idle => l.q == [] && l.resp == None
      case Trying => (l.q == [AcqVerb(l.role)] && l.resp == None) || (l.q == [] && l.resp.Some?)
      case BackingOff => l.role == Reader
        && ((l.q == [FetchAdd(-1)] && l.resp == None) || (l.q == [] && l.resp.Some?))
      case Reading => l.role == Reader && l.q == [] && l.resp == None
      case Writing => l.role == Writer && l.q == [] && l.resp == None
      case Leaving => (l.q == [RelVerb(l.role)] && l.resp == None) || (l.q == [] && l.resp.Some?) }
    Inv roles 1-4, one conjunct each:
      forall c :: 0 <= c < |s.cl| ==> ClientOk(s.cl[c])
      s.word == WBIT * Count(s.cl, WTok) + Count(s.cl, RTok)
      forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && WTok(s.cl[c]) && WTok(s.cl[d]) ==> c == d
      forall c, d :: 0 <= c < |s.cl| && 0 <= d < |s.cl| && Entered(s.cl[c]) ==> !WTok(s.cl[d])
    InvStep: var st :| NextStep(s, s', st);
             CountUpdate(s.cl, st.c, s'.cl[st.c], WTok);  (and RTok)
             match st { case Exec(_) => CountZero(s.cl, WTok); CountZero(s.cl, RTok); case _ => }
*/
