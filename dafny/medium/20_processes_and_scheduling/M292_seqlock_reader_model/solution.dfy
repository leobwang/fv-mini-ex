// M292 | Seqlock readers never accept a torn snapshot | 12-18 min | optimistic read, version counter, inductive invariant, parity, stale snapshot, whole-slice extensionality, trace induction, forall statement, witness run, scheduling, Linux seqlock [R58]
// GOAL
//   A seqlock lets a reader copy shared data without taking a lock. One writer publishes versions
//   of K = 2 data words (words) and keeps a sequence counter (seqno) next to them. It adds 1
//   before it starts to write and 1 after the last word, so seqno is odd exactly while a write is
//   going on. The reader notes seqno (s1), copies the words one by one (got), and reads seqno
//   again: it accepts the copy only if seqno still equals s1 and s1 is even, else it retries.
//   This is the core of Linux's write_seqlock/write_sequnlock and read_seqbegin/read_seqretry. One
//   difference: Linux tests for even at the start (read_seqbegin waits while the counter is odd),
//   so read_seqretry only compares; here the reader may start at any time and tests both at the end.
//   St is the state. Shared: seqno, words. Writer: w (its program counter: idle or busy), wi
//   (how many words it has written), pend (the version it is writing). Reader: r (idle, busy or
//   done; done means the copy got was accepted), s1, got. Ghost, bookkeeping that the code does
//   not have: hist, the published versions, oldest first (the start value, then one per WEnd).
//   Next(s, s') says that one of six steps leads from s to s': WBegin, WWord, WEnd, RBegin,
//   RWord, RCheck. IsTrace(tr) says that tr is a run: tr[0] satisfies Init and every two
//   consecutive states are one Next step apart. Safety(s): an accepted copy is in hist, so it is
//   one whole published version, never a mix of two.
//   Unlike this topic's other medium problems there is no big lock around an operation: avoiding
//   it is what a seqlock is for. So each step reads or writes one shared variable, and the two
//   threads' steps interleave in any order (sequential consistency). WEnd also appends to the
//   ghost hist.
//   The inductive invariant Inv is given, with the two easy obligations already proved: InitInv
//   (Init gives Inv) and InvSafe (Inv gives Safety). Prove:
//   1. InvNext: every step keeps Inv.
//   2. Safe: every state of every run satisfies Safety.
//   3. TornRead: the even check matters. NextBad and IsTraceBad are Next and IsTrace with a
//      careless reader, RCheckBad, that accepts when seqno == s1 alone. Some careless run ends in
//      a state that is Torn: the accepted copy is neither a published version nor pend.
//   Not modeled: several writers and their lock, memory barriers and reordering, a counter that
//   wraps around. Nothing here says that a reader ever succeeds: a busy writer can make it retry
//   forever.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each of the three lemmas to prove (InvNext, Safe, TornRead) has a SKELETON: the order in which
//   those entries are used.

// BEGIN SPEC
// The number of data words.
const K: int := 2

// The writer's and the reader's program counters. RDone: the copy got was accepted.
datatype WPc = WIdle | WBusy
datatype RPc = RIdle | RBusy | RDone

// One state of the run: the shared counter and words, the writer's w, wi, pend, the reader's
// r, s1, got, and the ghost list of published versions.
datatype St = St(seqno: nat, words: seq<int>, w: WPc, wi: nat, pend: seq<int>,
                 r: RPc, s1: nat, got: seq<int>, ghost hist: seq<seq<int>>)

ghost predicate Init(s: St)
{
  && s.seqno == 0 && |s.words| == K && s.w == WIdle && s.r == RIdle && s.hist == [s.words]
}

// seqno becomes odd; the writer picks any K new words.
ghost predicate WBegin(s: St, s': St)
{
  && s.w == WIdle && |s'.pend| == K
  && s' == s.(seqno := s.seqno + 1, w := WBusy, wi := 0, pend := s'.pend)
}

// The writer stores one word.
ghost predicate WWord(s: St, s': St)
{
  && s.w == WBusy && s.wi < K && |s.words| == K && |s.pend| == K
  && s' == s.(words := s.words[s.wi := s.pend[s.wi]], wi := s.wi + 1)
}

// seqno becomes even again: pend is published.
ghost predicate WEnd(s: St, s': St)
{
  && s.w == WBusy && s.wi == K
  && s' == s.(seqno := s.seqno + 1, w := WIdle, hist := s.hist + [s.pend])
}

// The reader's first read of seqno.
ghost predicate RBegin(s: St, s': St)
{
  s.r != RBusy && s' == s.(r := RBusy, s1 := s.seqno, got := [])
}

// The reader copies one word.
ghost predicate RWord(s: St, s': St)
{
  && s.r == RBusy && |s.got| < K && |s.words| == K
  && s' == s.(got := s.got + [s.words[|s.got|]])
}

// The reader's second read of seqno: accept, or go back to idle for a retry.
ghost predicate RCheck(s: St, s': St)
{
  && s.r == RBusy && |s.got| == K
  && s' == s.(r := if s.seqno == s.s1 && s.s1 % 2 == 0 then RDone else RIdle)
}

ghost predicate Next(s: St, s': St)
{
  || WBegin(s, s') || WWord(s, s') || WEnd(s, s')
  || RBegin(s, s') || RWord(s, s') || RCheck(s, s')
}

// Every accepted read is a published version.
ghost predicate Safety(s: St)
{
  s.r == RDone ==> s.got in s.hist
}

ghost predicate IsTrace(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> Next(tr[i], tr[i + 1])
}

// The careless reader's check: it does not ask whether s1 is even.
ghost predicate RCheckBad(s: St, s': St)
{
  && s.r == RBusy && |s.got| == K
  && s' == s.(r := if s.seqno == s.s1 then RDone else RIdle)
}

ghost predicate NextBad(s: St, s': St)
{
  || WBegin(s, s') || WWord(s, s') || WEnd(s, s')
  || RBegin(s, s') || RWord(s, s') || RCheckBad(s, s')
}

ghost predicate IsTraceBad(tr: seq<St>)
{
  |tr| > 0 && Init(tr[0]) && forall i :: 0 <= i < |tr| - 1 ==> NextBad(tr[i], tr[i + 1])
}

// Accepted, but neither a published version nor the one being written.
ghost predicate Torn(s: St)
{
  s.r == RDone && s.got !in s.hist && s.got != s.pend
}

// The inductive invariant.
ghost predicate Inv(s: St)
{
  // 1. There are always K words.
  && |s.words| == K
  // 2. At least one version is published.
  && |s.hist| > 0
  // 3. Idle writer: the counter is even and the words are the newest published version.
  && (s.w == WIdle ==> s.seqno % 2 == 0 && s.words == s.hist[|s.hist| - 1])
  // 4. Busy writer: the counter is odd and the first wi words are already the new ones.
  && (s.w == WBusy ==>
        s.seqno % 2 == 1 && s.wi <= K && |s.pend| == K && s.words[..s.wi] == s.pend[..s.wi])
  // 5. Busy reader: the counter has not gone back since it was noted.
  && (s.r == RBusy ==> s.s1 <= s.seqno && |s.got| <= K)
  // 6. Busy reader whose check would still succeed: its copy agrees with the words so far.
  && (s.r == RBusy && s.s1 == s.seqno && s.s1 % 2 == 0 ==> s.got == s.words[..|s.got|])
  // 7. The safety property.
  && Safety(s)
}

lemma InitInv(s: St)
  requires Init(s)
  ensures Inv(s)
{}

lemma InvSafe(s: St)
  requires Inv(s)
  ensures Safety(s)
{}
// END SPEC

/* SKELETON · InvNext
  1. Read Inv first and say what each conjunct is for. Two questions to answer on paper. WWord
     changes a word that a busy reader may have copied: why does conjunct 6 survive it? WEnd
     makes the counter even again: why can it not become equal to an old s1 (conjunct 5)?     R3
  2. Find the step that Dafny cannot do alone: probe `assert Step(s, s') ==> Inv(s');` for each
     of the six steps. Five are known with no step of yours; one is not.                       R2
  3. Under an `if` for that step, chain the facts on paper: the check succeeded, so the counter
     is even; then the writer is ... (conjunct 4 rules one case out); then words is ...
     (conjunct 3); and got is a slice of words (conjunct 6) of length K. Dafny knows every link
     except the last: that this slice is all of words. State it.                           R1, R2
  Checkpoints (on the solution). The stub (empty body), or the `if` with nothing in it: 1 error,
  "a postcondition could not be proved on this return path", related locations InvNext's ensures,
  Inv's Safety line and Safety's `s.got in s.hist`. The one failing probe of step 2: "assertion
  might not hold", with the same last two locations. The assert without the `if` around it
  verifies too: the `if` only says where the fact is used.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma InvNext(s: St, s': St)
  requires Inv(s) && Next(s, s')
  ensures Inv(s')
// END SPEC
{
  if RCheck(s, s') {
    // WHY: an accepted s1 is even, so the writer is idle and words is the newest published
    // version. got is words[..K], and Dafny does not see by itself that this is all of words.
    assert s.words[..K] == s.words;
  }
}

/* SKELETON · Safe
  1. A helper lemma TraceInv(tr, k), declared above Safe outside the spec, with requires
     IsTrace(tr) && k < |tr| (k a nat) and ensures Inv(tr[k]). Induction on k:                R4
       k == 0: InitInv's fact, which Dafny sees by itself: no step.
       k > 0:  the recursive call gives Inv one state earlier; InvNext carries it over the last
               step. IsTrace gives the Next that InvNext requires.
  2. Safe's body: one forall statement over the indices of tr that calls TraceInv at each. From
     Inv to Safety there is no step (InvSafe's fact, which Dafny sees by itself).           R5, W1
  Checkpoints (on the solution). The stub (empty body), or no lemma call in the forall statement:
  1 error, "a postcondition could not be proved on this return path", related location Safe's
  ensures (the empty forall statement also gives "Warning: Could not find a trigger for this
  quantifier"). TraceInv without the recursive call: 5 errors, "a precondition for this call could
  not be proved", at the call of InvNext, related locations InvNext's requires and conjuncts of
  Inv. TraceInv without the call of InvNext: 1 error, "a postcondition could not be proved on this
  return path", related locations TraceInv's ensures, Inv's Safety line and Safety's body: the
  gap that InvNext closed.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

lemma TraceInv(tr: seq<St>, k: nat)
  requires IsTrace(tr) && k < |tr|
  ensures Inv(tr[k])
{
  if k > 0 {
    TraceInv(tr, k - 1);
    InvNext(tr[k - 1], tr[k]);
  }
}

// BEGIN SPEC
lemma Safe(tr: seq<St>)
  requires IsTrace(tr)
  ensures forall i :: 0 <= i < |tr| ==> Safety(tr[i])
// END SPEC
{
  forall i | 0 <= i < |tr| {
    TraceInv(tr, i);
  }
}

/* SKELETON · TornRead
  1. Plan the run on paper. When does the careless reader have to note seqno, so that the counter
     is the same at its check although the words are not one version? How many words must the
     writer have stored by then, and which values keep the copy different from both the old
     version and pend?                                                                         R6
  2. Write the states as St(...) literals, every field given, each one NextBad step after the one
     before: the first satisfies Init, the last has r == RDone. Seven states are enough.        R6
  3. Assert IsTraceBad at the sequence literal of the states: that is the witness of the `exists`.
     Dafny checks every link, and Torn at the last state, by itself.                           R6
  Checkpoints (on the solution). The stub (empty body), or the states without the assert: 1 error,
  "a postcondition could not be proved on this return path", related location the ensures. One of
  the five middle states left out, or a wrong seqno in one of them: 1 error, "assertion might not
  hold" at the assert, related location the forall of IsTraceBad. The first state left out: 3 errors
  at the assert, two of them pointing to Init. The last state left out, or a correct run whose last
  state is not Torn (old and new version equal, say): the assert passes and the postcondition
  error stays. A last state that is a wrong step and also not Torn (its got is pend, say): both
  errors.
  Try a checkpoint on a copy: tools/check-file <copy>
*/

// BEGIN SPEC
lemma TornRead()
  ensures exists tr: seq<St> :: IsTraceBad(tr) && Torn(tr[|tr| - 1])
// END SPEC
{
  var h := [[0, 0]];
  var s0 := St(0, [0, 0], WIdle, 0, [], RIdle, 0, [], h);
  var s1 := St(1, [0, 0], WBusy, 0, [1, 1], RIdle, 0, [], h);
  var s2 := St(1, [1, 0], WBusy, 1, [1, 1], RIdle, 0, [], h);
  // WHY: the reader starts in the middle of the write and notes the odd counter 1.
  var s3 := St(1, [1, 0], WBusy, 1, [1, 1], RBusy, 1, [], h);
  var s4 := St(1, [1, 0], WBusy, 1, [1, 1], RBusy, 1, [1], h);
  var s5 := St(1, [1, 0], WBusy, 1, [1, 1], RBusy, 1, [1, 0], h);
  // WHY: the counter is still 1, so the careless check accepts [1, 0]: new word 0, old word 1.
  var s6 := St(1, [1, 0], WBusy, 1, [1, 1], RDone, 1, [1, 0], h);
  assert IsTraceBad([s0, s1, s2, s3, s4, s5, s6]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the reader's check needs help in InvNext: an accepted copy must be in hist (R2). Safe is
    a trace induction plus a forall statement (R4, R5). TornRead is a run written out (R6): let
    the reader start and finish while the writer is between its two words.
H2. InvNext: seqno == s1 and even, so the writer is idle, words is the last entry of hist, and got
    is words[..K]. Say that this slice is words (R1). TraceInv: under `if k > 0`, first the
    recursive call at k - 1, then InvNext on the last two states (R4). TornRead: WBegin, WWord,
    RBegin, RWord, RWord, RCheckBad; the reader copies a new word 0 and an old word 1.
H3. InvNext:  assert s.words[..K] == s.words;
    TraceInv: the step from k - 1 to k is InvNext(tr[k - 1], tr[k]);
    TornRead: the last state is
    var s6 := St(1, [1, 0], WBusy, 1, [1, 1], RDone, 1, [1, 0], [[0, 0]]);
*/
