// H064 | Bisimulation is finer than trace equivalence | 60-120 min | greatest predicate, bisimulation, greatest lemma, witness function, let-such-that, forall statement, coinduction up to a relation, induction on traces, isolate_assertions, abstract module, refines
// GOAL
//   A labelled transition system (LTS) has states St, actions Act and a step relation:
//   Step(p, a, q) says that state p can do action a and become state q. Abstract module LTS
//   states this generically. Two states are bisimilar, Bisim(p, q), when every a-step of either
//   one is matched by an a-step of the other into a pair that is bisimilar again: a greatest
//   predicate, so the matching goes on forever. A trace is a finite seq of actions, and
//   CanDo(p, w) says p can perform the trace w. In LTS prove Trans (bisimilarity is transitive)
//   and Sound (a state bisimilar to p can perform every trace p can). Module Vending refines LTS
//   with three drink machines over the actions Coin, Tea and Coffee, each back at its start after
//   a drink. P0 takes a coin, then offers tea and coffee. Q0 decides, as it takes the coin,
//   which one drink it will offer. R0 is P0 with two copies of its after-coin state. Prove PR (P0
//   and R0 are bisimilar), TraceEq (P0 and Q0 have the same traces) and NotBisim (yet P0 and Q0
//   are not bisimilar). Module AnyLTS refines LTS and fills in nothing, so the proofs of Trans
//   and Sound (and of every lemma or function they use) must be written in LTS itself, for every
//   LTS: one given only in Vending is reported in AnyLTS as a bodyless ensures. Trans and Sound
//   carry {:induction false}, so Dafny does not try the (co)induction by itself, and
//   {:isolate_assertions}, which checks each assertion on its own: without it these proofs run
//   out of resource. A :| statement in a lemma of LTS crashes Dafny 4.11 once Vending refines
//   LTS, so LTS's lemmas take witnesses from ghost functions.
//
// GUIDE
//   Entries R1–R7, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are
//   used. The MILESTONEs are one decomposition; change or delete them.

// BEGIN SPEC
abstract module LTS {
  type St(!new)
  type Act(!new)

  ghost predicate Step(p: St, a: Act, q: St)

  greatest predicate Bisim(p: St, q: St)
  {
    && (forall a, p' :: Step(p, a, p') ==> exists q' :: Step(q, a, q') && Bisim(p', q'))
    && (forall a, q' :: Step(q, a, q') ==> exists p' :: Step(p, a, p') && Bisim(p', q'))
  }

  ghost predicate CanDo(p: St, w: seq<Act>)
    decreases |w|
  {
    |w| == 0 || exists p' :: Step(p, w[0], p') && CanDo(p', w[1..])
  }
// END SPEC

  // MILESTONE (optional: change or delete)
  // The q-side answer to a step of p: an a-step of q into a bisimilar pair.
  ghost function MatchR(p: St, q: St, a: Act, p': St): (q': St)
    requires Bisim(p, q) && Step(p, a, p')
    ensures Step(q, a, q') && Bisim(p', q')
  {
    var q' :| Step(q, a, q') && Bisim(p', q'); q'
  }

  // MILESTONE (optional: change or delete)
  // The p-side answer to a step of q.
  ghost function MatchL(p: St, q: St, a: Act, q': St): (p': St)
    requires Bisim(p, q) && Step(q, a, q')
    ensures Step(p, a, p') && Bisim(p', q')
  {
    var p' :| Step(p, a, p') && Bisim(p', q'); p'
  }

/* SKELETON · Trans
  The milestones MatchR and MatchL above are the witness functions; write their bodies first.
  1. Each is a ghost function whose body is a let-such-that, var x :| P(x); x. Its requires
     is what makes the exists true: one unfolding of the known Bisim(p, q).                  R1, R2
  2. The goal Bisim(p, r) has two conjuncts, one per direction. Prove each with a forall
     statement over the steps of one side: forall a, p' | Step(p, a, p') ensures …, with the
     ensures copied from that conjunct of Bisim's body at (p, r).                          R3, W2
  3. In the p-to-r forall: walk the step across q. MatchR at (p, q) gives q's answer q',
     MatchR at (q, r) gives r's answer r' to q'. Then one co-call Trans(p', q', r') (a co-call
     is the greatest lemma calling itself; it gives Bisim(p', r') one unfolding below the goal,
     which is what the goal's unfolded body asks for). Its requires are the two Bisim facts the
     witnesses carry.                                                                         R4
  4. The r-to-p forall is the mirror: MatchL at (q, r), then MatchL at (p, q), then the co-call.
     No :| in this body (it crashes Dafny once Vending refines LTS).                          W2
  Checkpoints. MatchR with its stub body: three errors in MatchR, "a postcondition could not be
  proved on this return path": one at Step(q, a, q'), and one per conjunct of Bisim's body
  (related location "this proposition could not be proved" at each forall line). MatchL with
  its stub body: one such error. An empty Trans body: two errors, "Verification out of
  resource", at ensures Bisim(p, r), not postcondition errors (W2 shows why). Either forall
  statement missing: one such error. A forall without its co-call: one, at that forall's
  ensures.
*/

// BEGIN SPEC
  greatest lemma {:induction false} {:isolate_assertions} Trans(p: St, q: St, r: St)
    requires Bisim(p, q) && Bisim(q, r)
    ensures Bisim(p, r)
// END SPEC
  {
    forall a, p' | Step(p, a, p')
      ensures exists r' :: Step(r, a, r') && Bisim(p', r')
    {
      var q' := MatchR(p, q, a, p');
      var r' := MatchR(q, r, a, q');
      Trans(p', q', r');
    }
    forall a, r' | Step(r, a, r')
      ensures exists p' :: Step(p, a, p') && Bisim(p', r')
    {
      var q' := MatchL(q, r, a, r');
      var p' := MatchL(p, q, a, q');
      Trans(p', q', r');
    }
  }

  // MILESTONE (optional: change or delete)
  // The first state of a run of p along w.
  ghost function After(p: St, w: seq<Act>): (p': St)
    requires |w| > 0 && CanDo(p, w)
    ensures Step(p, w[0], p') && CanDo(p', w[1..])
  {
    var p' :| Step(p, w[0], p') && CanDo(p', w[1..]); p'
  }

/* SKELETON · Sound
  1. After is a witness function like MatchR: its requires makes CanDo's exists true.          R2
  2. Induction on the trace (decreases |w| is given). For an empty w there is nothing to do.
     Otherwise p's first step p' comes from After, q's answer q' to it from MatchR, and one
     recursive call Sound(p', q', w[1..]) gives CanDo(q', w[1..]). CanDo(q, w) then follows
     by itself, with q' as the witness of its exists.                                         R5
  Checkpoints. After with its stub body: two errors, "a postcondition could not be proved on
  this return path", one per side of its ensures &&. An empty Sound body, or the recursive call
  missing: one error, "Verification out of resource", at ensures CanDo(q, w).
*/

// BEGIN SPEC
  lemma {:induction false} {:isolate_assertions} Sound(p: St, q: St, w: seq<Act>)
    requires Bisim(p, q) && CanDo(p, w)
    ensures CanDo(q, w)
    decreases |w|
// END SPEC
  {
    if |w| > 0 {
      var p' := After(p, w);
      var q' := MatchR(p, q, w[0], p');
      Sound(p', q', w[1..]);
    }
  }

// BEGIN SPEC
}

// AnyLTS fills in nothing: St, Act and Step stay unknown, so it is "every LTS". A lemma or
// function of LTS that has no body in LTS itself is reported here, even if Vending gives one.
// {:compile false} leaves this module out of a compiled program: it has no types to run on.
module {:compile false} AnyLTS refines LTS {
}

module Vending refines LTS {
  datatype Act = Coin | Tea | Coffee
  datatype St = P0 | P1 | Q0 | Q1 | Q2 | R0 | R1 | R1x

  ghost predicate Step(p: St, a: Act, q: St)
  {
    match p
    case P0 => a == Coin && q == P1
    case P1 => (a == Tea || a == Coffee) && q == P0
    case Q0 => a == Coin && (q == Q1 || q == Q2)
    case Q1 => a == Tea && q == Q0
    case Q2 => a == Coffee && q == Q0
    case R0 => a == Coin && (q == R1 || q == R1x)
    case R1 => (a == Tea || a == Coffee) && q == R0
    case R1x => (a == Tea || a == Coffee) && q == R0
  }
// END SPEC

  // MILESTONE (optional: change or delete; RBisim uses Rel)
  // Rel: the pairs (P-state, R-state) that should be bisimilar. RBisim: every pair in Rel is.
  ghost predicate Rel(p: St, r: St)
  {
    || (p == P0 && r == R0)
    || (p == P1 && (r == R1 || r == R1x))
  }

  greatest lemma {:induction false} RBisim(p: St, r: St)
    requires Rel(p, r)
    ensures Bisim(p, r)
  {
    if p == P0 {
      RBisim(P1, R1);
      RBisim(P1, R1x);
    } else {
      RBisim(P0, R0);
    }
  }

/* SKELETON · PR
  The milestones Rel and RBisim above are the proof; PR is one call of RBisim.
  1. Rel lists the pairs the matching game visits from (P0, R0): (P0, R0) itself, and the
     pairs its coin steps lead to. The R side has two after-coin states, so Rel has a pair for
     each. No other pairs.                                                                     R6
  2. RBisim's body: split on the pair, and make one co-call at every successor pair the
     unfolded goal mentions. The verifier enumerates the steps of these concrete states by
     itself and finds the witnesses among the co-calls' pairs.                                 R6
  3. PR: RBisim at (P0, R0).                                                                    R6
  Checkpoints. The stub (Rel false, both bodies empty): two errors in PR (any others belong to
  the other holes), "a postcondition could not be proved on this return path", one per conjunct of
  Bisim's body (related location "this proposition could not be proved" at each forall line). With
  Rel written and RBisim still empty: the same two errors in RBisim. Without the co-call at (P1,
  R1x): one error, at the second conjunct (R0's coin step to R1x has no partner). Without the
  co-call at (P1, R1), or without the one back at (P0, R0): two errors, one per conjunct. A Rel
  without the pair (P1, R1x): "a precondition for this call could not be proved" at that co-call,
  related location in Rel's body.
*/

// BEGIN SPEC
  lemma PR()
    ensures Bisim(P0, R0)
// END SPEC
  {
    RBisim(P0, R0);
  }

/* SKELETON · NotBisim
  1. Prove !Bisim(P0, Q0) by assuming it: if Bisim(P0, Q0) { … } must end in a contradiction.  R7
  2. Pick the step that Q0 takes and P0 can only match badly: Q0's coin step to Q1 (Q1 offers
     only tea). P0's only coin step goes to P1, so Bisim(P1, Q1) follows. Now P1's coffee step
     has no partner in Q1. Each fact is reached by mentioning a step term: an assert of a Step
     fact at concrete states, or a MatchL / MatchR call.                                         R7
  Checkpoints. The empty body: one error, "a postcondition could not be proved on this return
  path", at the lemma's {. An if that mentions only one of the two steps: the same error, at the
  if. Starting from P0's coin step instead (MatchR(P0, Q0, Coin, P1), then P1's coffee step):
  the same error, because Q0's answer could be Q2. MatchR(P1, Q1, Coffee, P0) with nothing
  before it: two errors, "function precondition could not be proved", at that call (Bisim(P1,
  Q1) is not known yet).
*/

// BEGIN SPEC
  lemma NotBisim()
    ensures !Bisim(P0, Q0)
// END SPEC
  {
    if Bisim(P0, Q0) {
      var p' := MatchL(P0, Q0, Coin, Q1);   // WHY: P0's only coin step, so p' == P1
      var q' := MatchR(p', Q1, Coffee, P0);  // its ensures Step(Q1, Coffee, q') is false
    }
  }

  // MILESTONE (optional: change or delete)
  // The statement about P0 and Q0 alone is not an induction hypothesis that works: add a second
  // ensures (W1).
  lemma {:induction false} TraceAux(w: seq<Act>)
    ensures CanDo(P0, w) <==> CanDo(Q0, w)
    ensures CanDo(P1, w) <==> CanDo(Q1, w) || CanDo(Q2, w)
    decreases |w|
  {
    if |w| > 0 {
      TraceAux(w[1..]);
    }
  }

/* SKELETON · TraceEq
  1. TraceAux's statement about P0 and Q0 alone is not an induction hypothesis that works:
     after a coin, P0 is at P1 and Q0 at Q1 or at Q2, and the recursive call knows nothing about
     those states. Add a second ensures that relates the traces of P1 to those of the Q-states
     it may face, so that TraceAux states both at once.                                    W1
  2. TraceAux: for a non-empty w, one recursive call at w[1..]. The verifier unfolds CanDo of
     these concrete states one step by itself.                                             W1
  3. TraceEq: one call of TraceAux.                                                         W1
  Checkpoints. TraceAux as given (the statement about P0 alone), with or without the recursive
  call: one error, "a postcondition could not be proved on this return path", at the first
  ensures (also without {:induction false}). Both ensures with an empty body, or without the
  recursive call: two such errors, one per ensures. A second ensures that compares P1 with Q1
  alone: the same two errors. TraceEq empty: one such error.
*/

// BEGIN SPEC
  lemma TraceEq(w: seq<Act>)
    ensures CanDo(P0, w) <==> CanDo(Q0, w)
// END SPEC
  {
    TraceAux(w);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Generic lemmas in LTS: every exists you need to name comes from a witness function (R2),
    and every Bisim of a successor pair from a co-call or induction call at the named witnesses
    (R4, R5). Vending: PR is coinduction up to a relation (R6), NotBisim a contradiction from
    two step facts (R7), TraceEq an induction whose statement covers P1 too (W1).
H2. MatchR's body is var q' :| Step(q, a, q') && Bisim(p', q'); q' (After's likewise). Trans is
    W2's two forall statements with two witnesses each, chained across q. Sound: After, then
    MatchR, then the recursive call. Rel: (P0, R0), (P1, R1), (P1, R1x). NotBisim: Q0's coin
    step to Q1, then P1's coffee step. TraceAux's second ensures is about P1 against Q1 and Q2
    together.
H3. Trans, first half:
      forall a, p' | Step(p, a, p') ensures exists r' :: Step(r, a, r') && Bisim(p', r')
      { var q' := MatchR(p, q, a, p'); var r' := MatchR(q, r, a, q'); Trans(p', q', r'); }
    Sound: if |w| > 0 { var p' := After(p, w); var q' := MatchR(p, q, w[0], p'); Sound(p', q', w[1..]); }
    RBisim: if p == P0 { RBisim(P1, R1); RBisim(P1, R1x); } else { RBisim(P0, R0); }
    NotBisim: if Bisim(P0, Q0) { assert Step(Q0, Coin, Q1); assert Step(P1, Coffee, P0); }
    TraceAux: ensures CanDo(P1, w) <==> CanDo(Q1, w) || CanDo(Q2, w), then
      if |w| > 0 { TraceAux(w[1..]); }
*/
