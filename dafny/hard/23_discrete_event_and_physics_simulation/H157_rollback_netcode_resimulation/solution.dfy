// H157 | Rollback netcode: re-simulating after a misprediction reproduces the authoritative state | 60-120 min | state machine, invariant design, front-recursive fold over two input logs, ring buffer indexed by frame % 8, recursive re-simulation, frame condition, extensionality, behavior induction, milestones [R67]
// GOAL
//   Rollback netcode, as in GGPO-style fighting games, seen from one player's machine (a Peer). The
//   game is deterministic: step(s, l, r) gives the next state from the state s, the local player's
//   input l and the remote player's input r (states and inputs are ints). Sim(step, s, ls, rs)
//   applies step to the inputs in order. The remote input arrives late, so the peer does not wait:
//   it predicts it, and repairs the past when the prediction was wrong.
//   "Frame n" is the state after n inputs, so frame 0 is the start state s0. "Step n" is the call
//   of step that uses the inputs number n (counted from 0): it leads from frame n to frame n + 1.
//   A Peer has done f steps (0 .. f - 1), of which the first c are confirmed: their true remote
//   inputs R have arrived. L holds the local inputs of all f steps, P the predicted remote inputs
//   it used for the unconfirmed steps c .. f - 1, and cur is its current state, its frame f. The
//   ring keeps the last 8 snapshots (saved states): frame n is saved in slot n % 8, over the
//   snapshot of frame n - 8.
//   Advance(li): do step f with the local input li and the prediction Pred(R) (the last confirmed
//   remote input, or 0), and save the result, frame f + 1. Enabled while f - c < MAXPRED = 7.
//   Confirm(ri): the true remote input ri of step c arrives (in order, none lost); needs c < f.
//   Prediction right: only c, R and P change. Prediction wrong (a misprediction): roll back, that
//   is, restore the snapshot of frame c, and let Resim redo the steps c .. f - 1 with ri and new
//   predictions. It saves the frames c + 1 .. f again; frame c itself is not written.
//   Safety: the snapshot of frame c equals the authoritative state, the one a simulation with the
//   true inputs gives, and when nothing is unconfirmed (c == f) so does cur. In between, cur rests
//   on guesses. IsBehavior(step, s0, b): the run b starts in Init and each state follows from the
//   one before by Next (an enabled Advance or Confirm, with any input). Prove for every run:
//   RollbackSafe: every state is safe.
//   PredictedRight: when every prediction in P is right, cur equals the authoritative state, also
//   while steps are unconfirmed. (While one is wrong, cur need not be the authoritative state.)
//   Safety alone is not inductive: you design the invariant Inv (outside the frozen spec; the
//   stub's `true` is a placeholder).
//
// GUIDE
//   Entries R1–R7, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each frozen lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type State = int
type Input = int

// The ring holds RING snapshots; at most MAXPRED steps may be unconfirmed.
const RING: int := 8
const MAXPRED: int := 7

// Frame n, the state after n inputs, is saved in slot Slot(n) of the ring.
function Slot(n: nat): nat { n % RING }

// The state after the paired inputs (ls[0], rs[0]), (ls[1], rs[1]), …, starting from s.
function Sim(step: (State, Input, Input) -> State, s: State, ls: seq<Input>, rs: seq<Input>): State
  requires |ls| == |rs|
  decreases |ls|
{
  if ls == [] then s else Sim(step, step(s, ls[0], rs[0]), ls[1..], rs[1..])
}

// The predicted remote input: repeat the last confirmed one, or 0 if there is none.
function Pred(R: seq<Input>): Input
{
  if R == [] then 0 else R[|R| - 1]
}

// f: steps done; c: steps confirmed; L: local inputs of steps 0 .. f-1; R: true remote inputs of
// steps 0 .. c-1; P: predicted remote inputs used for steps c .. f-1. Step n leads from frame n to
// frame n+1, so cur is frame f.
datatype Peer = Peer(f: nat, c: nat, L: seq<Input>, R: seq<Input>, P: seq<Input>,
                     ring: seq<State>, cur: State)

predicate WF(p: Peer)
{
  p.c <= p.f && |p.L| == p.f && |p.R| == p.c && |p.P| == p.f - p.c && |p.ring| == RING
}

// Re-simulate from s, which is frame k, over the inputs ls and rs: every new state, from frame k+1
// on, is saved in its slot. Returns the new ring and the last state.
function Resim(step: (State, Input, Input) -> State, ring: seq<State>, k: nat, s: State,
               ls: seq<Input>, rs: seq<Input>): (res: (seq<State>, State))
  requires |ring| == RING && |ls| == |rs|
  ensures |res.0| == RING
  decreases |ls|
{
  if ls == [] then (ring, s)
  else
    var s' := step(s, ls[0], rs[0]);
    Resim(step, ring[Slot(k + 1) := s'], k + 1, s', ls[1..], rs[1..])
}

datatype Action = Advance(li: Input) | Confirm(ri: Input)

predicate Enabled(p: Peer, a: Action)
{
  && WF(p)
  && match a
     case Advance(_) => p.f - p.c < MAXPRED
     case Confirm(_) => p.c < p.f
}

// Do step f with the local input li and a predicted remote input, and save the result, frame f+1.
function DoAdvance(step: (State, Input, Input) -> State, p: Peer, li: Input): Peer
  requires Enabled(p, Advance(li))
{
  var s := step(p.cur, li, Pred(p.R));
  Peer(p.f + 1, p.c, p.L + [li], p.R, p.P + [Pred(p.R)], p.ring[Slot(p.f + 1) := s], s)
}

// The true remote input ri of step c arrives. Prediction right: nothing to redo. Wrong: restore the
// snapshot of frame c, then redo steps c .. f-1 with ri and new predictions, which saves the frames
// c+1 .. f again.
function DoConfirm(step: (State, Input, Input) -> State, p: Peer, ri: Input): Peer
  requires Enabled(p, Confirm(ri))
{
  var R := p.R + [ri];
  if ri == p.P[0] then
    p.(c := p.c + 1, R := R, P := p.P[1..])
  else
    var P := seq(|p.P| - 1, _ => Pred(R));
    var (ring, cur) := Resim(step, p.ring, p.c, p.ring[Slot(p.c)], p.L[p.c..], [ri] + P);
    Peer(p.f, p.c + 1, p.L, R, P, ring, cur)
}

ghost predicate Init(s0: State, p: Peer)
{
  WF(p) && p.f == 0 && p.cur == s0 && p.ring[Slot(0)] == s0
}

ghost predicate NextStep(step: (State, Input, Input) -> State, p: Peer, p': Peer, a: Action)
{
  && Enabled(p, a)
  && p' == match a
           case Advance(li) => DoAdvance(step, p, li)
           case Confirm(ri) => DoConfirm(step, p, ri)
}

ghost predicate Next(step: (State, Input, Input) -> State, p: Peer, p': Peer)
{
  exists a: Action :: NextStep(step, p, p', a)
}

ghost predicate Safety(step: (State, Input, Input) -> State, s0: State, p: Peer)
{
  && WF(p)
  && p.ring[Slot(p.c)] == Sim(step, s0, p.L[..p.c], p.R)
  && (p.c == p.f ==> p.cur == Sim(step, s0, p.L, p.R))
}

ghost predicate IsBehavior(step: (State, Input, Input) -> State, s0: State, b: seq<Peer>)
{
  && |b| >= 1
  && Init(s0, b[0])
  && (forall k :: 0 <= k < |b| - 1 ==> Next(step, b[k], b[k + 1]))
}
// END SPEC

/* SKELETON · RollbackSafe
  The proof is in the milestones below RollbackSafe. Prove them in this order.
  1. SimAppend: Sim over two pieces glued together is Sim over the first, then Sim over the second
     from where the first stopped. Cases on the first piece: empty (say what the glued lists are),
     or unfold one step off the front of both lists and use the lemma for the rest.        R1, W1
  2. ResimOK: what Resim leaves behind when it starts from frame k. The new snapshots are right,
     the slots of the other frames keep their content, the last state is right. Read why the
     second half is in the statement before you prove the first.                                R5
     Case ls != []: call the lemma for Resim's own recursive call (the same ring, frame, state and
     lists). Then a forall statement for the new snapshots, with two cases: frame k itself, whose
     slot is also the slot of frame k + 8, and the later ones, where a prefix loses its first
     element.                                                                            R4, R5, R2
  3. Inv is yours. One conjunct per line, so that an error points at the one that fails. The
     solution has four roles (H2 says them in words, H3 in full):                               W2
       the lengths (WF);
       the distance: how far f may be ahead of c. Which milestone needs it?                     R3
       the current state: the frozen lemmas compare cur with the authoritative state only when
         c == f or when every prediction in P is right. Your conjunct must hold in every state,
         whatever inputs arrive later. Which remote inputs went into cur?
       the ring: Safety speaks only about the snapshot of frame c. But a right prediction moves c
         on without writing the ring: what must have been known before?
     InitInv: the empty body verifies. InvSafe: with nothing unconfirmed, P is empty; say what
     that makes of the lists in your Inv. Only Safety's line about cur needs that; its ring line
     needs no help.
  4. AdvanceInv: the input lists grow by one element at the end; SimAppend with a second piece of
     length 1 gives the new cur. Then a forall statement over the frames your ring conjunct speaks
     about: an old frame (its prefixes have not changed) or the new one.                    R7, R6, R3
  5. ConfirmInv, prediction right: the true input is the head of P, and only moves over to R. One
     assert.                                                                                    R7
     Prediction wrong: name the lists that Resim gets, and write the peer's lists as "confirmed
     part + that". ResimOK gives the ring and the last state, counted from frame c; SimAppend
     turns "from frame c" into "from s0", once for the whole and, in a forall statement, once for
     every prefix.                                                                              R7
  6. InvAt: induction on k. k > 0: InvAt at k - 1; assert Next between the two states, which is
     the "exists" that :| takes the action from; name the action with :|; one case each.        W3
     RollbackSafe: a forall statement over k; in it InvAt, then InvSafe.                        W3
  PredictedRight, the other frozen lemma, is at the end of the file, with its own SKELETON.
  Checkpoints (measured on the solution, which has step 3's conjuncts in that order; "the
  postcondition error" is "a postcondition could not be proved on this return path").
  - RollbackSafe empty: one error, the postcondition error at its opening brace. Without the InvAt
    call: five errors, "a precondition for this call could not be proved", all at the InvSafe call.
    Each names one part of Inv; WF counts as five parts, so there are eight, but Dafny shows at
    most five errors per lemma. Without the InvSafe call: "possible violation of postcondition of
    forall statement".
  - SimAppend without any one of its asserts: one postcondition error, at the "if" line or at
    "} else {". Without the recursive call: the same, at "} else {".
  - ResimOK without any one assert: one error, "possible violation of postcondition of forall
    statement". The same with the last ensures deleted from its statement. Without the recursive
    call: three errors, that one and two postcondition errors (last state, untouched slots).
    Without the case distinction ls != []: "index out of range".
  - Inv written as Safety(step, s0, p), the other proofs kept: five errors. The forall statement in
    AdvanceInv; in ConfirmInv the postcondition error for the right prediction (related location:
    Safety's ring line) and for the wrong one (its c == f line); the precondition error at the
    ResimOK call; and the postcondition error in PredictedRight.
  - Inv without the distance conjunct: one error, the precondition error at the ResimOK call.
    Without the current-state conjunct: three, in InvSafe, in AdvanceInv's forall statement and in
    PredictedRight.
    Without the ring conjunct: four, one in InvSafe, one in AdvanceInv, two in ConfirmInv.
  - AdvanceInv without the SimAppend call: two errors, the postcondition error (related location:
    the current-state conjunct) and the forall statement. Without one prefix assert: the latter.
  - ConfirmInv without the assert for a right prediction: two postcondition errors at the "if"
    line (current state, ring). For a wrong one, without the ResimOK call: two errors, at
    "} else {" and at the forall statement; without one of the two SimAppend calls: one of them.
  - InvAt without the call at k - 1: five precondition errors, at the calls of AdvanceInv and
    ConfirmInv. Without the assert of Next it depends on the layout: with the branch written
    "if k > 0 { ... }" it still verifies; with "if k == 0 { } else { ... }" the :| line fails with
    "cannot establish the existence of LHS values that satisfy the such-that predicate".
  - MAXPRED := 8 in the spec (on a copy): two errors, at the forall statements in ResimOK and
    AdvanceInv. With 8 steps unconfirmed, the newest snapshot replaces that of frame c.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma RollbackSafe(step: (State, Input, Input) -> State, s0: State, b: seq<Peer>)
  requires IsBehavior(step, s0, b)
  ensures forall k :: 0 <= k < |b| ==> Safety(step, s0, b[k])
// END SPEC
{
  forall k | 0 <= k < |b| ensures Safety(step, s0, b[k]) {
    InvAt(step, s0, b, k);
    InvSafe(step, s0, b[k]);
  }
}

// MILESTONE (optional: change or delete)
// Sim over two pieces glued together: the first, then the second from where the first stopped.
// {:induction false}: Dafny does not supply the induction hypothesis by itself, so you call the
// lemma. The same in ResimOK.
lemma {:induction false} SimAppend(step: (State, Input, Input) -> State, s: State,
    ls: seq<Input>, rs: seq<Input>, ls2: seq<Input>, rs2: seq<Input>)
  requires |ls| == |rs| && |ls2| == |rs2|
  ensures Sim(step, s, ls + ls2, rs + rs2) == Sim(step, Sim(step, s, ls, rs), ls2, rs2)
  decreases |ls|
{
  if ls == [] {
    assert ls + ls2 == ls2 && rs + rs2 == rs2;
  } else {
    assert (ls + ls2)[1..] == ls[1..] + ls2;
    assert (rs + rs2)[1..] == rs[1..] + rs2;
    SimAppend(step, step(s, ls[0], rs[0]), ls[1..], rs[1..], ls2, rs2);
  }
}

// MILESTONE (optional: change or delete)
// What Resim leaves behind: the last state, the snapshots of frames k .. k + |ls| in their slots,
// and every other slot as it was.
lemma {:induction false} ResimOK(step: (State, Input, Input) -> State, ring: seq<State>, k: nat,
    s: State, ls: seq<Input>, rs: seq<Input>)
  requires |ring| == RING && |ls| == |rs| <= MAXPRED && ring[Slot(k)] == s
  ensures Resim(step, ring, k, s, ls, rs).1 == Sim(step, s, ls, rs)
  ensures forall n :: k <= n <= k + |ls| ==>
    Resim(step, ring, k, s, ls, rs).0[Slot(n)] == Sim(step, s, ls[..n - k], rs[..n - k])
  ensures forall n :: k + |ls| < n <= k + RING ==>
    Resim(step, ring, k, s, ls, rs).0[Slot(n)] == ring[Slot(n)]
  decreases |ls|
{
  if ls != [] {
    var s' := step(s, ls[0], rs[0]);
    var ring' := ring[Slot(k + 1) := s'];
    ResimOK(step, ring', k + 1, s', ls[1..], rs[1..]);
    var res := Resim(step, ring, k, s, ls, rs).0;
    forall n | k <= n <= k + |ls|
      ensures res[Slot(n)] == Sim(step, s, ls[..n - k], rs[..n - k])
    {
      if n == k {
        // WHY: Resim does not write frame k. Its slot is that of frame k + RING, which is untouched.
        assert Slot(k) == Slot(k + RING);
      } else {
        assert ls[..n - k][1..] == ls[1..][..n - (k + 1)];
        assert rs[..n - k][1..] == rs[1..][..n - (k + 1)];
      }
    }
  }
}

// MILESTONE (optional: change or delete; 5 other declarations use Inv)
// Inv: the inductive invariant you design (SKELETON step 3), with its first and last obligations.
ghost predicate Inv(step: (State, Input, Input) -> State, s0: State, p: Peer)
{
  && WF(p)
  && p.f - p.c <= MAXPRED
  && p.cur == Sim(step, s0, p.L, p.R + p.P)
  && (forall k :: p.c <= k <= p.f ==>
        p.ring[Slot(k)] == Sim(step, s0, p.L[..k], (p.R + p.P)[..k]))
}

lemma InitInv(step: (State, Input, Input) -> State, s0: State, p: Peer)
  requires Init(s0, p)
  ensures Inv(step, s0, p)
{
}

lemma InvSafe(step: (State, Input, Input) -> State, s0: State, p: Peer)
  requires Inv(step, s0, p)
  ensures Safety(step, s0, p)
{
  if p.c == p.f {
    assert p.R + p.P == p.R;
  }
}

// MILESTONE (optional: change or delete)
// One lemma per action.
lemma AdvanceInv(step: (State, Input, Input) -> State, s0: State, p: Peer, li: Input)
  requires Inv(step, s0, p) && Enabled(p, Advance(li))
  ensures Inv(step, s0, DoAdvance(step, p, li))
{
  var q := DoAdvance(step, p, li);
  var r := p.R + p.P;
  assert q.R + q.P == r + [Pred(p.R)];
  SimAppend(step, s0, p.L, r, [li], [Pred(p.R)]);
  forall k | q.c <= k <= q.f
    ensures q.ring[Slot(k)] == Sim(step, s0, q.L[..k], (q.R + q.P)[..k])
  {
    if k <= p.f {
      assert q.L[..k] == p.L[..k];
      assert (q.R + q.P)[..k] == r[..k];
    } else {
      assert q.L[..k] == q.L;
      assert (q.R + q.P)[..k] == q.R + q.P;
    }
  }
}

lemma ConfirmInv(step: (State, Input, Input) -> State, s0: State, p: Peer, ri: Input)
  requires Inv(step, s0, p) && Enabled(p, Confirm(ri))
  ensures Inv(step, s0, DoConfirm(step, p, ri))
{
  var q := DoConfirm(step, p, ri);
  if ri == p.P[0] {
    assert q.R + q.P == p.R + p.P;
  } else {
    var ls, rs := p.L[p.c..], [ri] + q.P;
    var s := p.ring[Slot(p.c)];
    assert p.L == p.L[..p.c] + ls;
    assert q.R + q.P == p.R + rs;
    ResimOK(step, p.ring, p.c, s, ls, rs);
    SimAppend(step, s0, p.L[..p.c], p.R, ls, rs);
    forall k | q.c <= k <= q.f
      ensures q.ring[Slot(k)] == Sim(step, s0, q.L[..k], (q.R + q.P)[..k])
    {
      var j := k - p.c;
      assert q.L[..k] == p.L[..p.c] + ls[..j];
      assert (q.R + q.P)[..k] == p.R + rs[..j];
      SimAppend(step, s0, p.L[..p.c], p.R, ls[..j], rs[..j]);
    }
  }
}

// MILESTONE (optional: change or delete)
// Inv holds at every index of a run.
lemma InvAt(step: (State, Input, Input) -> State, s0: State, b: seq<Peer>, k: nat)
  requires IsBehavior(step, s0, b) && k < |b|
  ensures Inv(step, s0, b[k])
{
  if k > 0 {
    InvAt(step, s0, b, k - 1);
    // WHY: states the `exists` that `:|` needs. Without it `:|` fails in some layouts of the proof.
    assert Next(step, b[k - 1], b[k]);
    var a :| NextStep(step, b[k - 1], b[k], a);
    match a
    case Advance(li) => AdvanceInv(step, s0, b[k - 1], li);
    case Confirm(ri) => ConfirmInv(step, s0, b[k - 1], ri);
  }
}

/* SKELETON · PredictedRight
  Prove RollbackSafe first: the invariant and InvAt are the work, and this lemma uses them.
  1. InvAt at k. One state, so no forall statement.                                             W3
  2. Read the claim with the rem that the requires gives. If your Inv says what cur is in every
     state, there is nothing left to do. If Inv says it through the ring instead, assert that the
     prefixes of length f are the whole lists.                                                  R6
  Checkpoints (measured on the solution).
  - Empty body: one error, "a postcondition could not be proved on this return path", at the
    opening brace.
  - With an Inv that says something about cur only when c == f: the same error, although InvAt is
    called. AdvanceInv and ConfirmInv then fail too.
*/

// BEGIN SPEC
// When every prediction in P is right, the current state is the authoritative one, also while steps
// are unconfirmed. rem: the true remote inputs of all f steps. The first c have arrived (R); the
// others are what the peer predicted (P). WF(b[k]) holds in every run (it is part of Safety); it is
// required here because Sim needs two lists of the same length.
lemma PredictedRight(step: (State, Input, Input) -> State, s0: State, b: seq<Peer>, k: nat,
    rem: seq<Input>)
  requires IsBehavior(step, s0, b) && k < |b| && WF(b[k])
  requires rem == b[k].R + b[k].P
  ensures b[k].cur == Sim(step, s0, b[k].L, rem)
// END SPEC
{
  InvAt(step, s0, b, k);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Play a run by hand: Advance three times, then Confirm a right input, then a wrong one. After
    each action, write down for every slot of the ring which frame it holds and from which remote
    inputs that frame was computed (R3, R5). The list of remote inputs that cur rests on is R
    followed by P. Which snapshots will a later Confirm still read? (W2)
H2. Inv in words: the lengths agree; f is at most MAXPRED ahead of c; cur is the simulation from s0
    of all local inputs against R + P; and for every frame k from c to f, the slot of k holds the
    simulation of the first k local inputs against the first k elements of R + P. Right
    prediction: R + P is the same list as before (R7), so nothing else changes. Wrong prediction:
    with ls = p.L[p.c..] and rs = [ri] + (the new P), the new lists are p.L[..p.c] + ls and
    p.R + rs; ResimOK, then SimAppend at ls and rs, and at ls[..j] and rs[..j] for j = k - p.c
    (R7, R6). ResimOK: R5's shape, with R4's assert for frame k and R2's two for the others.
H3. Inv:  WF(p)
          && p.f - p.c <= MAXPRED
          && p.cur == Sim(step, s0, p.L, p.R + p.P)
          && (forall k :: p.c <= k <= p.f ==>
                p.ring[Slot(k)] == Sim(step, s0, p.L[..k], (p.R + p.P)[..k]))
    ResimOK, in the forall over n:  if n == k { assert Slot(k) == Slot(k + RING); }
      else { assert ls[..n - k][1..] == ls[1..][..n - (k + 1)]; and the same for rs }
    AdvanceInv, with q := DoAdvance(step, p, li):
      assert q.R + q.P == (p.R + p.P) + [Pred(p.R)];
      SimAppend(step, s0, p.L, p.R + p.P, [li], [Pred(p.R)]);
    ConfirmInv, with q := DoConfirm(step, p, ri):
      right:  assert q.R + q.P == p.R + p.P;
      wrong:  assert p.L == p.L[..p.c] + ls;  assert q.R + q.P == p.R + rs;  in the forall over k:
              assert q.L[..k] == p.L[..p.c] + ls[..j];  assert (q.R + q.P)[..k] == p.R + rs[..j];
    InvAt, after the call at k - 1:
      assert Next(step, b[k - 1], b[k]);  var a :| NextStep(step, b[k - 1], b[k], a);
    PredictedRight:  InvAt(step, s0, b, k);  (the third conjunct of Inv is the claim)
*/
