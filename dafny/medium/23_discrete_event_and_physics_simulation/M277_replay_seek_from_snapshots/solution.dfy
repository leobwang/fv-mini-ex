// M277 | Replay seek: restore a periodic snapshot and re-simulate | 10-15 min | snoc lemma for a front-recursive fold, ghost parameters, map lookup, loop invariant tying a state to a fold, deterministic replay
// GOAL
//   A replay file stores a simulation run as its inputs, not its states. The simulator is
//   deterministic: step(s, x) gives the next state from the state s and the input x, and nothing
//   else matters (states and inputs are plain ints here). Frame f is the state after the first f
//   inputs of the log: Sim(step, s0, log[..f]), where s0 is the start state and Sim applies step
//   to the inputs in order. The recorder also saved a snapshot, a copy of the state, at every
//   K-th frame (K = 4): Recorded says that snaps maps each such frame f (0, 4, 8, … up to |log|)
//   to its state.
//   Implement Seek: jump to frame t. Restore the snapshot at frame t / K * K (t rounded down to a
//   multiple of K) and re-simulate from there. s0 and log are ghost parameters: specs may use
//   them, code may not. Code gets the snapshots and tail, the inputs from frame t / K * K up to t.
//   At a snapshot frame, t = 0 included, tail is empty and nothing is re-simulated.
//   First prove SimSnoc: one more input at the END of the list is one more step. ("Snoc" is
//   "cons" backwards: append one element.) Sim takes inputs off the FRONT, so this needs an
//   induction. The attribute {:induction false} turns off Dafny's automatic induction, so that
//   you write the induction step yourself.
//
// GUIDE
//   Entries R1–R5, W1–W3: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type State = int
type Input = int

// A snapshot is saved at every K-th frame.
const K: int := 4

// The state after the inputs xs, starting from s.
ghost function Sim(step: (State, Input) -> State, s: State, xs: seq<Input>): State
  decreases |xs|
{
  if xs == [] then s else Sim(step, step(s, xs[0]), xs[1..])
}

// snaps holds the state of every frame of the log that is a multiple of K.
ghost predicate Recorded(step: (State, Input) -> State, s0: State, log: seq<Input>,
                         snaps: map<int, State>)
{
  forall f :: 0 <= f <= |log| && f % K == 0 ==> f in snaps && snaps[f] == Sim(step, s0, log[..f])
}
// END SPEC

/* SKELETON · SimSnoc
  1. Induction on xs, from the front, because that is where Sim takes its inputs. With xs == []
     there is nothing to write; the work is in the case xs != [].                             W1
  2. Unfold Sim on xs + [x]: its first input is xs[0], and the rest is a slice that the verifier
     does not recognise. Say what it is, as a list that ends in [x].                          R1
  3. Call the lemma for that shorter list. The state to call it at is the one from which Sim goes
     on after xs[0], not s.                                                                   R2
  Checkpoints. The empty body (the stub), the body without step 2, without step 3, or with step 3
  called at s: each time one error, "a postcondition could not be proved on this return path".
  Without the case distinction of step 1: two errors, "assertion might not hold" and "lower bound
  out of range".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} SimSnoc(step: (State, Input) -> State, s: State, xs: seq<Input>, x: Input)
  ensures Sim(step, s, xs + [x]) == step(Sim(step, s, xs), x)
  decreases |xs|
// END SPEC
{
  if xs != [] {
    assert (xs + [x])[1..] == xs[1..] + [x];
    SimSnoc(step, step(s, xs[0]), xs[1..], x);
  }
}

/* SKELETON · Seek
  1. Restore: look up the snapshot at t / K * K. Recorded gives both the key and its value; no
     proof step.                                                                              R3
  2. Replay: a loop over the indexes of tail, one call of step per input. The log itself is
     ghost, so the code reads tail[i].                                                        R4
  3. The invariant ties s to a frame of the whole run, although the loop reads only tail: s is
     Sim from s0 over a prefix of log. How long is that prefix at i == 0, and how long after i
     inputs of tail? It holds on entry with nothing to write.                                 W3
  4. In the body, the prefix grows by one input. Write the longer prefix as the shorter one plus
     one element, then call SimSnoc for exactly that sum.                                 R5, W2
  5. After the loop the prefix is log[..t]: nothing to write.                                 W3
  Checkpoints. The empty body (the stub): two errors, "a postcondition could not be proved on this
  return path" and "out-parameter 's', which is subject to definite-assignment rules, might be
  uninitialized at this return point". The loop without its invariant: one error, the
  postcondition one. Without the prefix assert, or without the SimSnoc call: one error, "this
  invariant could not be proved to be maintained by the loop". Restoring snaps[t] instead: two
  errors, "element might not be in domain" and "this loop invariant could not be proved on entry".
  Starting from s0 in code: rejected before verification, "ghost variables such as s0 are allowed
  only in specification contexts". The placeholder body `s := 0;`: no error on a line of the body
  but, after half a minute, "Verification of 'Seek' timed out after 30 seconds". That is a failure
  too: the body is wrong, not slow.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Seek(step: (State, Input) -> State, ghost s0: State, ghost log: seq<Input>,
            snaps: map<int, State>, tail: seq<Input>, t: int) returns (s: State)
  requires 0 <= t <= |log|
  requires Recorded(step, s0, log, snaps)
  requires tail == log[t / K * K .. t]
  ensures s == Sim(step, s0, log[..t])
// END SPEC
{
  var base := t / K * K;
  s := snaps[base];
  for i := 0 to |tail|
    invariant s == Sim(step, s0, log[..base + i])
  {
    assert log[..base + i + 1] == log[..base + i] + [tail[i]];
    SimSnoc(step, s0, log[..base + i], tail[i]);
    s := step(s, tail[i]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SimSnoc: apply Sim once by hand to [a, b] + [x] and look at the state and the list it goes on
    with (R1, R2). Seek: which frame does s hold before the loop, and which one after i passes?
    Count frames from the start of the log, not from the snapshot (W3).
H2. SimSnoc: under if xs != [], the front-unfolding assert (R1) with [x] for ys, then the recursive
    call at the state after xs[0] (R2). Seek: with base = t / K * K, s is frame base + i. In the
    body, split the prefix of length base + i + 1 (R5) and call SimSnoc on its two parts (W2).
H3. SimSnoc: assert (xs + [x])[1..] == xs[1..] + [x];  and the call's state is step(s, xs[0]).
    Seek: invariant s == Sim(step, s0, log[..base + i])
    (step: assert log[..base + i + 1] == log[..base + i] + [tail[i]]; then SimSnoc at s0, with
    log[..base + i] for xs and tail[i] for x.)
*/
