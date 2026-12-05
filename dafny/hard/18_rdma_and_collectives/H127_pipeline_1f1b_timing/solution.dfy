// H127 | 1F1B timing: dependencies, one op per cycle, makespan | 60-120 min | closed-form function, ghost simulation by recursion on time, inductive invariant design, witness for `in`, match on a sequence element, forall statement, {:induction false}, lemma about a generic state, milestones, collectives, pipeline parallelism, 1F1B, InfiniBand RC
// GOAL
//   Pipeline parallelism with the 1F1B schedule ("one forward, one backward", also called
//   PipeDream-Flush, as in Megatron-LM), timed cycle by cycle. A model is cut into S >= 1
//   stages 0 .. S - 1, and a batch into M microbatches 0 .. M - 1. Stage s runs, for each
//   microbatch m, a forward op F(m) and later a backward op B(m), in the frozen 1F1B order
//   Order(S, s, M): w = Warmup(S, s, M) = min(S - 1 - s, M) warm-up forwards F(0) .. F(w - 1),
//   then M - w steady pairs F(w + j), B(j) for j = 0 .. M - w - 1, then the w cool-down
//   backwards B(M - w) .. B(M - 1); 2 * M ops.
//   Dependencies: F(m) on a stage s > 0 needs F(m) on stage s - 1 (its input activations);
//   B(m) on stage s needs F(m) on stage s, and on a stage s < S - 1 also B(m) on stage s + 1
//   (its output gradient). Time is an integer cycle counter 0, 1, 2, ...: every op takes one
//   cycle, and a stage runs at most one op per cycle, in its Order.
//   The frozen greedy execution. A progress vector p: seq<nat> has p[s] = the number of ops of
//   Order(S, s, M) that stage s has run (Valid(S, M, p): |p| == S and every p[s] <= 2 * M).
//   Ready(S, M, p, s): stage s has an op left, and every op its next op Order(S, s, M)[p[s]]
//   needs is among the ops already run on that op's stage (`in` a prefix Order(..)[..p[..]]).
//   Step(S, M, p) is one cycle: every Ready stage runs its next op, all stages at once, each
//   judged on p from before the cycle. Sim(S, M, t) is the progress after t cycles: Step
//   applied t times to all zeros. Ready, Step and Sim are ghost.
//   Write Start(S, s, M, op), the cycle in which stage s runs op, as a closed form: it is a
//   compiled function, so its body cannot call Sim. Prove Runs: after t cycles, stage s has run
//   its k-th op exactly when that op's Start is before t, so op k runs in cycle Start(op k).
//   Then Makespan: after 2 * (M + S - 1) cycles every stage has run all 2 * M ops (2 * M busy
//   cycles plus a bubble of 2 * (S - 1) idle ones); and Tight: one cycle earlier, stage 0 has
//   not finished, so 2 * (M + S - 1) is exact. Runs cannot be proved by induction on t as it
//   stands: you write a stronger invariant Inv (its body is the hole) and prove it with the
//   milestones. The milestone SimInv carries {:induction false}, so its empty body fails and
//   you write the induction on t yourself (like the milestone, the attribute is yours to
//   change: without it, Dafny's automatic induction supplies the recursive call).
//   Named subset: neighbouring stages talk over InfiniBand RC (Reliable Connection) transport
//   only, one queue pair (QP: a send queue plus a receive queue at each end) per neighbour
//   pair; activations go to stage s + 1 and gradients back to stage s - 1, each as one RC SEND.
//   QP states RESET, INIT, RTR (ready to receive), RTS (ready to send) and ERR; the states SQD
//   (send queue drained) and SQE (send queue error) are omitted. ModifyQP, the verb that moves
//   a QP between states, has the edges RESET->INIT, INIT->INIT, INIT->RTR, RTR->RTS, RTS->RTS,
//   any->RESET and any->ERR. PostSend (queue a send request) is legal only in RTS, PostRecv
//   (queue a receive buffer) in INIT, RTR or RTS. Every QP is taken to be in RTS already.
//   Channel: a reliable per-QP FIFO: RC retransmits and orders, so Drop, Dup and reordering do
//   not occur. A SEND posted in a cycle is delivered by the next cycle; that one-cycle latency
//   is why Step judges every stage on p from before the cycle (an op counts as already run
//   only from the cycle after it ran). Not modeled: the QP state machine itself, posts in ERR
//   being flushed, memory windows, zero-length requests, transfer time beyond that one cycle,
//   and ops of unequal length.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The declarations below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Op = F(m: nat) | B(m: nat)

// w = min(S - 1 - s, M): the warm-up forwards of stage s
function Warmup(S: nat, s: nat, M: nat): nat
  requires s < S
{
  if S - 1 - s < M then S - 1 - s else M
}

// the 1F1B (PipeDream-Flush) order of stage s: warm-up, steady 1F1B pairs, cool-down
function Order(S: nat, s: nat, M: nat): seq<Op>
  requires s < S
{
  var w := Warmup(S, s, M);
  seq(w, i requires 0 <= i < w => F(i))
  + seq(2 * (M - w), i requires 0 <= i < 2 * (M - w) =>
      if i % 2 == 0 then F(w + i / 2) else B(i / 2))
  + seq(w, i requires 0 <= i < w => B(M - w + i))
}

// a progress vector: p[s] = how many ops of its Order stage s has run
ghost predicate Valid(S: nat, M: nat, p: seq<nat>)
{
  |p| == S && forall i :: 0 <= i < S ==> p[i] <= 2 * M
}

// stage s may run its next op this cycle: every op that op needs has already run
ghost predicate Ready(S: nat, M: nat, p: seq<nat>, s: nat)
  requires Valid(S, M, p) && s < S
{
  p[s] < 2 * M &&
  match Order(S, s, M)[p[s]]
  case F(m) => s == 0 || F(m) in Order(S, s - 1, M)[..p[s - 1]]
  case B(m) => F(m) in Order(S, s, M)[..p[s]]
               && (s == S - 1 || B(m) in Order(S, s + 1, M)[..p[s + 1]])
}

// one cycle: every Ready stage runs its next op
ghost function Step(S: nat, M: nat, p: seq<nat>): seq<nat>
  requires Valid(S, M, p)
{
  seq(S, s requires 0 <= s < S => if Ready(S, M, p, s) then p[s] + 1 else p[s])
}

// the progress after t cycles
ghost function Sim(S: nat, M: nat, t: nat): seq<nat>
  ensures Valid(S, M, Sim(S, M, t))
{
  if t == 0 then seq(S, s => 0) else Step(S, M, Sim(S, M, t - 1))
}
// END SPEC

/* SKELETON · Start
  1. Work out the closed form from this table: the greedy run for S = 4, M = 5, each stage's
     Order with the cycle of every op under it (from the frozen Sim).
       stage 0   F0 F1 F2 F3 B0 F4 B1 B2 B3 B4
                  0  1  2  3  7  8  9 11 13 15
       stage 1   F0 F1 F2 B0 F3 B1 F4 B2 B3 B4
                  1  2  3  6  7  8  9 10 12 14
       stage 2   F0 F1 B0 F2 B1 F3 B2 F4 B3 B4
                  2  3  5  6  7  8  9 10 11 13
       stage 3   F0 B0 F1 B1 F2 B2 F3 B3 F4 B4
                  3  4  5  6  7  8  9 10 11 12
  2. Write the body as `match op` with one case per constructor.                              R1
       B(m): every backward runs one cycle after the same B(m) on stage s + 1 (the next
         row of the table), and the last stage runs B(m) right after F(m). One formula in
         S, s and m, no `if`.
       F(m): two regimes, one `if`. Early forwards wait only for stage s - 1, one cycle
         behind it; from some m on, a forward sits in a steady pair, right after a backward.
         Which m is the last early one (it depends on S and s)?
  3. Check it with the lemma Greedy below: with the right closed form, Greedy verifies
     with an EMPTY body. A wrong one fails there, and the failing clause names the pair of
     ops it gets wrong.                                                                      R1
  Checkpoints (try each on a copy with tools/check-file <copy>, every other body from your
  solution). The stub's 0: two errors in Greedy, "a postcondition could not be proved on this
  return path" at Greedy's `{` with related locations its clauses k > 0 ==> … and
  op.F? && s > 0 ==> …, plus the same message at Tight's `{`. F(m) as s + m in both regimes:
  four errors, the same message at Greedy's `{` twice (related locations its clause
  k > 0 ==> … and the last line of its second ensures, the disjunction), at InPrefix's `{`
  and at the Runs helper's `{`. F(m) as s + 2 * m in both regimes: one error, at Greedy's
  `{`, related location the last line of its second ensures.
*/

// BEGIN SPEC
function Start(S: nat, s: nat, M: nat, op: Op): nat
  requires s < S
// END SPEC
{
  // WHY: B(m) trails B(m) one stage up by one cycle; F(m) trails stage s - 1 until it joins a
  // steady pair (m > S - 1 - s), and then it trails a backward on its own stage
  match op
  case F(m) => if m <= S - 1 - s then s + m else s + 2 * m
  case B(m) => 2 * S - 1 - s + 2 * m
}

/* SKELETON · Inv
  Inv(S, M, t, p) says that p is the progress after t cycles, measured against your Start.
  It is yours: write one conjunct per line, so that an error's related location points at the
  one that fails. Three roles, the formulas are yours:
    1. p is a progress vector: Valid(S, M, p), FIRST (the other conjuncts index p, and a
       predicate body must be well-formed on its own).                                       R2
    2. per stage: every op the stage has run started before cycle t (it is enough to say
       this of the last one run, when there is one);
    3. per stage: the next op, when there is one, starts at cycle t or later.
  Roles 2 and 3 pin p[s] down: Start increases along each Order (Greedy's first clause), so
  only one count fits between them. That is how Runs reads Start off Sim.
  Checkpoints, with every other body from the solution (try each on a copy with
  tools/check-file <copy>). Inv = true: five errors, "a postcondition could not be proved on
  this return path" at InPrefix's `{`, at ReadyIff's F-case line and at the Progress helper's
  `{` (see Runs), and "possible violation of postcondition of forall statement" twice in
  InvStep, at both lines of the forall's ensures. Role 2 dropped: four errors, the same
  except that InvStep fails only at the first line (q[s] > 0 ==> …). Role 3 dropped: the same
  four, with InvStep failing at the second line (q[s] < 2 * M ==> …). Role 1 dropped: two
  "index out of range" errors on role 2's line, and "Verification out of resource (SimInv)".
*/

ghost predicate Inv(S: nat, M: nat, t: nat, p: seq<nat>)
{
  // 1. p is a progress vector
  Valid(S, M, p) &&
  forall s :: 0 <= s < S ==>
    // 2. the last op run started before cycle t
    (p[s] > 0 ==> Start(S, s, M, Order(S, s, M)[p[s] - 1]) < t) &&
    // 3. the next op starts at cycle t or later
    (p[s] < 2 * M ==> t <= Start(S, s, M, Order(S, s, M)[p[s]]))
}

/* SKELETON · Greedy
  1. Nothing to write: with the right Start, Greedy verifies with an empty body. The verifier
     splits Order into its three comprehensions and does the linear arithmetic (with / and %
     by the literal 2) by itself. It is the check for SKELETON · Start, step 3, not a hole. R1
     Read the two ensures as "Start is the earliest possible schedule": the first lists the
     lower bounds (one op per cycle, in Order; each dependency at least one cycle earlier);
     the second says one of them is tight, or op runs at cycle 0. ReadyIff needs both.
  Checkpoints: see SKELETON · Start.
*/

// CHECK, not a hole (optional: change or delete): an empty body verifies once Start is right
lemma Greedy(S: nat, s: nat, M: nat, k: nat)
  requires s < S && k < 2 * M
  ensures var op := Order(S, s, M)[k];
    && (k > 0 ==> Start(S, s, M, Order(S, s, M)[k - 1]) < Start(S, s, M, op))
    && (op.F? && s > 0 ==> Start(S, s - 1, M, op) < Start(S, s, M, op))
    && (op.B? ==> Start(S, s, M, F(op.m)) < Start(S, s, M, op))
    && (op.B? && s + 1 < S ==> Start(S, s + 1, M, op) < Start(S, s, M, op))
  ensures var op := Order(S, s, M)[k];
    || Start(S, s, M, op) == 0
    || (k > 0 && Start(S, s, M, Order(S, s, M)[k - 1]) + 1 == Start(S, s, M, op))
    || (op.F? && s > 0 && Start(S, s - 1, M, op) + 1 == Start(S, s, M, op))
    || (op.B? && s + 1 < S && Start(S, s + 1, M, op) + 1 == Start(S, s, M, op))
{
}

/* SKELETON · InPrefix
  1. Name the order: var o := Order(S, s, M);. Then the position j of op in o, as a closed
     form with one `match op`, a case per constructor. F(m) is the warm-up op at position m
     when m < w (w = Warmup(S, s, M)), and otherwise the F of a steady pair; B(m) is the B of
     a steady pair when m < M - w, and otherwise a cool-down op.
  2. The witness: assert o[j] == op;. The verifier never invents j, but with o[j] in the
     proof it does both directions of the <==> by itself: the ops already run are o[..p[s]],
     and Inv's roles 2 and 3 with Start increasing along o compare j with p[s].         R3, R1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the witness assert:
  one error, "a postcondition could not be proved on this return path" at InPrefix's `{`,
  related location its ensures. With j wrong for B(m) in the steady pairs (w + 2 * m in
  place of w + 2 * m + 1): "assertion might not hold" at the witness assert.
*/

// MILESTONE (optional: change or delete)
// The ops stage s has run (the prefix of its Order of length p[s]) are exactly the ops whose
// Start is before cycle t.
lemma InPrefix(S: nat, M: nat, t: nat, p: seq<nat>, s: nat, op: Op)
  requires Valid(S, M, p) && Inv(S, M, t, p) && s < S && op.m < M
  ensures op in Order(S, s, M)[..p[s]] <==> Start(S, s, M, op) < t
{
  var o := Order(S, s, M);
  var w := Warmup(S, s, M);
  // WHY: the verifier never invents the position of op in o
  var j := match op
    case F(m) => if m < w then m else 2 * m - w
    case B(m) => if m < M - w then w + 2 * m + 1 else M + m;
  assert o[j] == op;
}

/* SKELETON · ReadyIff
  1. Greedy at k = p[s], first: its lower bounds and its tight case for the next op.         W2
  2. A `match` on the next op, Order(S, s, M)[p[s]], with a case for F(m) and one for B(m),
     as in Ready. In each case, one InPrefix call for each `in` that Ready's case tests, at
     that op and stage: F(m) on stage s - 1 under `if s > 0`; for B(m), F(m) on stage s and,
     under `if s < S - 1`, B(m) on stage s + 1. The guards are separate `if`s, not nested.   W2
     Then the <==> needs no step: Ready says each needed op started before t; Greedy says
     the next op starts no earlier than one cycle after each, and exactly one cycle after one
     of them (or after the previous op of its stage, which Inv's role 2 puts before t).
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the B case's
  InPrefix call on stage s: one error, "a postcondition could not be proved on this return
  path" at the B case's last line, related location ReadyIff's ensures. Without the call on
  stage s + 1: "Verification out of resource (ReadyIff)". Without the Greedy call ReadyIff
  still verifies, but only just: about 9.6 million resource units of the 10 million a check
  allows, against 0.5 million with it. Without the F case's call: it verifies at about
  2.9 million (the verifier finds that witness itself, at a cost).
*/

// MILESTONE (optional: change or delete)
// Stage s runs its next op in cycle t exactly when that op's Start is t.
lemma ReadyIff(S: nat, M: nat, t: nat, p: seq<nat>, s: nat)
  requires Valid(S, M, p) && Inv(S, M, t, p) && s < S && p[s] < 2 * M
  ensures Ready(S, M, p, s) <==> Start(S, s, M, Order(S, s, M)[p[s]]) == t
{
  Greedy(S, s, M, p[s]);
  match Order(S, s, M)[p[s]]
  case F(m) =>
    if s > 0 { InPrefix(S, M, t, p, s - 1, F(m)); }
  case B(m) =>
    // WHY: one InPrefix call per `in` that Ready tests; each needs its own witness
    InPrefix(S, M, t, p, s, F(m));
    if s < S - 1 { InPrefix(S, M, t, p, s + 1, B(m)); }
}

/* SKELETON · InvStep
  1. Name the next progress vector: var q := Step(S, M, p);.
  2. A forall statement over the stages, forall s | 0 <= s < S, whose ensures is Inv's
     per-stage part at t + 1 with q for p (copy your roles 2 and 3, t + 1 for t). Valid(q)
     needs no step.                                                                          R4
  3. In its body, under `if p[s] < 2 * M` (a finished stage stays put, and needs nothing):
     ReadyIff at s. If the stage runs, its new next op is the one after: Greedy at
     p[s] + 1 (under `if p[s] + 1 < 2 * M`) puts it at least one cycle later.            R4, W1
  Checkpoints (try each on a copy with tools/check-file <copy>). The empty body:
  "Verification out of resource (InvStep)". Without the ReadyIff call: one error, "possible
  violation of postcondition of forall statement" at the second line of the forall's ensures.
  Without the Greedy call InvStep still verifies, at about ten times the cost (3.4 million
  resource units).
*/

// MILESTONE (optional: change or delete)
lemma InvStep(S: nat, M: nat, t: nat, p: seq<nat>)
  requires Valid(S, M, p) && Inv(S, M, t, p)
  ensures Inv(S, M, t + 1, Step(S, M, p))
{
  var q := Step(S, M, p);
  forall s | 0 <= s < S
    ensures (q[s] > 0 ==> Start(S, s, M, Order(S, s, M)[q[s] - 1]) < t + 1)
         && (q[s] < 2 * M ==> t + 1 <= Start(S, s, M, Order(S, s, M)[q[s]]))
  {
    if p[s] < 2 * M {
      ReadyIff(S, M, t, p, s);
      if p[s] + 1 < 2 * M { Greedy(S, s, M, p[s] + 1); }
    }
  }
}

/* SKELETON · SimInv
  1. Induction on t: under `if t > 0` (t == 0 needs nothing: no op has run, and every Start
     is at least 0), name the previous progress, var p := Sim(S, M, t - 1);.                R5
  2. Two calls, in this order: the recursive call at t - 1 (Inv holds at p), then InvStep at
     t - 1 and p. Sim(S, M, t) is Step(S, M, p) by Sim's definition.                         R5
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the recursive call:
  "a precondition for this call could not be proved" at the InvStep call, related locations
  InvStep's requires and the forall of your Inv. Without the InvStep call: "Verification out
  of resource (SimInv)". The same error with both calls kept but p not named (InvStep called
  at Sim(S, M, t - 1) itself): naming the previous progress is what keeps it cheap.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} SimInv(S: nat, M: nat, t: nat)
  ensures Inv(S, M, t, Sim(S, M, t))
{
  if t > 0 {
    var p := Sim(S, M, t - 1);
    SimInv(S, M, t - 1);
    InvStep(S, M, t - 1, p);
  }
}

// WHY: the same fact as Runs, about a plain p: with Sim(S, M, t) in place of p the verifier
// keeps unfolding Sim, and Runs costs about 60 times as much
lemma Progress(S: nat, M: nat, t: nat, p: seq<nat>, s: nat, k: nat)
  requires Valid(S, M, p) && Inv(S, M, t, p) && s < S && k < 2 * M
  ensures k < p[s] <==> Start(S, s, M, Order(S, s, M)[k]) < t
{
}

/* SKELETON · Runs
  1. Write a helper lemma first, outside the spec regions: the same statement for ANY
     progress vector p with Valid(S, M, p) && Inv(S, M, t, p), with p[s] for Sim(S, M, t)[s].
     Its proof is empty: Inv's roles 2 and 3, and Start increasing along Order, put k below
     p[s] exactly when op k started before t.                                                 W1
  2. Runs: SimInv at t, then the helper at Sim(S, M, t).                                     W1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the SimInv call: "a
  precondition for this call could not be proved" at the helper call, related locations its
  requires and the forall of your Inv. Without the helper call (SimInv alone) Runs still
  verifies, at about 60 times the cost: 3.5 million resource units of the 10 million a check
  allows, against 0.06 million with the helper.
*/

// BEGIN SPEC
lemma Runs(S: nat, M: nat, t: nat, s: nat, k: nat)
  requires s < S && k < 2 * M
  ensures k < Sim(S, M, t)[s] <==> Start(S, s, M, Order(S, s, M)[k]) < t
// END SPEC
{
  SimInv(S, M, t);
  Progress(S, M, t, Sim(S, M, t), s, k);
}

/* SKELETON · Makespan
  1. One Runs call: at t = 2 * (M + S - 1), stage s and its last op, k = 2 * M - 1, under
     `if M > 0` (with M == 0 there is no op, and Valid's bound gives 0). The last op is
     B(M - 1), and the verifier computes its Start by itself.                                 W1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the call: one error,
  "a postcondition could not be proved on this return path" at Makespan's `{`, related
  location its ensures. The call without `if M > 0`: "value does not satisfy the subset
  constraints of 'nat'" at the call (k = 2 * M - 1 is -1 when M == 0).
*/

// BEGIN SPEC
lemma Makespan(S: nat, M: nat, s: nat)
  requires s < S
  ensures Sim(S, M, 2 * (M + S - 1))[s] == 2 * M
// END SPEC
{
  if M > 0 { Runs(S, M, 2 * (M + S - 1), s, 2 * M - 1); }
}

/* SKELETON · Tight
  1. One Runs call: stage 0, its last op, one cycle earlier than in Makespan. The last op of
     stage 0 starts exactly at 2 * (M + S - 1) - 1, which is not before that cycle.          W1
  Checkpoints (try each on a copy with tools/check-file <copy>). Without the call: one error,
  "a postcondition could not be proved on this return path" at Tight's `{`, related location
  its ensures.
*/

// BEGIN SPEC
lemma Tight(S: nat, M: nat)
  requires 0 < S && 0 < M
  ensures Sim(S, M, 2 * (M + S - 1) - 1)[0] < 2 * M
// END SPEC
{
  Runs(S, M, 2 * (M + S - 1) - 1, 0, 2 * M - 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Guess Start from the table and test it with Greedy (empty body: R1). Inv says, per stage,
    that p[s] sits exactly where Start puts cycle t (R2 for its first line). Each `in` that
    Ready tests needs a position witness (R3, InPrefix); ReadyIff calls InPrefix once per
    `in`, in a match on the next op (W2); InvStep is a forall statement over the stages (R4);
    SimInv is the induction on t (R5); Runs goes through a lemma about a plain p (W1).
H2. Start: B(m) is linear in s and m (one cycle earlier on stage s + 1 than on stage s, two
    cycles later per microbatch). F(m) is s + m while it waits only for stage s - 1, up to and
    including m = S - 1 - s (the first F of the steady pairs, which follows a forward); from
    m = S - s on it sits right after a backward and grows by two per microbatch. Inv, per stage s: the op before p[s] started
    before t, and op p[s] starts at t or later. InPrefix: F(m) sits at m or 2 * m - w; B(m)
    right after F(w + m) in the steady pairs, or at M + m in the cool-down.
H3. match op case F(m) => if m <= S - 1 - s then s + m else s + 2 * m
             case B(m) => 2 * S - 1 - s + 2 * m
    ghost predicate Inv(S: nat, M: nat, t: nat, p: seq<nat>) {
      Valid(S, M, p) &&
      forall s :: 0 <= s < S ==>
        (p[s] > 0 ==> Start(S, s, M, Order(S, s, M)[p[s] - 1]) < t) &&
        (p[s] < 2 * M ==> t <= Start(S, s, M, Order(S, s, M)[p[s]])) }
    InPrefix: var j := match op case F(m) => if m < w then m else 2 * m - w
                                case B(m) => if m < M - w then w + 2 * m + 1 else M + m;
              assert o[j] == op;
    SimInv: if t > 0 { var p := Sim(S, M, t - 1); SimInv(S, M, t - 1); InvStep(S, M, t - 1, p); }
    Runs: SimInv(S, M, t); <helper>(S, M, t, Sim(S, M, t), s, k);
*/
