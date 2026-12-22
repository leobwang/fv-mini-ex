// H152 | Car-following shield that simulates both vehicles forward (RSS-style) | 1-1.5 h | learner-written invariant quantified over simulated futures, constant-acceleration rollout spec, shift and monotonicity lemmas by induction, nondeterministic lead car, lockstep simulation loop with a ghost tick counter, finite check of an unbounded forall, untrusted proposal, milestones
// GOAL
//   Runtime assurance for car following. An untrusted planner proposes an acceleration for our car
//   (the follower); a small verified shield lets it through only if the follower could still avoid
//   the car in front (the leader) afterwards, even if the leader brakes as hard as it can. Real
//   systems: Mobileye's RSS (Responsibility-Sensitive Safety) longitudinal rule, and the runtime
//   monitor around an adaptive cruise control. Subset modeled: one lane, two cars, both driving
//   forward, exact integer state, a response time of one tick; no sensing error, no road friction.
//   Units: time is in ticks of 0.1 s, positions in cm (growing in the driving direction), speeds in
//   cm per tick, accelerations in cm per tick per tick (so 2 means 2 m/s^2).
//   The state s: Cars holds the follower's position xf (front bumper) and speed vf, and the leader's
//   position xl (rear bumper) and speed vl. fol(s) and lead(s) are the two (position, speed) pairs.
//   In one tick under acceleration a, a car's speed becomes v + a, clamped to 0 .. VMAX, and then
//   the car moves by the NEW speed: tick(c, a). hold(c, a, k) is the car c after k ticks with the
//   acceleration a in each of them.
//   The follower brakes with -BF, the leader with up to -BL, which is harder; the follower speeds
//   up by at most AF, the leader by at most AL. behind(f, l, k): if both brake for k more ticks,
//   the follower is still behind the leader. check(s, af): apply af now while the leader brakes
//   fully, then let both brake; the follower stays behind the leader at EVERY later tick k >= 0.
//   Example: xf = 0, vf = 10, xl = 22, vl = 9. The leader stops at 22 + 6 + 3 = 31. With af = 0 the
//   follower moves 10, then 8 + 6 + 4 + 2 = 20, and stops at 30: the check passes. With af = 1 it
//   would stop at 11 + 9 + 7 + 5 + 3 + 1 = 36: the check fails.
//   (1) inv is yours to write (its body is the hole): what is true of every state that the shielded
//       system can reach. Its three obligations are frozen: init_inv (a parked start has it),
//       step_inv (one tick keeps it, whatever the leader does in -BL .. AL) and inv_safe (it implies
//       xf < xl, no collision).
//   (2) check_exec decides check, a statement about infinitely many ticks, by a finite simulation.
//   (3) shield returns the proposal af_prop (any i64) whenever it is in range (-AF .. AF) and passes
//       the check. Otherwise it returns some other acceleration that passes: that one always exists
//       is part of the proof. Positions are at most 2^40 cm, so nothing overflows.
//   The five MILESTONE helpers are optional. While inv is still `true // TODO`, init_inv and
//   step_inv verify with empty bodies (their goal is then `true`): they are not done until inv is
//   written.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and each function below with a hole have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
const VMAX: i64 = 100;  // top speed of both cars, cm per tick (36 km/h)
const AF: i64 = 2;  // the follower's largest acceleration
const BF: i64 = 2;  // the follower's braking
const AL: i64 = 2;  // the leader's largest acceleration
const BL: i64 = 3;  // the leader's hardest braking

struct Cars {
    xf: i64,
    vf: i64,
    xl: i64,
    vl: i64,
}

// The follower and the leader, each as (position, speed).
spec fn fol(s: Cars) -> (int, int) {
    (s.xf as int, s.vf as int)
}

spec fn lead(s: Cars) -> (int, int) {
    (s.xl as int, s.vl as int)
}

// The speed after one tick under acceleration a.
spec fn next_v(v: int, a: int) -> int {
    if v + a < 0 { 0 } else if v + a > VMAX { VMAX as int } else { v + a }
}

// One tick of a car: the speed changes first, then the car moves by it.
spec fn tick(c: (int, int), a: int) -> (int, int) {
    (c.0 + next_v(c.1, a), next_v(c.1, a))
}

// The car c after k ticks, each with acceleration a.
spec fn hold(c: (int, int), a: int, k: int) -> (int, int)
    decreases k,
{
    if k <= 0 { c } else { tick(hold(c, a, k - 1), a) }
}

// After k ticks in which both cars brake, the follower f is still behind the leader l.
spec fn behind(f: (int, int), l: (int, int), k: int) -> bool {
    hold(f, -BF, k).0 < hold(l, -BL, k).0
}

// The shield's test: apply af for one tick while the leader brakes fully, then both brake.
spec fn check(s: Cars, af: int) -> bool {
    forall|k: int| k >= 0 ==> #[trigger] behind(tick(fol(s), af), tick(lead(s), -BL), k)
}

// Both cars parked, the follower behind.
spec fn init(s: Cars) -> bool {
    s.vf == 0 && s.vl == 0 && s.xf < s.xl
}

// One tick of the shielded system: the follower applies some af that passes the check, the leader
// any al in its range.
spec fn next(s: Cars, s2: Cars, af: int, al: int) -> bool {
    &&& -AF <= af <= AF
    &&& check(s, af)
    &&& -BL <= al <= AL
    &&& fol(s2) == tick(fol(s), af)
    &&& lead(s2) == tick(lead(s), al)
}

spec fn safety(s: Cars) -> bool {
    s.xf < s.xl
}
// END SPEC

/* SKELETON · inv
  Yours to write. It has to be strong enough for two readers: the three frozen obligations, and
  shield, which must always find an acceleration that passes the check. safety alone satisfies the
  first and not the second. A follower at full speed, 1 cm behind a parked leader, has xf < xl, but
  no acceleration passes there (even braking moves it 98 cm), so shield has nothing to return.
  Two roles (the formulas are yours):
    a. both speeds are where the clamp keeps them. shield needs it, to call check_exec.
    b. a promise about the future: if both cars braked from NOW on, … at every later tick. It is a
       forall over ticks. Build it from a frozen spec fn that you mark as the trigger.       R4
  Write b so that it does not mention af: inv talks about a state, not about a command.
  Test your inv in this order: inv_safe, init_inv, step_inv (does check(s, af) hand it to the next
  state?), and then lemma_fallback_passes (does it hand check(s, -BF) back?). An inv that is too weak
  can pass the first three, because next only allows an af that passed the check. The last one shows
  it.
  Checkpoints, each a change to the solution's inv.
  - safety(s) in place of role b: "assertion failed" in lemma_fallback_passes. That is the real
    failure: the lemma is false for this inv. You also get "postcondition not satisfied" on inv(s2) in
    step_inv, with ✘ on `safety(old(s2))`, but only because the proof there was written for the other
    inv: add the instance of check(s, af) at tick 0 to it, and step_inv passes.
  - Role b only up to some tick (0 <= k <= 50): "assertion failed" in lemma_fallback_passes, which
    needs one tick more than it is asked for. step_inv still passes.
  - No role a: "precondition not satisfied" on the call of check_exec in shield.
*/
spec fn inv(s: Cars) -> bool {
    &&& 0 <= s.vf <= VMAX
    &&& 0 <= s.vl <= VMAX
    &&& forall|k: int| k >= 0 ==> #[trigger] behind(fol(s), lead(s), k)
}

// MILESTONE (optional: change or delete)
// Later ticks: a car never moves backward, and with a <= 0 a car that has stopped stays put.
proof fn lemma_later(c: (int, int), a: int, k: int, j: int)
    requires
        0 <= k <= j,
    ensures
        hold(c, a, k).0 <= hold(c, a, j).0,
        a <= 0 && hold(c, a, k).1 == 0 ==> hold(c, a, j) == hold(c, a, k),
    decreases j,
{
    if k < j {
        lemma_later(c, a, k, j - 1);
    }
}

// MILESTONE (optional: change or delete)
// A car that starts no further back and no slower stays no further back and no slower.
proof fn lemma_monotone(c: (int, int), d: (int, int), a: int, k: int)
    requires
        c.0 <= d.0,
        c.1 <= d.1,
    ensures
        hold(c, a, k).0 <= hold(d, a, k).0,
        hold(c, a, k).1 <= hold(d, a, k).1,
    decreases k,
{
    if k > 0 {
        lemma_monotone(c, d, a, k - 1);
    }
}

// MILESTONE (optional: change or delete)
// One tick first and then k more is the same as k + 1 ticks.
proof fn lemma_shift(c: (int, int), a: int, k: int)
    requires
        k >= 0,
    ensures
        hold(tick(c, a), a, k) == hold(c, a, k + 1),
    decreases k,
{
    if k > 0 {
        lemma_shift(c, a, k - 1);
    } else {
        assert(hold(c, a, 0) == c);
    }
}

// MILESTONE (optional: change or delete)
// Braking always passes the check, so the shield always has something to return.
proof fn lemma_fallback_passes(s: Cars)
    requires
        inv(s),
    ensures
        check(s, -BF),
{
    assert forall|k: int| k >= 0 implies #[trigger] behind(tick(fol(s), -BF), tick(lead(s), -BL), k) by {
        lemma_shift(fol(s), -BF, k);
        lemma_shift(lead(s), -BL, k);
        assert(behind(fol(s), lead(s), k + 1));
    }
}

// MILESTONE (optional: change or delete)
// tick in exec code. The caller learns only the ensures.
fn tick_exec(x: i64, v: i64, a: i64) -> (r: (i64, i64))
    requires
        -0x200_0000_0000 <= x <= 0x200_0000_0000,
        0 <= v <= VMAX,
        -BL <= a <= AF,
    ensures
        (r.0 as int, r.1 as int) == tick((x as int, v as int), a as int),
{
    let w = if v + a < 0 { 0 } else if v + a > VMAX { VMAX } else { v + a };
    (x + w, w)
}

/* SKELETON · init_inv
  1. The milestone lemma_later, by induction on j down to k: the last tick is one unfolding of
     hold, the earlier ones are the self-call.                                            R1 R3
  2. The forall of inv: an assert forall over k. Inside, both cars are parked at tick 0, so
     lemma_later from tick 0, once per car, says where they are at tick k.                 R5 R3
  Checkpoints. No self-call in lemma_later: "postcondition not satisfied" on both ensures. The
  self-call without the `if`: "could not prove termination" and "precondition not satisfied".
  lemma_later for one of the two cars only: "assertion failed" on the assert forall.
*/
// BEGIN SPEC
proof fn init_inv(s: Cars)
    requires
        init(s),
    ensures
        inv(s),
// END SPEC
{
    assert forall|k: int| k >= 0 implies #[trigger] behind(fol(s), lead(s), k) by {
        lemma_later(fol(s), -BF, 0, k);
        lemma_later(lead(s), -BL, 0, k);
    }
}

/* SKELETON · step_inv
  1. The milestone lemma_monotone: induction on k. The clamp keeps the order of two speeds, and
     Verus sees that by itself.                                                               R2
  2. The follower of s2 is the one that check(s, af) speaks about. The leader of s2 is not: check
     assumed -BL, but it did al. Compare the two leaders one tick from now: which starts further
     ahead, and which is faster?
  3. An assert forall over k: the instance of check(s, af) at k, then the lemma on the leaders.
                                                                                            R4 R5
  The speed ranges of s2 need nothing: tick clamps.
  Checkpoints. Without the instance, or without the lemma: "assertion failed" on the assert forall.
  The lemma applied to the leader of s instead of the leader after one tick: also "precondition not
  satisfied" on `c.1 <= d.1`.
*/
// BEGIN SPEC
proof fn step_inv(s: Cars, s2: Cars, af: int, al: int)
    requires
        inv(s),
        next(s, s2, af, al),
    ensures
        inv(s2),
// END SPEC
{
    assert forall|k: int| k >= 0 implies #[trigger] behind(fol(s2), lead(s2), k) by {
        assert(behind(tick(fol(s), af), tick(lead(s), -BL), k));
        lemma_monotone(tick(lead(s), -BL), lead(s2), -BL, k);
    }
}

/* SKELETON · inv_safe
  1. "After 0 more ticks" is now. Mention the tick that you need.                              R4
  Checkpoint. An assert of the goal itself, s.xf < s.xl: "assertion failed". Tick 1 instead of
  tick 0: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn inv_safe(s: Cars)
    requires
        inv(s),
    ensures
        safety(s),
// END SPEC
{
    assert(behind(fol(s), lead(s), 0));
}

/* SKELETON · check_exec
  1. The milestone tick_exec: next_v's clamp with exec ifs, then the move.                    R6
  2. Before the loop: both cars after their first tick (which acceleration does each one get?).
     Name the two spec-level cars at this point with `let ghost`; the loop is about ticks from them.
  3. A lockstep loop: while the follower still moves, compare the positions, then let both cars
     brake for one tick. A ghost counter k says how many braking ticks are done.              R8
     Invariants:
       each exec car is … after k ticks (the pair, cast to int). The speed ranges that tick_exec
         wants follow from it by one unfolding.                                            R6 R8
       k + … <= …                  progress: each pass costs the follower speed, so k is small R8
       … <= position <= …          for each car, by k: no overflow, and tick_exec wants it    R8
       what the two ghost names stand for: the `return` in the body needs it, and inside a loop
         it is forgotten
       no collision at the ticks before k                                                     W1
  4. The follower has reached the leader at tick k: name that tick, return false.             R7
  5. After the loop the follower stands still, but tick k itself has not been compared yet. Compare
     it, then prove the claim for all ticks j >= 0 with an assert forall: j < k is an invariant;
     for j >= k ask lemma_later about both cars. The leader may still be moving.              W1
  Checkpoints. The order of the two tick_exec calls and of k's update does not matter.
  - No bounds on the positions, or no progress line: "precondition not satisfied" on the calls of
    tick_exec in the loop, `failed precondition` on the range of x.
  - The ghost names not restated in the invariant: "postcondition not satisfied" at the `return
    false` in the loop. If your invariant does not list the speed ranges itself, "precondition not
    satisfied" on a call of tick_exec can come with it: the ranges followed from the names.
  - The leader's first tick with 0 instead of -BL: "invariant not satisfied before loop".
  - No assert before a `return false`: "postcondition not satisfied" `at this exit`.
  - The comparison after the loop left out, the invariant about earlier ticks left out, or
    lemma_later for one car only: "assertion failed" on the assert forall.
*/
// BEGIN SPEC
fn check_exec(s: &Cars, af: i64) -> (b: bool)
    requires
        -AF <= af <= AF,
        0 <= s.vf <= VMAX,
        0 <= s.vl <= VMAX,
        -0x100_0000_0000 <= s.xf <= 0x100_0000_0000,
        -0x100_0000_0000 <= s.xl <= 0x100_0000_0000,
    ensures
        b == check(*s, af as int),
// END SPEC
{
    let mut f = tick_exec(s.xf, s.vf, af);
    let mut l = tick_exec(s.xl, s.vl, -BL);
    let ghost f1 = tick(fol(*s), af as int);
    let ghost l1 = tick(lead(*s), -BL);
    let ghost mut k: int = 0;
    while f.1 > 0
        invariant
            k >= 0,
            (f.0 as int, f.1 as int) == hold(f1, -BF, k),
            (l.0 as int, l.1 as int) == hold(l1, -BL, k),
            k + f.1 <= VMAX,
            -0x100_0000_0000 <= f.0 <= 0x100_0000_0000 + VMAX * (k + 1),
            -0x100_0000_0000 <= l.0 <= 0x100_0000_0000 + VMAX * (k + 1),
            f1 == tick(fol(*s), af as int),
            l1 == tick(lead(*s), -BL),
            forall|j: int| 0 <= j < k ==> #[trigger] behind(f1, l1, j),
        decreases f.1,
    {
        if f.0 >= l.0 {
            assert(!behind(f1, l1, k));
            return false;
        }
        f = tick_exec(f.0, f.1, -BF);
        l = tick_exec(l.0, l.1, -BL);
        proof {
            k = k + 1;
        }
    }
    if f.0 >= l.0 {
        assert(!behind(f1, l1, k));
        return false;
    }
    assert forall|j: int| j >= 0 implies #[trigger] behind(f1, l1, j) by {
        if j >= k {
            // WHY: the follower has stopped, the leader has not necessarily, but it never backs up
            lemma_later(f1, -BF, k, j);
            lemma_later(l1, -BL, k, j);
        }
    }
    true
}

/* SKELETON · shield
  1. The milestone lemma_shift: "one tick, then k more" is "k + 1 ticks". Induction on k. hold peels
     off the LAST tick, the lemma moves the FIRST one, so it is not one unfolding. Look at k == 0
     separately: a call of hold there stays folded unless you mention it.                  R1 R2
  2. The milestone lemma_fallback_passes: an assert forall over k. check(s, -BF) at tick k is a
     statement about ticks from the NEXT state; lemma_shift, for each car, turns it into one about
     s. At which tick does inv(s) then give the answer?                                       W2
  3. Body: a proposal nobody vouches for: test its range before anything else, since check_exec
     requires it. Then check_exec. If both hold, return it; otherwise brake, with the lemma of
     step 2 in a proof block.
  Checkpoints. lemma_shift without the k == 0 case: "postcondition not satisfied", ✘ on both parts
  of the pair. lemma_fallback_passes with inv(s) at tick k: "assertion failed" on the assert forall.
  In shield: the range test after check_exec: "precondition not satisfied" on the call. No range
  test: also "postcondition not satisfied" on -AF <= af <= AF. No lemma: "postcondition not
  satisfied" on check(*s, af as int). Always braking: the same on the last ensures.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
fn shield(s: &Cars, af_prop: i64) -> (af: i64)
    requires
        inv(*s),
        -0x100_0000_0000 <= s.xf <= 0x100_0000_0000,
        -0x100_0000_0000 <= s.xl <= 0x100_0000_0000,
    ensures
        -AF <= af <= AF,
        check(*s, af as int),
        -AF <= af_prop <= AF && check(*s, af_prop as int) ==> af == af_prop,
// END SPEC
{
    if -AF <= af_prop && af_prop <= AF && check_exec(s, af_prop) {
        af_prop
    } else {
        proof {
            lemma_fallback_passes(*s);
        }
        -BF
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv is what you would like check to give you about the next state: from here, if both cars
    brake, the follower stays behind at every tick (R4). Everything else is moving a forall over
    ticks from one starting state to another (R5, W2), and each move is one small lemma by
    induction on the number of ticks (R1–R3).
H2. step_inv: check(s, af) at tick k is about the leader that braked; the real leader is no further
    back and no slower, so lemma_monotone finishes. lemma_fallback_passes: lemma_shift for both
    cars, then inv(s) at tick k + 1. init_inv: lemma_later from tick 0 for both. check_exec: W1's
    loop with two cars; return false after naming the tick (R7); after the loop, lemma_later for
    both cars from tick k (the follower stands still, the leader never backs up).
H3. inv: 0 <= s.vf <= VMAX, 0 <= s.vl <= VMAX,
         forall|k: int| k >= 0 ==> #[trigger] behind(fol(s), lead(s), k)
    lemma_shift, k == 0: assert(hold(c, a, 0) == c);
    check_exec, with f1, l1 the ghost cars after the first tick, `while f.1 > 0` and
      invariant (f.0 as int, f.1 as int) == hold(f1, -BF, k), k + f.1 <= VMAX,
        -0x100_0000_0000 <= f.0 <= 0x100_0000_0000 + VMAX * (k + 1),   the same three kinds for l
        (without the progress line), k >= 0, the definitions of f1 and l1, and
        forall|j: int| 0 <= j < k ==> #[trigger] behind(f1, l1, j).
*/
