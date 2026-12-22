// M107 | Sense-reversing barrier: nobody leaves early | 15-20 min | spec transition system, frozen inductive invariant, ghost episode counter, recursive count over Seq<bool>, count after Seq::update, assert forall
// GOAL
//   A BARRIER makes N threads wait for each other: nobody goes past it until all N have arrived.
//   One use of the barrier by all N threads is an EPISODE. A sense-reversing barrier is reusable:
//   each thread keeps a local flag ls, the threads share a counter and a flag sense, and thread i runs
//       ls = !ls;  if count.fetch_add(1) == N - 1 { count = 0; sense = ls; }  else spin until sense == ls;
//   (fetch_add returns the old value, so exactly one thread, the last to arrive, sees N - 1.)
//   This is a proof about a MODEL of that code, a transition system: State is one snapshot of all
//   the variables, init(s) says that s is a start state, and step(s, t, i) says that thread i takes
//   the system from s to t in one atomic action: arrive (the flip and the fetch_add) or leave (the
//   spin loop ends). pc[i] says where thread i is: 0 = working outside the barrier, 1 = waiting in
//   the spin loop. Two fields are ghost, bookkeeping that the code does not have: ep is the number
//   of finished episodes, and phase[i] counts the arrivals of thread i. differ(ls, b) is the number
//   of entries of ls that are not b.
//   The invariant inv is given. Prove:
//   1. inv_init: every start state satisfies inv.
//   2. inv_step: every step keeps inv. With 1, inv then holds in every state of every run.
//   3. no_early_exit: when thread i takes a step and is outside the barrier afterwards, every
//      thread j has arrived at least as often as i: nobody gets past episode k before all have
//      arrived at it. This covers both ways out: leave, and the last arriver, which never waits.
//   Named simplification: the last arriver's reset of count and flip of sense happen in the same
//   step as its fetch_add. (In the code, the other N - 1 threads are all spinning at that moment,
//   and they do not touch count.) Memory model: sequentially consistent (one action at a time, seen
//   by all threads at once). Safety only: nothing here says that a waiting thread ever leaves.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct State {
    count: nat,         // shared: arrivals so far in the current episode
    sense: bool,        // shared: flipped once per episode, by the last arriver
    ls: Seq<bool>,      // ls[i]: thread i's local sense
    pc: Seq<int>,       // pc[i]: 0 = working outside the barrier, 1 = waiting for sense == ls[i]
    ep: nat,            // ghost: episodes finished
    phase: Seq<nat>,    // ghost: phase[i] = number of times thread i has arrived
}

// the number of entries of ls that are not b
spec fn differ(ls: Seq<bool>, b: bool) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 { 0 } else { differ(ls.drop_last(), b) + if ls.last() != b { 1nat } else { 0nat } }
}

// N = ls.len() threads, at least one, and one entry per thread in each Seq
spec fn sized(s: State) -> bool {
    s.ls.len() >= 1 && s.pc.len() == s.ls.len() && s.phase.len() == s.ls.len()
}

spec fn init(s: State) -> bool {
    &&& sized(s)
    &&& s.count == 0 && s.ep == 0
    &&& forall|j: int| 0 <= j < s.ls.len() ==> #[trigger] s.ls[j] == s.sense
    &&& forall|j: int| 0 <= j < s.ls.len() ==> #[trigger] s.pc[j] == 0
    &&& forall|j: int| 0 <= j < s.ls.len() ==> #[trigger] s.phase[j] == 0
}

// ls = !ls, then fetch_add on count. The last arriver also resets count and publishes the new sense.
spec fn arrive(s: State, t: State, i: int) -> bool {
    let ls1 = s.ls.update(i, !s.ls[i]);
    let phase1 = s.phase.update(i, s.phase[i] + 1);
    &&& s.pc[i] == 0
    &&& if s.count == s.ls.len() - 1 {
        t == State { count: 0, sense: ls1[i], ls: ls1, pc: s.pc, ep: s.ep + 1, phase: phase1 }
    } else {
        t == State { count: s.count + 1, sense: s.sense, ls: ls1, pc: s.pc.update(i, 1), ep: s.ep, phase: phase1 }
    }
}

// the spin loop reads sense == ls[i] and ends
spec fn leave(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 1
    &&& s.sense == s.ls[i]
    &&& t == State { pc: s.pc.update(i, 0), ..s }
}

spec fn step(s: State, t: State, i: int) -> bool {
    0 <= i < s.ls.len() && (arrive(s, t, i) || leave(s, t, i))
}

spec fn inv(s: State) -> bool {
    &&& sized(s)
    &&& s.count == differ(s.ls, s.sense)
    &&& s.count < s.ls.len()
    &&& forall|j: int| 0 <= j < s.ls.len() ==> #[trigger] s.pc[j] == 0 || s.pc[j] == 1
    &&& forall|j: int| 0 <= j < s.ls.len() && #[trigger] s.pc[j] == 0 ==> s.ls[j] == s.sense
    &&& forall|j: int| 0 <= j < s.ls.len() ==>
            #[trigger] s.phase[j] == s.ep + if s.ls[j] != s.sense { 1int } else { 0int }
}
// END SPEC

/* SKELETON · inv_init
  1. Every clause of inv(s) except one follows directly from the clauses of init(s): Verus proves
     them with nothing to do. The one left is s.count == differ(s.ls, s.sense). Since count is
     0, it needs "if every entry of ls is b, then differ(ls, b) == 0". Verus does not see this
     by itself, because differ is recursive.
  2. Above this comment, state that as a lemma (a proof fn on ls and b) and prove it by
     induction on the length of ls.                                                            R1
  3. In the body, call the lemma for s.ls and s.sense.                                          R1
  Checkpoints (try them on a copy with tools/check-file <copy>).
    Without step 3: "postcondition not satisfied" on inv(s), with ✘ on the count clause.
    Without the recursive call in step 2: "postcondition not satisfied" on the lemma's ensures.
    With the recursive call not under `if ls.len() > 0`: "could not prove termination", and also
    "precondition not satisfied" at the call.
*/
proof fn differ_none(ls: Seq<bool>, b: bool)
    requires
        forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j] == b,
    ensures
        differ(ls, b) == 0,
    decreases ls.len(),
{
    if ls.len() > 0 {
        differ_none(ls.drop_last(), b);
    }
}

// BEGIN SPEC
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
// END SPEC
{
    differ_none(s.ls, s.sense);
}

/* SKELETON · inv_step
  Write two more lemmas above this comment, then the case split.
  1. A lemma for one flip: what differ(ls.update(i, x), b) is, given differ(ls, b), ls[i] and x.
     Two cases: i is the last index, or i is earlier.                                      R2, W1
  2. A lemma from the number back to the flags: if differ(ls, b) == ls.len(), then no entry of ls
     is b. Induction again, with a forall as the hypothesis (R3). It also needs a second ensures,
     an upper bound on differ(ls, b): without it, the shorter sequence tells you nothing.  R3, R4
  3. leave changes only pc. Verus proves inv(t) for it from the fields of t: nothing to do.     R5
  4. arrive (s.pc[i] == 0): use lemma 1 with b = s.sense, the sense BEFORE the step.        R6, W2
  5. The last arriver (also s.count == N - 1, with N = s.ls.len()): sense has changed, so every
     clause of inv(t) is about the new sense. By step 4, all N entries of t.ls differ from
     s.sense. Lemma 2 turns that into a fact about each entry, and then the lemma from inv_init,
     now for t.sense, gives the new count, 0.                                               R6, W2
  Checkpoints (try them on a copy with tools/check-file <copy>).
    Without step 4: "postcondition not satisfied" on inv(t), and "precondition not satisfied" at
    step 5's last call. The same two with t.sense in step 4, and without lemma 2 in step 5.
    Without both calls of step 5: "postcondition not satisfied" on inv(t), with ✘ on the count
    clause, the pc[j] == 0 clause and the phase clause. Without the last call only: the same
    error, with ✘ on the count clause only.
    With step 5's calls outside its case: "precondition not satisfied" at the last call.
    In lemma 1, without either `=~=`: "postcondition not satisfied" on its ensures.
    In lemma 2, without the bound: "assertion failed" on the assert forall and on the assert in it.
*/
proof fn differ_update(ls: Seq<bool>, i: int, x: bool, b: bool)
    requires
        0 <= i < ls.len(),
    ensures
        differ(ls.update(i, x), b) == differ(ls, b)
            - (if ls[i] != b { 1int } else { 0int })
            + (if x != b { 1int } else { 0int }),
    decreases ls.len(),
{
    if i == ls.len() - 1 {
        assert(ls.update(i, x).drop_last() =~= ls.drop_last());
    } else {
        assert(ls.update(i, x).drop_last() =~= ls.drop_last().update(i, x));
        differ_update(ls.drop_last(), i, x, b);
    }
}

proof fn differ_all(ls: Seq<bool>, b: bool)
    ensures
        differ(ls, b) <= ls.len(),
        differ(ls, b) == ls.len() ==> forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j] != b,
    decreases ls.len(),
{
    if ls.len() > 0 {
        differ_all(ls.drop_last(), b);
        assert forall|j: int| differ(ls, b) == ls.len() && 0 <= j < ls.len() implies #[trigger] ls[j] != b by {
            if j < ls.len() - 1 {
                assert(ls.drop_last()[j] != b);
            }
        }
    }
}

// BEGIN SPEC
proof fn inv_step(s: State, t: State, i: int)
    requires
        inv(s),
        step(s, t, i),
    ensures
        inv(t),
// END SPEC
{
    if s.pc[i] == 0 {
        differ_update(s.ls, i, !s.ls[i], s.sense);
        if s.count == s.ls.len() - 1 {
            // WHY: the count reached N, so every flag is the new sense; both the phase clause and
            // the new count (0) need that.
            differ_all(t.ls, s.sense);
            differ_none(t.ls, t.sense);
        }
    }
}

/* SKELETON · no_early_exit
  1. What you want is about t, the state after the step, but you are given inv(s), before it.
  2. inv(t) would be enough: its phase clause says that every phase[j] is t.ep or t.ep + 1, and
     that it is t.ep for a thread whose flag equals t.sense, such as i with t.pc[i] == 0.
  3. You have a lemma that gives inv(t). Call it.                                               W3
  Checkpoint (try it on a copy with tools/check-file <copy>). Without step 3: "postcondition not
  satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn no_early_exit(s: State, t: State, i: int)
    requires
        inv(s),
        step(s, t, i),
        t.pc[i] == 0,
    ensures
        forall|j: int| 0 <= j < t.phase.len() ==> #[trigger] t.phase[j] >= t.phase[i],
// END SPEC
{
    inv_step(s, t, i);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv has one clause about a recursive spec fn: count == differ(ls, sense). The other clauses are
    about single threads. So first prove facts about differ alone, each by induction (R1), then
    use them in the step where they are needed (R6). W1 and W2 have the same shape.
H2. Three lemmas about differ(ls, b):
      all entries equal b                 ==>  differ is 0                                (R1)
      one entry i becomes x               ==>  differ changes by at most one              (R2, W1)
      differ is ls.len(), the maximum     ==>  every entry is different from b            (R3, R4)
    inv_step: in the arrive case use the second with b = s.sense. When s.count == s.ls.len() - 1,
    use the third on t.ls with s.sense, then the first on t.ls with t.sense. The entries are bools,
    so "different from s.sense" is "equal to t.sense".
    no_early_exit: inv_step gives inv(t) (W3).
H3. proof fn differ_none(ls: Seq<bool>, b: bool)
        requires forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j] == b,
        ensures differ(ls, b) == 0,
    proof fn differ_update(ls: Seq<bool>, i: int, x: bool, b: bool)
        requires 0 <= i < ls.len(),
        ensures differ(ls.update(i, x), b) == differ(ls, b)
            - (if ls[i] != b { 1int } else { 0int }) + (if x != b { 1int } else { 0int }),
    proof fn differ_all(ls: Seq<bool>, b: bool)
        ensures differ(ls, b) <= ls.len(),
            differ(ls, b) == ls.len() ==> forall|j: int| 0 <= j < ls.len() ==> #[trigger] ls[j] != b,
    each with `decreases ls.len(),` and a recursive call on ls.drop_last(). The bodies have the
    shape of r1_all_zero, w1_total_after_update and r3_zero_total in guide.rs, in this order.
    With the three lemmas, inv_step is the case split in H2, with one call for each "use".
*/
