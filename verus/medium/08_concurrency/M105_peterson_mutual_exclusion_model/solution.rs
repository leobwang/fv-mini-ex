// M105 | Peterson's algorithm: find the invariant | 10-15 min | spec transition system, inductive invariant, strengthening, Seq::update, struct update ..s, forall with #[trigger]
// GOAL
//   Peterson's algorithm lets two threads, 0 and 1, share a critical section (code that at most
//   one of them may run at a time) using only reads and writes of three shared variables: flag[0]
//   and flag[1] ("thread i wants to go in") and turn (whose turn it is if both want to). Thread i,
//   with 1 - i the other thread, runs
//       flag[i] = true;  turn = 1 - i;  wait until !flag[1 - i] || turn == i;
//       <critical section>;  flag[i] = false;
//   Here it is a model, with no executable code. A State holds the shared variables and, in pc[i]
//   (program counter), how far thread i has got: 0 outside, 1 flag raised, 2 waiting, 3 critical.
//   init(s) says that s is a start state. step(s, t, i) says that one atomic action of thread i
//   leads from state s to state t. The threads' actions interleave in any order.
//   Write inv(s), a statement that holds in every state a run can reach. Three frozen theorems
//   check it: inv_init (it holds at the start), inv_step (every step keeps it) and mutex (it
//   implies that the threads are not both critical). By induction on the number of steps they give
//   mutual exclusion in every reachable state, whatever inv you find: an inv that passes all three
//   is a correct answer. Verus proves the theorems by itself once inv is strong enough and its
//   foralls have usable triggers.
//   Memory model: sequentially consistent (one read or write at a time, seen by both threads at
//   once). One simplification: the end of the wait reads flag[1 - i] and turn in a single step.
//   This loses no run. Either read is enough to go in, so real code that reads them one after the
//   other enters on one of the two reads, and at that moment the step's condition is true; a read
//   that does not let the thread in changes no shared variable.
//   Safety only: nothing here says that a waiting thread ever gets in.
//
// GUIDE
//   Entries R1–R5 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct State {
    flag: Seq<bool>,  // flag[i]: thread i wants to go in
    turn: int,        // the thread that goes first if both want to
    pc: Seq<int>,     // pc[i]: 0 outside, 1 flag raised, 2 waiting, 3 critical
}

spec fn init(s: State) -> bool {
    &&& s.flag == seq![false, false]
    &&& s.turn == 0 || s.turn == 1
    &&& s.pc == seq![0int, 0int]
}

// One atomic action of thread i; `..s` keeps every field that is not named.
spec fn step(s: State, t: State, i: int) -> bool {
    &&& i == 0 || i == 1
    &&& {
        // flag[i] = true
        ||| s.pc[i] == 0 && t == State { flag: s.flag.update(i, true), pc: s.pc.update(i, 1), ..s }
        // turn = 1 - i
        ||| s.pc[i] == 1 && t == State { turn: 1 - i, pc: s.pc.update(i, 2), ..s }
        // the wait ends: the other thread does not want to go in, or it is i's turn
        ||| s.pc[i] == 2 && (!s.flag[1 - i] || s.turn == i) && t == State { pc: s.pc.update(i, 3), ..s }
        // leave: flag[i] = false
        ||| s.pc[i] == 3 && t == State { flag: s.flag.update(i, false), pc: s.pc.update(i, 0), ..s }
    }
}
// END SPEC

/* SKELETON · inv
  First read the four actions of `step`: each names the fields it changes, and `..s` keeps the
  rest (R1). All four move pc[i]; note which ones also write flag[i] or turn.
  Then write one `&&&` line per fact. Start with the property that mutex needs, read which
  theorem fails, and add the missing fact about the old state (R3, W2). The solution has three
  facts; their roles are below, the formulas are yours:
    1. Sizes: both sequences have an entry for each thread. Without it the entry that
       `update` writes is not known.                                                         R2
    2. What flag[i] must be, given how far thread i has got. One forall over the threads.       R4
    3. The tie-break: suppose thread i is critical and the other thread is already past its
       write to turn (waiting, or critical itself). Whose turn is it? Look at what the wait
       allows, and at which thread wrote turn last. This is also the fact that mutex follows
       from.                                                                                R4, W1
  More facts that are true and kept are harmless (the range of pc, or of turn).
  The theorems are frozen. To look inside a failing one, write your own copy of it below them,
  with one more `requires` that picks a single action: s.pc[i] == 0, 1, 2 or 3 (R5).
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Each error is "postcondition
  not satisfied", under the theorem named:
    inv = true: mutex. inv = false: inv_init.
    Fact 1 and mutex's own property, nothing else: inv_step, ✘ on that property.
    Without fact 1: inv_step, ✘ on facts 2 and 3. Without fact 2: inv_step, ✘ on fact 3.
    Without fact 3: mutex only (facts 1 and 2 are kept, but do not exclude anything).
    With fact 3 for a critical thread i whatever the other one does: inv_step, ✘ on fact 3.
    With fact 3 only for an other thread that is waiting: mutex only.
  Fact 3 as a forall without #[trigger]: "Could not automatically infer triggers for this
  quantifier" (R4). With #[trigger] on s.pc[1 - i] in place of s.pc[i]: mutex only, although
  the fact itself is the right one (R4).
*/
// BEGIN SPEC
spec fn inv(s: State) -> bool
// END SPEC
{
    &&& s.flag.len() == 2 && s.pc.len() == 2
    // a thread that is not outside has its flag up
    &&& forall|i: int| 0 <= i < 2 && #[trigger] s.pc[i] >= 1 ==> s.flag[i]
    // WHY: thread i got in on turn == i, or before the other one wrote turn (and it wrote i)
    &&& forall|i: int| 0 <= i < 2 && #[trigger] s.pc[i] == 3 && s.pc[1 - i] >= 2 ==> s.turn == i
}

// BEGIN SPEC
// inv holds in every start state.
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// Every step of either thread keeps inv.
proof fn inv_step(s: State, t: State, i: int)
    requires
        inv(s),
        step(s, t, i),
    ensures
        inv(t),
{
}

// inv implies mutual exclusion.
proof fn mutex(s: State)
    requires
        inv(s),
    ensures
        !(s.pc[0] == 3 && s.pc[1] == 3),
{
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "Not both critical" alone is true but not kept by steps: from s, the verifier may pick any
    state that inv allows, also one no run reaches (R3). Ask what is true of flag and turn in a
    state where thread i is critical and the other thread is about to enter.
H2. Three facts: both sequences have length 2 (R2); a thread that is not outside has its flag up
    (R4, like W2's link to busy); if thread i is critical and the other thread is waiting or
    critical, it is i's turn (like W1's link to the baton, but with a condition on both threads).
    Two critical threads would then need turn == 0 and turn == 1.
H3. The tie-break, fact 3 of the SKELETON (R4):
        &&& forall|i: int| 0 <= i < 2 && #[trigger] s.pc[i] == 3 && s.pc[1 - i] >= 2 ==> s.turn == i
    Fact 2 is a forall of the same shape, with a condition on s.pc[i] alone. Fact 1 is a plain
    `&&&` line with the two lengths.
*/
