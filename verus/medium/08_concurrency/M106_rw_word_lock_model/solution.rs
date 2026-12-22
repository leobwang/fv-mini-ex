// M106 | Reader-writer lock on one atomic word | 15-20 min | counting invariant, recursive count spec, induction over Seq::update, spec transition system
// GOAL
//   A reader-writer lock lets many readers in together, or one writer alone. This one keeps its whole
//   shared state in one atomic word w: -1 while a writer holds the lock, and k >= 0 while k readers
//   do. The problem is a MODEL of it: nothing here runs, and every fn is spec or proof code. There
//   are N threads, for any N. pc[i] (the program counter) says where thread i is: 0 idle, 1 reading,
//   2 writing. A State is the pair (w, pc). `step(s, t, i)` says that one atomic action of thread i
//   turns the state s into the state t. The four actions are:
//     read_acquire    compare-and-swap w to w + 1, allowed when w >= 0
//     read_release    subtract 1 from w
//     write_acquire   compare-and-swap 0 to -1
//     write_release   store 0 in w
//   (A compare-and-swap writes the new value only if the word still holds the expected old one. One
//   that fails changes nothing, so it is not a step.)
//   The difficulty: w does not say WHO is inside, only how many. The given invariant `inv` ties the
//   word to the threads by counting: count(pc, x) is the number of threads i with pc[i] == x.
//   Prove that inv holds at the start (inv_init), that every step keeps it (inv_step), and that it
//   gives mutual exclusion (exclusion): while thread i writes, every other thread is idle.
//   You will need two lemmas of your own about count. Write them outside the spec regions.
//   Memory model: sequentially consistent (all threads see one common order of the actions), and each
//   action is indivisible. Safety only: nothing says that a waiting thread ever gets the lock. w is
//   an unbounded int; a real word must be wide enough for N readers.
//
// GUIDE
//   Entries R1–R4 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct State {
    pub w: int,  // the lock word: -1 = one writer inside, k >= 0 = k readers inside
    pub pc: Seq<int>,  // pc[i] is where thread i is: 0 idle, 1 reading, 2 writing
}

spec fn read_acquire(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 0
    &&& s.w >= 0
    &&& t.w == s.w + 1
    &&& t.pc == s.pc.update(i, 1)
}

spec fn read_release(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 1
    &&& t.w == s.w - 1
    &&& t.pc == s.pc.update(i, 0)
}

spec fn write_acquire(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 0
    &&& s.w == 0
    &&& t.w == -1
    &&& t.pc == s.pc.update(i, 2)
}

spec fn write_release(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 2
    &&& t.w == 0
    &&& t.pc == s.pc.update(i, 0)
}

// One atomic action of thread i turns s into t.
spec fn step(s: State, t: State, i: int) -> bool {
    &&& 0 <= i < s.pc.len()
    &&& {
        ||| read_acquire(s, t, i)
        ||| read_release(s, t, i)
        ||| write_acquire(s, t, i)
        ||| write_release(s, t, i)
    }
}

// The start: the lock is free and every thread is idle.
spec fn init(s: State) -> bool {
    &&& s.w == 0
    &&& forall|i: int| 0 <= i < s.pc.len() ==> s.pc[i] == 0
}

// How many threads i have pc[i] == x.
spec fn count(pc: Seq<int>, x: int) -> nat
    decreases pc.len(),
{
    if pc.len() == 0 { 0 } else { count(pc.drop_last(), x) + if pc.last() == x { 1nat } else { 0nat } }
}

// The invariant: the word agrees with the number of readers and writers.
spec fn inv(s: State) -> bool {
    &&& forall|i: int| 0 <= i < s.pc.len() ==> 0 <= #[trigger] s.pc[i] <= 2
    &&& s.w >= -1
    &&& s.w == -1 ==> count(s.pc, 2) == 1 && count(s.pc, 1) == 0
    &&& s.w >= 0 ==> count(s.pc, 1) == s.w && count(s.pc, 2) == 0
}
// END SPEC

/* SKELETON · inv_init
  1. Above the spec region write a helper lemma, a proof fn over any pc and x: if no entry of pc
     equals x, then count(pc, x) == 0. Prove it by induction: `decreases pc.len()`, and when pc is
     not empty, the lemma calls itself on pc.drop_last().                                       R1
  2. In the body, call it once per count that inv mentions: x = 1 and x = 2. At the start every
     pc[i] is 0, which gives the lemma's `requires`.                                            R1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without the lemma's call to itself: "postcondition not satisfied" on the lemma's ensures.
  Without its `decreases`: "recursive function must have a decreases clause".
  Without the `if pc.len() > 0` around that call: "could not prove termination" and
  "precondition not satisfied" at the call.
  Without the call for x = 1: "postcondition not satisfied" on `inv(s)`, with ✘ on
  `count(old(s).pc, 1) == old(s).w`. Without the one for x = 2: ✘ on `count(old(s).pc, 2) == 0`.
  (In the ✔/✘ tree, old(s) is just s.)
*/
proof fn count_none(pc: Seq<int>, x: int)
    requires
        forall|i: int| 0 <= i < pc.len() ==> pc[i] != x,
    ensures
        count(pc, x) == 0,
    decreases pc.len(),
{
    if pc.len() > 0 {
        count_none(pc.drop_last(), x);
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
    count_none(s.pc, 1);
    count_none(s.pc, 2);
}

/* SKELETON · inv_step
  1. Above the spec region write the main lemma, a proof fn over any pc, index i, new value y and x:
     what does count(pc.update(i, y), x) equal, in terms of count(pc, x), pc[i] and y? The old
     entry pc[i] leaves the count, the new one y enters it. It needs 0 <= i < pc.len().         W1
  2. Prove it by induction on pc.len(), in two cases:
       i is the last index: the update disappears in drop_last;                                 R2
       i is further left: drop_last and update change places, then the lemma calls itself.  R3, R1
  3. In the body, call it for x = 1 and for x = 2. The new entry is 1, 2 or 0, depending on the
     action, so read it from the next state: t.pc[i]. No case split is needed.              R4, W2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without either `=~=` assert, or without the lemma's call to itself: "postcondition not satisfied"
  on the lemma's ensures. Without its `requires`: "assertion failed" on both `=~=` asserts, and
  "could not prove termination" at the lemma's call to itself.
  In the body, without the call for x = 1: "postcondition not satisfied" on `inv(t)`, with ✘ on
  `old(t).w >= 0 - 1` and three count lines. Without the one for x = 2: the same error, with ✘ on
  `count(old(t).pc, 2) == 1` and two more. With literals as new values (1 in the call for x = 1,
  2 in the call for x = 2): the same error again.
*/
proof fn count_update(pc: Seq<int>, i: int, y: int, x: int)
    requires
        0 <= i < pc.len(),
    ensures
        count(pc.update(i, y), x) == count(pc, x) - (if pc[i] == x { 1int } else { 0 }) + (if y == x { 1int } else { 0 }),
    decreases pc.len(),
{
    if i == pc.len() - 1 {
        assert(pc.update(i, y).drop_last() =~= pc.drop_last());
    } else {
        assert(pc.update(i, y).drop_last() =~= pc.drop_last().update(i, y));
        count_update(pc.drop_last(), i, y, x);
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
    count_update(s.pc, i, t.pc[i], 1);
    count_update(s.pc, i, t.pc[i], 2);
}

/* SKELETON · exclusion
  No new lemma: use the one from inv_step. inv allows pc[j] to be 0, 1 or 2, so rule out 1 and 2.
  1. Thread i writes, so count(pc, 2) >= 1. The lemma shows it when you let i go idle: the count
     after the update is a nat, so it is >= 0. By inv, now w == -1, there is exactly one writer
     and no reader.                                                                             W3
  2. pc[j] == 2 is impossible: let j go idle too, starting from the pc in which i already is idle.
     Two entries equal to 2 would have left the count.                                          W3
  3. pc[j] == 1 is impossible: let j go idle and look at the readers, x = 1.                    W3
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  Without any one of the three calls, or with the call of step 2 made on s.pc instead of the updated
  pc: "postcondition not satisfied" on `s.pc[j] == 0`.
*/
// BEGIN SPEC
proof fn exclusion(s: State, i: int, j: int)
    requires
        inv(s),
        0 <= i < s.pc.len(),
        0 <= j < s.pc.len(),
        i != j,
        s.pc[i] == 2,
    ensures
        s.pc[j] == 0,
// END SPEC
{
    count_update(s.pc, i, 0, 2);
    count_update(s.pc.update(i, 0), j, 0, 2);
    count_update(s.pc, j, 0, 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv talks about pc only through count, and count is recursive. So every proof here needs facts
    about count that only induction gives: its value when nobody matches (R1), and its change when
    one entry of pc changes (W1).
H2. Two lemmas are enough. (a) No entry equals x ==> the count is 0. (b) After pc.update(i, y) the
    count is the old one, minus 1 if pc[i] == x, plus 1 if y == x. Prove (b) like W1: case split
    on i == pc.len() - 1, one =~= about drop_last in each case (R2, R3), and the call for the
    shorter sequence. inv_step is (b) twice, as in W2; exclusion is (b) three times, as in W3.
H3. proof fn count_update(pc: Seq<int>, i: int, y: int, x: int)
        requires 0 <= i < pc.len(),
        ensures count(pc.update(i, y), x) == count(pc, x)
            - (if pc[i] == x { 1int } else { 0 }) + (if y == x { 1int } else { 0 }),
        decreases pc.len(),
    inv_step:   count_update(s.pc, i, t.pc[i], 1);  and the same with 2.
    exclusion:  count_update(s.pc, i, 0, 2);  count_update(s.pc.update(i, 0), j, 0, 2);
                count_update(s.pc, j, 0, 1);
*/
