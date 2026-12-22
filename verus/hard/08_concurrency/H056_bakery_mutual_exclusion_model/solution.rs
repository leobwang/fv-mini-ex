// H056 | Lamport's bakery for three threads | 45-75 min | spec transition system, learner-found inductive invariant, facts about ordered pairs of threads, lexicographic order, loop counters in an invariant, trigger choice, induction over a trace, milestones
// GOAL
//   Lamport's bakery algorithm lets one thread at a time into a critical section, with loads and
//   stores only (no fetch_add, no compare-and-swap). Like a customer in a bakery, a thread takes a
//   number larger than all the numbers that it sees, and the smallest number goes first. Two
//   threads can take the same number, because they may look at the same time. Then the smaller
//   thread id goes first. Shared: choosing[i] and num[i], which only thread i writes (num[i] is 0
//   while i has no number). Thread i, one of the threads 0, 1, 2, runs
//       choosing[i] = true;  m = 0;
//       for k in 0..3 { m = max(m, num[k]); }
//       num[i] = m + 1;
//       choosing[i] = false;
//       for k in 0..3 {
//           while choosing[k] { }
//           while num[k] != 0 && (num[k], k) is before (num[i], i) { }
//       }
//       <critical section>
//       num[i] = 0;
//   This is a proof about a MODEL of that code, with no executable code. A State holds the shared
//   choosing and num, and for each thread i its place in the code pc[i] (0 to 5, see State) and its
//   private variables k[i] (the counter of both loops) and m[i]. init(s) says that s is a start
//   state. before(a, i, b, j) says that number a of thread i goes before number b of thread j.
//   step(s, t, i) says that one atomic action of thread i leads from s to t; each action touches at
//   most one shared variable, so the three loads of the first loop are three steps, and the other
//   threads can act in between. valid_trace(tr, who) says that tr is a run: tr[0] is a start state,
//   and thread who[n] takes the step from tr[n] to tr[n + 1].
//   Prove bakery_safe: the last state of every run is safe, that is, at most one thread is in the
//   critical section. (The first n states of a run, n >= 1, are a run too, so this covers every
//   state.) You write the invariant inv, a statement that holds in every state a run can reach. The
//   theorem does not mention it, so any inv that carries the proof is a correct one. The four
//   MILESTONEs are its three obligations (inv_init, inv_step, inv_safe) and the induction inv_at.
//   Memory model: sequentially consistent (one action at a time, seen by all threads at once).
//   Safety only: nothing here says that a waiting thread ever gets in. Simplifications: numbers are
//   unbounded, a load that keeps a while loop waiting changes nothing, so it is not a step, and a
//   thread that rereads its own num[i] does so in the same step as the load of num[k].
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and bakery_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct State {
    pub choosing: Seq<bool>,  // shared: thread i is choosing a number
    pub num: Seq<nat>,        // shared: the number of thread i, 0 for none
    // pc[i]: 0 outside, 1 in the first loop (looking at the numbers), 2 has stored its number,
    //        3 in the second loop, at `while choosing[k]` (or done with the loop, if k[i] == 3),
    //        4 in the second loop, at `while num[k] != 0 && ..`, 5 critical
    pub pc: Seq<int>,
    pub k: Seq<int>,          // private: the loop counter k of thread i
    pub m: Seq<nat>,          // private: the largest number that thread i has seen so far
}

// Three threads, all outside. k and m start with arbitrary values.
spec fn init(s: State) -> bool {
    &&& s.choosing.len() == 3 && s.num.len() == 3
    &&& s.pc.len() == 3 && s.k.len() == 3 && s.m.len() == 3
    &&& forall|i: int| 0 <= i < 3 ==> #[trigger] s.pc[i] == 0 && !s.choosing[i] && s.num[i] == 0
}

// Number a of thread i goes before number b of thread j: the smaller number, then the smaller id.
spec fn before(a: nat, i: int, b: nat, j: int) -> bool {
    a < b || (a == b && i < j)
}

// choosing[i] = true;  m = 0;  k = 0
spec fn start(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 0
    &&& t == State {
        choosing: s.choosing.update(i, true),
        m: s.m.update(i, 0),
        k: s.k.update(i, 0),
        pc: s.pc.update(i, 1),
        ..s
    }
}

// one pass of the first loop: m = max(m, num[k])
spec fn read(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 1 && s.k[i] < 3
    &&& t == State {
        m: s.m.update(i, if s.num[s.k[i]] > s.m[i] { s.num[s.k[i]] } else { s.m[i] }),
        k: s.k.update(i, s.k[i] + 1),
        ..s
    }
}

// after the first loop: num[i] = m + 1
spec fn number(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 1 && s.k[i] == 3
    &&& t == State { num: s.num.update(i, s.m[i] + 1), pc: s.pc.update(i, 2), ..s }
}

// choosing[i] = false;  k = 0
spec fn chosen(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 2
    &&& t == State {
        choosing: s.choosing.update(i, false),
        k: s.k.update(i, 0),
        pc: s.pc.update(i, 3),
        ..s
    }
}

// the loop `while choosing[k]` loads false and ends
spec fn see_chosen(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 3 && s.k[i] < 3
    &&& !s.choosing[s.k[i]]
    &&& t == State { pc: s.pc.update(i, 4), ..s }
}

// the loop `while num[k] != 0 && ..` ends: thread k has no number, or does not go before thread i
spec fn pass(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 4
    &&& s.num[s.k[i]] == 0 || !before(s.num[s.k[i]], s.k[i], s.num[i], i)
    &&& t == State { k: s.k.update(i, s.k[i] + 1), pc: s.pc.update(i, 3), ..s }
}

// after the second loop: into the critical section
spec fn enter(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 3 && s.k[i] == 3
    &&& t == State { pc: s.pc.update(i, 5), ..s }
}

// num[i] = 0
spec fn leave(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 5
    &&& t == State { num: s.num.update(i, 0), pc: s.pc.update(i, 0), ..s }
}

// One atomic action of thread i turns s into t.
spec fn step(s: State, t: State, i: int) -> bool {
    &&& 0 <= i < 3
    &&& start(s, t, i) || read(s, t, i) || number(s, t, i) || chosen(s, t, i)
        || see_chosen(s, t, i) || pass(s, t, i) || enter(s, t, i) || leave(s, t, i)
}

// A run: tr[0] is a start state, and thread who[n] takes the step from tr[n] to tr[n + 1].
spec fn valid_trace(tr: Seq<State>, who: Seq<int>) -> bool {
    &&& tr.len() == who.len() + 1
    &&& init(tr[0])
    &&& forall|n: int| 0 <= n < who.len() ==> step(tr[n], tr[n + 1], #[trigger] who[n])
}

// At most one thread is in the critical section.
spec fn safe(s: State) -> bool {
    forall|i: int, j: int|
        0 <= i < 3 && 0 <= j < 3 && #[trigger] s.pc[i] == 5 && #[trigger] s.pc[j] == 5 ==> i == j
}
// END SPEC

/* SKELETON · inv
  Write one `&&&` line per fact, with a comment that names its role. Start with what safe needs, read
  which milestone fails, and ask which old state, allowed by inv but reached by no run, breaks it
  (R1). The solution has five facts. The formulas are yours:
    1. Sizes: every sequence has an entry for each of the three threads.                        W2
    2. The flag: at which places of the code choosing[i] is true, and that it is false at
       all others.                                                                              W2
    3. The number: at which places num[i] is not 0, and that it is 0 at all others.             W2
    4. Every pair of different threads i, j, when i is done with j (its second loop has gone past
       j, or has ended) and j has stored a number: who goes first? This is what safe needs: two
       critical threads would each go before the other.                                 R2, R3, R4
    5. Every pair, when j is still in its first loop: j will store m[j] + 1 later, and fact 4 must
       hold then. Which comparison of num[i] and m[j] guarantees that? It can only be true when
       j's loop has already looked at num[i], and when i has already looked at a certain
       shared variable of j. Find both conditions.                                          W1, R3
  Facts 2 and 3 are true in both directions, "at these places" and "false (or 0) at all others",
  but the proof uses only one direction of each. Which one?
  "i is done with j" is worth a small spec fn of your own, above inv. Put #[trigger] on s.pc[i] and
  on s.pc[j] in both pair facts: Verus would pick a call of a spec fn, before(..) or your own, and
  that is a bad trigger here.                                                                   R5
  Checkpoints (try them on a copy of your own problem.rs, once it verifies, with
  tools/check-file <copy>). Each error is "postcondition not satisfied" on the ensures of the fn
  named, and nothing else fails.
    inv = true: inv_safe. inv = false: inv_init. inv = safe(s): inv_step.
    Without fact 1: inv_step, ✘ on facts 2 and 3.
    Without fact 2: inv_step, ✘ on fact 5. Without fact 3: inv_step, ✘ on fact 4.
    Fact 2 or fact 3 with only the direction that the proof does not use: the same two errors.
    Without fact 4: inv_safe. Without fact 5: inv_step, ✘ on fact 4.
    Fact 4 only for a critical i: inv_step, ✘ on fact 4.
    Fact 4 with num[i] < num[j] (no ties): inv_step, ✘ on it. With num[i] <= num[j]: inv_safe.
    Fact 5 without either of its two conditions, or with < in place of <=: inv_step, ✘ on fact 5.
    Fact 5 only for an i that is done with j: inv_step, ✘ on fact 5 (that is too late).
    Without the #[trigger]s in facts 4 and 5, when "done with j" and fact 5's condition on i are spec
    fns: inv_step, ✘ on facts 4 and 5, and inv_safe as well. When both are written out and only
    before(..) is a call: inv_safe. When before is written out too, inv verifies without them.
*/
// i is done with j: its second loop has gone past j (or has ended).
spec fn passed(s: State, i: int, j: int) -> bool {
    s.pc[i] == 5 || (3 <= s.pc[i] <= 4 && j < s.k[i])
}

// i has seen choosing[j] == false in its second loop.
spec fn checked(s: State, i: int, j: int) -> bool {
    passed(s, i, j) || (s.pc[i] == 4 && j == s.k[i])
}

spec fn inv(s: State) -> bool {
    // sizes: an update at i < 3 is inside every sequence
    &&& s.choosing.len() == 3 && s.num.len() == 3
    &&& s.pc.len() == 3 && s.k.len() == 3 && s.m.len() == 3
    // what the two shared variables of thread i say about its place in the code
    &&& forall|i: int| 0 <= i < 3 ==> (s.choosing[i] <==> 1 <= #[trigger] s.pc[i] <= 2)
    &&& forall|i: int| 0 <= i < 3 ==> (s.num[i] != 0 <==> #[trigger] s.pc[i] >= 2)
    // i is done with j, and j has a number: i goes first
    &&& forall|i: int, j: int|
        0 <= i < 3 && 0 <= j < 3 && i != j && #[trigger] s.pc[i] >= 3 && #[trigger] s.pc[j] >= 2
            && passed(s, i, j) ==> before(s.num[i], i, s.num[j], j)
    // WHY: j may be about to store a number; if it has looked at num[i], that number will be larger
    &&& forall|i: int, j: int|
        0 <= i < 3 && 0 <= j < 3 && i != j && #[trigger] s.pc[i] >= 3 && #[trigger] s.pc[j] == 1
            && checked(s, i, j) && i < s.k[j] ==> s.num[i] <= s.m[j]
}

// MILESTONE (optional: change or delete)
// Obligation 1: every start state satisfies inv.
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step of any thread keeps inv.
proof fn inv_step(s: State, t: State, i: int)
    requires
        inv(s),
        step(s, t, i),
    ensures
        inv(t),
{
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safe.
proof fn inv_safe(s: State)
    requires
        inv(s),
    ensures
        safe(s),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds in every state of a run.
proof fn inv_at(tr: Seq<State>, who: Seq<int>, n: int)
    requires
        valid_trace(tr, who),
        0 <= n < tr.len(),
    ensures
        inv(tr[n]),
    decreases n,
{
    if n == 0 {
        inv_init(tr[0]);
    } else {
        inv_at(tr, who, n - 1);
        inv_step(tr[n - 1], tr[n], who[n - 1]);
    }
}

/* SKELETON · bakery_safe
  1. inv_init, inv_step and inv_safe need no proof text once inv has the facts above: Verus tries
     every action by itself. If one of them fails, inv is what to repair.                   R1, W2
  2. inv_at(tr, who, n): induction on n. For n == 0 the state is a start state. For n > 0 call
     inv_at at n - 1, then inv_step for the step that who[n - 1] took.                      R6, W3
  3. bakery_safe: inv_at at the last index, tr.len() - 1, then inv_safe.                        W3
  Checkpoints (try them on a copy of your own problem.rs, once it verifies, with
  tools/check-file <copy>).
    inv_at without the call at n - 1: "precondition not satisfied" at the inv_step call.
    Without the inv_step call: "postcondition not satisfied" on inv(tr[n]).
    Without the `if`: "could not prove termination" and "precondition not satisfied" at the call at
    n - 1.
    bakery_safe with an empty body: "postcondition not satisfied" on safe(tr.last()).
    The inv_init and inv_safe calls can be left out: Verus unfolds init, inv and safe there anyway.
*/
// BEGIN SPEC
proof fn bakery_safe(tr: Seq<State>, who: Seq<int>)
    requires
        valid_trace(tr, who),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_at(tr, who, tr.len() - 1);
    inv_safe(tr.last());
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two critical threads are each done with the other, so each would have to go before the other, and
    that is impossible (R4). So inv needs "whoever is done with j goes before j", for every i and j
    (R2). Then ask what thread j can do to break that: only its store num[j] = m[j] + 1. What must be
    known about m[j] just before that store (W1)?
H2. choosing[i] is true exactly at pc 1 and 2, and num[i] != 0 exactly from pc 2 on (W2). i is done with
    j: pc[i] == 5, or pc[i] is 3 or 4 and j < k[i] (R3). Fact 4: then, if pc[j] >= 2, before says that i
    goes first (R4). Fact 5: if pc[j] == 1 and i < k[j], so that j has read num[i], then
    num[i] <= m[j]. It holds from the moment when i has seen choosing[j] == false: i is done with j, or
    pc[i] == 4 and j == k[i]. Triggers: #[trigger] s.pc[i] and #[trigger] s.pc[j] (R5). inv_at is W3.
H3. passed(s, i, j):   s.pc[i] == 5 || (3 <= s.pc[i] <= 4 && j < s.k[i])
    checked(s, i, j):  passed(s, i, j) || (s.pc[i] == 4 && j == s.k[i])
    inv: the five lengths are 3, then
    &&& forall|i: int| 0 <= i < 3 ==> (s.choosing[i] <==> 1 <= #[trigger] s.pc[i] <= 2)
    &&& forall|i: int| 0 <= i < 3 ==> (s.num[i] != 0 <==> #[trigger] s.pc[i] >= 2)
    &&& forall|i: int, j: int| 0 <= i < 3 && 0 <= j < 3 && i != j && #[trigger] s.pc[i] >= 3
            && #[trigger] s.pc[j] >= 2 && passed(s, i, j) ==> before(s.num[i], i, s.num[j], j)
    (one direction is enough in these two: from the place pc[i] to the variable)
    and in the same form, for s.pc[j] == 1 && checked(s, i, j) && i < s.k[j]: s.num[i] <= s.m[j].
    inv_at: if n == 0 { inv_init(tr[0]); } else { <itself at n - 1>; <inv_step for that step> }
*/
