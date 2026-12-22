// H049 | Ticket lock model: exclusion and FIFO entry | 30-60 min | spec transition system with N threads, learner-found inductive invariant, ghost history sequences, prefix with =~=, induction over a trace, induction over an interval of a trace, milestones
// GOAL
//   A ticket lock lets one thread at a time into a critical section, in the order of arrival. Its
//   shared state is two counters, next (the next ticket to hand out) and serving (the ticket that
//   may go in). Every thread runs
//       my = next.fetch_add(1);  while serving.load() != my { }
//       <critical section>
//       seen = serving.load();  serving.store(seen + 1);
//   (fetch_add adds 1 and returns the old value, in one indivisible action.) The release is a load
//   and then a store, two separate actions, as in real ticket locks: it is correct only because
//   nobody else writes serving in between, and that is a consequence of the exclusion you prove.
//   This is a proof about a MODEL of that code, with no executable code. A State holds the two
//   counters, one entry per thread in pc, my and seen, and two ghost lists (bookkeeping that the
//   code does not have). pc[i] says where thread i is: 0 outside, 1 waiting, 2 critical, 3
//   releasing (it has loaded serving, not stored yet). taken[k] is the thread that drew ticket k,
//   and entered lists the threads in the order in which they went in. init(s) says that s is a
//   start state, with any number of threads. step(s, t, i) says that one atomic action of thread i
//   leads from s to t. valid_trace(tr, who) says that tr is a run: tr[0] is a start state, and
//   thread who[k] takes the step from tr[k] to tr[k + 1].
//   Prove two theorems about every run:
//   1. lock_safe: its last state is safe. That is, at most one thread is critical or releasing, and
//      entered is a prefix of taken: the threads went in exactly in ticket order. (The first
//      k states of a run, k >= 1, are a run too, so this covers every state.)
//   2. no_overtaking, FIFO without ghost lists: if thread i waits in every state from a to b, and
//      thread j is outside in state a, then j is not in at b. Whoever comes after i stays behind i.
//   You write the invariant inv, a statement that holds in every state a run can reach. The
//   theorems do not mention it, so any inv that carries the proofs is a correct one. The four
//   MILESTONEs are its three obligations (inv_init, inv_step, inv_safe) and the induction inv_at.
//   For no_overtaking you also need a lemma of your own.
//   Memory model: sequentially consistent (one action at a time, seen by all threads at once).
//   Safety only: nothing here says that a waiting thread ever gets in. Simplifications: tickets are
//   unbounded (a real counter wraps around), and a load of the spin loop that does not find my
//   changes nothing, so it is not a step.
//
// GUIDE
//   Entries R1–R6 and W1–W3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv, lock_safe and no_overtaking below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct State {
    pub next: nat,          // shared: the next ticket to hand out
    pub serving: nat,       // shared: the ticket that may go in
    pub pc: Seq<int>,       // pc[i]: 0 outside, 1 waiting, 2 critical, 3 releasing
    pub my: Seq<nat>,       // my[i]: the ticket thread i drew last
    pub seen: Seq<nat>,     // seen[i]: what thread i's load in the release returned
    pub taken: Seq<int>,    // ghost: taken[k] is the thread that drew ticket k
    pub entered: Seq<int>,  // ghost: the threads that went in, in order
}

// N = pc.len() threads, all outside. my and seen start with arbitrary values.
spec fn init(s: State) -> bool {
    &&& s.next == 0 && s.serving == 0
    &&& s.my.len() == s.pc.len() && s.seen.len() == s.pc.len()
    &&& forall|i: int| 0 <= i < s.pc.len() ==> #[trigger] s.pc[i] == 0
    &&& s.taken == Seq::<int>::empty() && s.entered == Seq::<int>::empty()
}

// my = next.fetch_add(1)
spec fn draw(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 0
    &&& t == State {
        next: s.next + 1,
        my: s.my.update(i, s.next),
        pc: s.pc.update(i, 1),
        taken: s.taken.push(i),
        ..s
    }
}

// the spin loop loads serving, finds my, and ends
spec fn enter(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 1
    &&& s.serving == s.my[i]
    &&& t == State { pc: s.pc.update(i, 2), entered: s.entered.push(i), ..s }
}

// seen = serving.load()
spec fn load(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 2
    &&& t == State { seen: s.seen.update(i, s.serving), pc: s.pc.update(i, 3), ..s }
}

// serving.store(seen + 1)
spec fn store(s: State, t: State, i: int) -> bool {
    &&& s.pc[i] == 3
    &&& t == State { serving: s.seen[i] + 1, pc: s.pc.update(i, 0), ..s }
}

// One atomic action of thread i turns s into t.
spec fn step(s: State, t: State, i: int) -> bool {
    0 <= i < s.pc.len() && (draw(s, t, i) || enter(s, t, i) || load(s, t, i) || store(s, t, i))
}

// A run: tr[0] is a start state, and thread who[k] takes the step from tr[k] to tr[k + 1].
spec fn valid_trace(tr: Seq<State>, who: Seq<int>) -> bool {
    &&& tr.len() == who.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < who.len() ==> step(tr[k], tr[k + 1], #[trigger] who[k])
}

spec fn safe(s: State) -> bool {
    // exclusion: at most one thread is past its wait
    &&& forall|i: int, j: int|
        0 <= i < s.pc.len() && 0 <= j < s.pc.len() && #[trigger] s.pc[i] >= 2 && #[trigger] s.pc[j] >= 2 ==> i == j
    // FIFO: the threads went in in ticket order
    &&& s.entered.len() <= s.taken.len()
    &&& s.entered == s.taken.take(s.entered.len() as int)
}
// END SPEC

/* SKELETON · inv
  Write one `&&&` line per fact, with a comment that names its role. Start with what safe needs, read
  which milestone fails, and ask which old state, allowed by inv but reached by no run, breaks it
  (R1, W1). A step changes the entries of one thread and the shared counters, and every other
  thread's facts must survive that (R3). The solution has the facts below. The formulas are yours:
    1. Sizes: my and seen have an entry for every thread.                                       R3
    2. The histories against the counters: how long taken is, and between which two counters
       the length of entered lies.                                                              R1
    3. FIFO: entered is a prefix of taken. Write this equation with =~=, not ==.                R2
    4. Every thread that holds a ticket (waiting, critical or releasing): its ticket has been
       drawn, and the history says whose it is. So two threads never hold the same ticket, and no
       fact about pairs of threads is needed.                                                   R4
    5. A waiting thread: its ticket has not been used to go in yet. Compare it with the length of
       entered. (Comparing it with serving is true too, but too weak.)                          W1
    6. A critical or releasing thread: what its ticket is, and what the length of entered is,
       both in terms of serving. This is what keeps everybody else out until the store.         W1
    7. A releasing thread: the value it loaded is still right.                                  W1
  Checkpoints (try them on a copy of solution.rs with tools/check-file <copy>). Each error is
  "postcondition not satisfied" on the ensures of the fn named. "Only" means that nothing else fails.
    inv = true: inv_safe fails, and so do no_overtaking and its lemma. inv = false: inv_init only.
    inv = safe(s): inv_step, ✘ on all three parts of safe. inv_init, no_overtaking and its lemma
    fail too.
    Without fact 1: inv_step, ✘ on facts 4, 5 and 7, and the lemma of no_overtaking.
    Without the length of taken: inv_step, ✘ on facts 3 and 4, and inv_safe.
    Without the upper bound on the length of entered: inv_step, ✘ on facts 3 and 5, and inv_safe.
    Without the lower one: inv_step only, ✘ on facts 3, 5 and 6.
    Without fact 3: inv_safe only. With == in fact 3: inv_init and inv_step, ✘ on fact 3.
    Without "the history says whose it is": inv_step, ✘ on facts 3, 5 and 6, and inv_safe, ✘ `i == j`.
    Fact 4 only for waiting threads: inv_step, ✘ on fact 6, and inv_safe, ✘ `i == j`.
    Without fact 5: inv_step, ✘ on facts 2, 3 and 6, and no_overtaking.
    Fact 5 with serving in place of the length of entered: inv_step only, ✘ on facts 2, 3 and 6.
    Without fact 6: inv_step, ✘ on facts 2 and 7, inv_safe, ✘ `i == j`, and no_overtaking.
    Fact 6 only for critical threads: inv_step, ✘ on facts 2, 6 and 7, inv_safe, ✘ `i == j`, and
    no_overtaking.
    Without fact 7: inv_step only, ✘ on fact 2 (the store could then set serving to anything).
*/
spec fn inv(s: State) -> bool {
    // sizes: an update at i < pc.len() is inside my and seen
    &&& s.my.len() == s.pc.len() && s.seen.len() == s.pc.len()
    // the histories against the counters
    &&& s.taken.len() == s.next
    &&& s.serving <= s.entered.len() <= s.next
    &&& s.entered =~= s.taken.take(s.entered.len() as int)
    // a thread that holds a ticket is the one recorded for it
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] >= 1 ==>
            s.my[i] < s.next && s.taken[s.my[i] as int] == i
    // a waiting thread's ticket has not been used
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] == 1 ==> s.entered.len() <= s.my[i]
    // WHY: entered.len() == serving + 1 blocks everyone else until the store
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] >= 2 ==>
            s.my[i] == s.serving && s.entered.len() == s.serving + 1
    // only the holder writes serving, so its copy is still right
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] == 3 ==> s.seen[i] == s.serving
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
proof fn inv_at(tr: Seq<State>, who: Seq<int>, k: int)
    requires
        valid_trace(tr, who),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
{
    if k == 0 {
        inv_init(tr[0]);
    } else {
        inv_at(tr, who, k - 1);
        inv_step(tr[k - 1], tr[k], who[k - 1]);
    }
}

/* SKELETON · lock_safe
  1. inv_init, inv_step and inv_safe need no proof text once inv has the facts above: Verus tries
     every action by itself. If one of them fails, inv is what to repair.                       W1
  2. inv_at(tr, who, k): induction on k. For k == 0 the state is a start state. For k > 0 call
     inv_at at k - 1, then inv_step for the step that who[k - 1] took.                      R5, W2
  3. lock_safe: inv_at at the last index, tr.len() - 1, then inv_safe.                          W2
  Checkpoints (try them on a copy of solution.rs with tools/check-file <copy>).
    inv_at without the call at k - 1: "precondition not satisfied" at the inv_step call.
    Without the inv_step call: "postcondition not satisfied" on inv(tr[k]).
    Without the `if`: "could not prove termination" and "precondition not satisfied" at the call at
    k - 1.
    lock_safe with an empty body: "postcondition not satisfied" on safe(tr.last()).
    The inv_init and inv_safe calls can be left out: Verus unfolds init, inv and safe there anyway.
*/
// BEGIN SPEC
proof fn lock_safe(tr: Seq<State>, who: Seq<int>)
    requires
        valid_trace(tr, who),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_at(tr, who, tr.len() - 1);
    inv_safe(tr.last());
}

// While i waits, j is outside or holds a later ticket than i's.
proof fn stays_behind(tr: Seq<State>, who: Seq<int>, a: int, b: int, i: int, j: int)
    requires
        valid_trace(tr, who),
        0 <= a <= b < tr.len(),
        0 <= i < tr[a].pc.len(),
        0 <= j < tr[a].pc.len(),
        forall|k: int| a <= k <= b ==> (#[trigger] tr[k]).pc[i] == 1,
        tr[a].pc[j] == 0,
    ensures
        tr[b].pc.len() == tr[a].pc.len(),
        tr[b].pc[j] == 0 || tr[b].my[j] > tr[b].my[i],
    decreases b - a,
{
    if a < b {
        stays_behind(tr, who, a, b - 1, i, j);
        // WHY: a draw by j returns next, and inv says that my[i] < next
        inv_at(tr, who, b - 1);
        assert(step(tr[b - 1], tr[b], who[b - 1]));
    }
}

/* SKELETON · no_overtaking
  1. The claim about state b alone is not kept from one state to the next: "j is not in" does not
     say why j cannot get in. Above this comment, write a lemma with the same `requires` and a
     stronger `ensures` about state b: where is j, compared with i, if it is not outside?      R6
     Its first line is the number of threads: tr[b].pc.len() is still tr[a].pc.len().      R3, W3
  2. Prove the lemma by induction on b - a. For a < b: call it for b - 1, get inv(tr[b - 1]) from
     inv_at (a thread that draws gets a ticket larger than which others?), and assert the step
     from tr[b - 1] to tr[b].                                                              R6, W3
  3. no_overtaking: the lemma at b, then inv(tr[b]). A thread that is in has a ticket smaller than
     the length of entered, and a waiting one does not (facts 5 and 6 of inv).                  W3
  Checkpoints (try them on a copy of solution.rs with tools/check-file <copy>). Each error is
  "postcondition not satisfied".
    The lemma with only no_overtaking's own ensures (pc[j] < 2) in step 1: on that line of it.
    The lemma without its first ensures: on its other one, and on no_overtaking's.
    Without its call at b - 1, or without the assert: on both of its ensures.
    Without its inv_at call: on the one that compares the threads.
    no_overtaking without the lemma, or without the inv_at call: on tr[b].pc[j] < 2.
*/
// BEGIN SPEC
// i waits in every state from a to b, and j is outside in state a: then j is not in at b.
proof fn no_overtaking(tr: Seq<State>, who: Seq<int>, a: int, b: int, i: int, j: int)
    requires
        valid_trace(tr, who),
        0 <= a <= b < tr.len(),
        0 <= i < tr[a].pc.len(),
        0 <= j < tr[a].pc.len(),
        forall|k: int| a <= k <= b ==> (#[trigger] tr[k]).pc[i] == 1,
        tr[a].pc[j] == 0,
    ensures
        tr[b].pc[j] < 2,
// END SPEC
{
    stays_behind(tr, who, a, b, i, j);
    inv_at(tr, who, b);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the length of entered. It is serving while nobody is in, and serving + 1 while a thread is
    critical or releasing. A waiting thread's ticket is at least that length, so while a thread is in,
    no ticket equals serving (W1). For no_overtaking compare tickets: i's was drawn first.
H2. inv: sizes (R3); taken.len() is next, and serving <= entered.len() <= next; the prefix with =~=
    (R2); pc[i] >= 1: my[i] < next and taken at my[i] is i (R4); pc[i] == 1: my[i] is at least
    entered.len(); pc[i] >= 2: my[i] is serving and entered.len() is serving + 1; pc[i] == 3: seen[i]
    is serving (W1). inv_at is W2. The lemma for no_overtaking (R6, W3): at b, j is outside, or its
    ticket is larger than i's.
H3. &&& s.my.len() == s.pc.len() && s.seen.len() == s.pc.len()
    &&& s.taken.len() == s.next
    &&& s.serving <= s.entered.len() <= s.next
    &&& s.entered =~= s.taken.take(s.entered.len() as int)
    &&& forall|i: int| 0 <= i < s.pc.len() && #[trigger] s.pc[i] >= 1 ==>
            s.my[i] < s.next && s.taken[s.my[i] as int] == i
    and in the same form: pc[i] == 1 ==> s.entered.len() <= s.my[i];
    pc[i] >= 2 ==> s.my[i] == s.serving && s.entered.len() == s.serving + 1;
    pc[i] == 3 ==> s.seen[i] == s.serving.
    The lemma's ensures: tr[b].pc.len() == tr[a].pc.len(),
        tr[b].pc[j] == 0 || tr[b].my[j] > tr[b].my[i],
    its body: if a < b { <itself at b - 1>; inv_at(tr, who, b - 1);
        assert(step(tr[b - 1], tr[b], who[b - 1])); }
*/
