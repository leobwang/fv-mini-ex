// H054 | SPSC ring buffer: no slot race, FIFO | 1-2 h | spec transition system, stale snapshots, learner-found inductive invariant, ownership of slot ranges, quantified buffer contents, % by a variable, lemma_fundamental_div_mod, by (nonlinear_arith), assert forall, prefix with =~=, induction over a trace, milestones
// GOAL
//   An SPSC (single-producer, single-consumer) ring buffer hands items from one thread to another
//   without a lock. It has N slots, buf[0 .. N - 1], and two shared counters: tail, the number of
//   items pushed (only the producer writes it), and head, the number popped (only the consumer
//   writes it). Item number k, counted from 0, goes into slot k % N. The two threads run
//       push(v):  while tail - ph >= N { ph = head.load(); }  buf[tail % N] = v;  tail.store(tail + 1);
//       pop():    while head >= ct { ct = tail.load(); }      v = buf[head % N];  head.store(head + 1);
//   ph (producer's head) and ct (consumer's tail) are private copies of the other thread's counter.
//   They may be many steps old: a thread looks again only when its copy says "full" or "empty".
//   This is a proof about a MODEL of that code, with no executable code. A State holds the shared
//   variables, each thread's own variables, and two ghost lists (bookkeeping that the code does not
//   have): produced and consumed, every item pushed and popped so far. ppc and cpc (program
//   counters) say where the producer and the consumer are: 0 between two operations, 1 after the
//   access to the slot and before the store that announces it. init(s) says that s is a start state,
//   with any number of slots >= 1. step(s, t, who) says that one atomic action of the producer
//   (who == 0) or the consumer (who == 1) leads from s to t; the model lets a thread refresh its
//   copy at any time between two operations. valid_trace(tr, who) says that tr is a run: tr[0] is a
//   start state, and thread who[k] takes the step from tr[k] to tr[k + 1].
//   Prove spsc_safe: the last state of every run is safe. That is,
//   - no slot race: when a write to a slot and a read of a slot could both happen next, they are
//     different slots;
//   - FIFO (first in, first out): consumed is a prefix of produced, so no item is lost, doubled,
//     reordered or overwritten before it is read.
//   (The first k states of a run, k >= 1, are a run too, so this covers every state.)
//   You write the invariant inv, a statement that holds in every state a run can reach. The theorem
//   does not mention it, so any inv that carries the proof is a correct one. The five MILESTONEs are
//   a lemma about %, the three obligations of inv (inv_init, inv_step, inv_safe) and the induction
//   inv_trace.
//   Memory model: sequentially consistent (one action at a time, seen by both threads at once).
//   Safety only: nothing says that an item ever arrives. The counters are unbounded integers.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W3: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and spsc_safe below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// BEGIN SPEC
// The code this models, with N = buf.len() and head, tail two atomic counters:
//   producer:  while tail - ph >= N { ph = head.load(); }  buf[tail % N] = v;  tail.store(tail + 1);
//   consumer:  while head >= ct     { ct = tail.load(); }  v = buf[head % N];  head.store(head + 1);
struct State {
    // shared
    head: int,  // the number of items popped; only the consumer writes it
    tail: int,  // the number of items pushed; only the producer writes it
    buf: Seq<int>,  // the slots
    // the producer's own variables
    ph: int,  // the value of head when the producer last looked
    ppc: int,  // 0: between pushes, 1: slot written, tail not yet stored
    pval: int,  // the item being pushed
    // the consumer's own variables
    ct: int,  // the value of tail when the consumer last looked
    cpc: int,  // 0: between pops, 1: slot read, head not yet stored
    cval: int,  // the item being popped
    // history, for the statement only: steps append to it, and nothing else depends on it
    produced: Seq<int>,  // every item pushed so far, oldest first
    consumed: Seq<int>,  // every item popped so far, oldest first
}

// The slot of item number k in a ring of n slots.
spec fn slot(k: int, n: nat) -> int {
    k % (n as int)
}

spec fn init(s: State) -> bool {
    &&& s.buf.len() > 0
    &&& s.head == 0 && s.tail == 0
    &&& s.ph == 0 && s.ppc == 0
    &&& s.ct == 0 && s.cpc == 0
    &&& s.produced.len() == 0 && s.consumed.len() == 0
}

// The producer may write a slot now: as far as it knows, the ring is not full.
spec fn can_write(s: State) -> bool {
    s.ppc == 0 && s.tail - s.ph < s.buf.len()
}

// The consumer may read a slot now: as far as it knows, the ring is not empty.
spec fn can_read(s: State) -> bool {
    s.cpc == 0 && s.head < s.ct
}

// ph = head.load()
spec fn p_look(s: State, t: State) -> bool {
    s.ppc == 0 && t == State { ph: s.head, ..s }
}

// buf[tail % N] = v
spec fn p_write(s: State, t: State, v: int) -> bool {
    can_write(s) && t == State { buf: s.buf.update(slot(s.tail, s.buf.len()), v), pval: v, ppc: 1, ..s }
}

// tail.store(tail + 1)
spec fn p_publish(s: State, t: State) -> bool {
    s.ppc == 1 && t == State { tail: s.tail + 1, produced: s.produced.push(s.pval), ppc: 0, ..s }
}

// ct = tail.load()
spec fn c_look(s: State, t: State) -> bool {
    s.cpc == 0 && t == State { ct: s.tail, ..s }
}

// v = buf[head % N]
spec fn c_read(s: State, t: State) -> bool {
    can_read(s) && t == State { cval: s.buf[slot(s.head, s.buf.len())], cpc: 1, ..s }
}

// head.store(head + 1)
spec fn c_publish(s: State, t: State) -> bool {
    s.cpc == 1 && t == State { head: s.head + 1, consumed: s.consumed.push(s.cval), cpc: 0, ..s }
}

// One atomic action, of the producer (who == 0) or of the consumer (who == 1), leads from s to t.
spec fn step(s: State, t: State, who: int) -> bool {
    ||| who == 0 && (p_look(s, t) || (exists|v: int| p_write(s, t, v)) || p_publish(s, t))
    ||| who == 1 && (c_look(s, t) || c_read(s, t) || c_publish(s, t))
}

// A run: tr[0] is a start state, and thread who[k] takes the step from tr[k] to tr[k + 1].
spec fn valid_trace(tr: Seq<State>, who: Seq<int>) -> bool {
    &&& tr.len() == who.len() + 1
    &&& init(tr[0])
    &&& forall|k: int| 0 <= k < who.len() ==> step(tr[k], tr[k + 1], #[trigger] who[k])
}

spec fn safe(s: State) -> bool {
    // no slot race: a write and a read that could both happen now are in different slots
    &&& can_write(s) && can_read(s) ==> slot(s.tail, s.buf.len()) != slot(s.head, s.buf.len())
    // FIFO: what came out is what went in, in order, up to some point
    &&& s.consumed.len() <= s.produced.len()
    &&& s.consumed == s.produced.subrange(0, s.consumed.len() as int)
}
// END SPEC

/* SKELETON · inv
  Write one `&&&` line per fact, with a comment that names its role. Start with what safe needs, read
  which milestone fails, and ask which old state, allowed by inv but reached by no run, breaks it
  (R1). The solution has the facts below. The formulas are yours:
    1. The two counters and the two copies: in which order the four numbers head, tail, ph and ct
       always are. A copy is old, and its counter only grows. This fact is what makes a test on
       an old copy safe.                                                                         R1
    2. A consumer that has read its slot (cpc == 1): what its test had found.                    R2
    3. The lengths of produced and consumed, in terms of the counters.                           W3
    4. The items in the ring: for which item numbers k is item k still in its slot, and what
       does that slot hold? One forall over k. These slots are the consumer's; the others are the
       producer's.                                                                           R5, W3
    5. The item in the producer's hand (ppc == 1): it is in a slot, but not in produced yet.     W3
    6. The item in the consumer's hand (cpc == 1): which item of produced it is.             R2, W3
    7. FIFO so far: consumed is a prefix of produced. Write this equation with =~=, not ==.      R6
  "The ring holds at most N items" is true, but it is not needed, and as an extra fact it is not
  kept by steps unless you also say what the producer's test had found.
  Checkpoints (try them on a copy of solution.rs with tools/check-file <copy>). Each error is
  "postcondition not satisfied" on the ensures of the fn named, unless another one is quoted. "Only"
  means that nothing else fails. They assume that inv_trace calls inv_init for k == 0. If yours does
  not, inv_trace fails too wherever inv_init is listed.
    inv = false: inv_init only. inv = safe(s): inv_init and inv_step, and "precondition not
    satisfied" at the slots_differ calls in inv_step and in inv_safe.
    Without ph in fact 1: "precondition not satisfied" at the slots_differ calls in inv_step and in
    inv_safe (and inv_step's ensures). Without ct in fact 1: inv_step, ✘ on facts 1 and 6, and
    "precondition not satisfied" at the slots_differ call in inv_safe.
    Fact 1 with a copy equal to its counter: inv_step only, ✘ on that equation.
    Without fact 2: inv_step only, ✘ on facts 1 and 6.
    Without the length of produced: inv_step, ✘ on facts 4 and 7, and inv_safe. Without the length
    of consumed: inv_step, ✘ on fact 7, and inv_safe.
    Without fact 4: inv_step only, ✘ on fact 6. Without fact 5: inv_step only, ✘ on fact 4.
    Without fact 6: inv_step only, ✘ on fact 7. Without fact 7: inv_safe only.
    Fact 4 for every item ever pushed: inv_step only, ✘ on fact 4 (old slots are used again).
    Fact 7 with ==: inv_init and inv_step, ✘ on fact 7.
    The extra fact "at most N items" alone: inv_step only, ✘ on it.
*/
spec fn inv(s: State) -> bool {
    // the counters and the two snapshots, in one chain
    &&& s.ph <= s.head <= s.ct <= s.tail
    // what the consumer's test found, still true while it holds an item
    &&& s.cpc == 1 ==> s.head < s.ct
    // the histories have as many items as the counters say
    &&& s.produced.len() == s.tail && s.consumed.len() == s.head
    // the slots of the items in the ring
    &&& forall|k: int| s.head <= k < s.tail ==> s.buf[slot(k, s.buf.len())] == #[trigger] s.produced[k]
    // the items in the threads' hands
    &&& s.ppc == 1 ==> s.buf[slot(s.tail, s.buf.len())] == s.pval
    &&& s.cpc == 1 ==> s.cval == s.produced[s.head]
    // FIFO so far
    &&& s.consumed =~= s.produced.subrange(0, s.head)
}

// MILESTONE (optional: change or delete)
// Two different items less than one lap (n items) apart have different slots.
proof fn slots_differ(a: int, b: int, n: nat)
    requires
        a < b < a + n,
    ensures
        slot(a, n) != slot(b, n),
{
    lemma_fundamental_div_mod(a, n as int);
    lemma_fundamental_div_mod(b, n as int);
    let qa = a / (n as int);
    let qb = b / (n as int);
    // with equal remainders, b - a == n * qb - n * qa: at least n, or at most 0
    if qa < qb {
        assert(n * qa + n <= n * qb) by (nonlinear_arith)
            requires
                0 <= n,
                qa + 1 <= qb,
        ;
    } else {
        assert(n * qb <= n * qa) by (nonlinear_arith)
            requires
                0 <= n,
                qb <= qa,
        ;
    }
}

// MILESTONE (optional: change or delete)
// inv holds in every start state.
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// MILESTONE (optional: change or delete)
// Every step of either thread keeps inv.
proof fn inv_step(s: State, t: State, who: int)
    requires
        inv(s),
        step(s, t, who),
    ensures
        inv(t),
{
    let n = s.buf.len();
    if can_write(s) {
        // the slot that p_write overwrites holds none of the items in the ring
        assert forall|k: int| s.head <= k < s.tail implies #[trigger] slot(k, n) != slot(s.tail, n) by {
            slots_differ(k, s.tail, n);
        }
    }
}

// MILESTONE (optional: change or delete)
// inv implies safe.
proof fn inv_safe(s: State)
    requires
        inv(s),
    ensures
        safe(s),
{
    if can_write(s) && can_read(s) {
        slots_differ(s.head, s.tail, s.buf.len());
    }
}

// MILESTONE (optional: change or delete)
// The induction: inv holds in every state of a run.
proof fn inv_trace(tr: Seq<State>, who: Seq<int>, k: int)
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
        inv_trace(tr, who, k - 1);
        inv_step(tr[k - 1], tr[k], who[k - 1]);
    }
}

/* SKELETON · spsc_safe
  The milestones above, from the bottom up. spsc_safe itself is then two calls.
  1. slots_differ(a, b, n): two item numbers less than n apart have different remainders. For a
     variable n, Verus knows only 0 <= a % n < n. Write a and b as n * quotient + remainder with
     one lemma call each (R3). With equal remainders, b - a would be the difference of two
     multiples of n, but it lies strictly between 0 and n. Compare the two quotients with an `if`,
     and in each branch give the one inequality between the two products that rules this out, by
     nonlinear_arith.                                                                R3, R4, W1
  2. inv_init: no proof text, once inv is right.
  3. inv_step: Verus tries all six actions by itself, and only one needs help: the producer's write.
     It overwrites the slot of item tail. Say, for every item k in the ring, that its slot is
     another one: an `assert forall` whose `by` block calls slots_differ. That is true only when
     the write is allowed, so put it under `if can_write(s)`.                                    R5
  4. inv_safe: one slots_differ call, for the items head and tail. Its `requires` holds only when
     both threads are ready for their access, so it goes under an `if` too.
  5. inv_trace(tr, who, k): induction on k. For k == 0 the state is a start state: call inv_init on
     tr[0]. For k > 0 call inv_trace at k - 1, then inv_step for the step that who[k - 1] took.
                                                                                            R7, W2
  6. spsc_safe: inv_trace at the last index, tr.len() - 1, then inv_safe.                        W2
  Checkpoints (try them on a copy of solution.rs with tools/check-file <copy>).
    slots_differ without either lemma call, without either branch's inequality, or with the two
    lemma calls and nothing else: "postcondition not satisfied" on its ensures.
    inv_step with an empty body: "postcondition not satisfied", ✘ on fact 4 of inv only.
    Without the slots_differ call: "assertion failed" on the `assert forall`. Without the `if`:
    "precondition not satisfied" at the slots_differ call.
    inv_safe with an empty body: "postcondition not satisfied", ✘ on the slot race only. Without the
    `if`: "precondition not satisfied" at the slots_differ call.
    inv_trace without the call at k - 1: "precondition not satisfied" at the inv_step call, ✘
    `inv(tmp%)`. Without the inv_step call: "postcondition not satisfied" on inv(tr[k]). Without the
    `if`: "could not prove termination" and "precondition not satisfied" at the call at k - 1.
    Without the inv_init call it still verifies: Verus unfolds inv by itself.
    spsc_safe without the inv_trace call: "precondition not satisfied" at the inv_safe call. Without
    the inv_safe call: "postcondition not satisfied", ✘ on the slot race only.
*/
// BEGIN SPEC
// The last state of every run is safe. (A run cut short is a run, so this covers every state.)
proof fn spsc_safe(tr: Seq<State>, who: Seq<int>)
    requires
        valid_trace(tr, who),
    ensures
        safe(tr.last()),
// END SPEC
{
    inv_trace(tr, who, tr.len() - 1);
    inv_safe(tr.last());
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Who may touch which slot? The slots of the items head .. tail - 1 are the consumer's, all others
    the producer's. inv says what is in the consumer's slots (W3), and how the two old copies relate
    to the counters (R1). Each thread's copy errs on the safe side: ph is too low, so the ring looks
    fuller than it is; ct is too low, so it looks emptier.
H2. The four numbers form one chain, ph <= head <= ct <= tail. Items head <= k < tail are in their
    slots. An item in a thread's hand has its own fact under ppc == 1 or cpc == 1 (R2, W3): the
    producer's is in slot tail, the consumer's is item head of produced. In inv_step only the write
    needs a proof: for all k in the ring, slot(k, n) != slot(tail, n) (R5), because
    k < tail < k + n. slots_differ is W1 with two quotients in place of one.
H3. inv:    &&& s.ph <= s.head <= s.ct <= s.tail
            &&& s.cpc == 1 ==> s.head < s.ct
            &&& s.produced.len() == s.tail && s.consumed.len() == s.head
            &&& forall|k: int| s.head <= k < s.tail ==> s.buf[slot(k, s.buf.len())] == #[trigger] s.produced[k]
            and one line each for pval (slot tail), cval (item head) and the prefix (=~=, R6)
    differ: two lemma_fundamental_div_mod calls, let qa and qb be the quotients, then
              if qa < qb { n * qa + n <= n * qb } else { n * qb <= n * qa }
            each as assert(…) by (nonlinear_arith) requires 0 <= n, qa + 1 <= qb (or qb <= qa)
    step:   if can_write(s) { assert forall|k: int| s.head <= k < s.tail implies
              #[trigger] slot(k, n) != slot(s.tail, n) by { slots_differ(k, s.tail, n); } }
*/
