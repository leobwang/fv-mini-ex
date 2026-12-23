// H160 | Discrete-event loop: causality, FIFO ties, nothing lost | 1-2 h | representation invariant as a hole, budgeted loop with an early return, ghost snapshots, first-to-last recursive spec with a snoc lemma, multiset conservation, discrete-event simulation [R64]
// GOAL
//   A discrete-event simulator keeps pending events in a queue. Its main loop takes the earliest one,
//   sets the clock to that event's time, writes the event to a log, and runs its handler, which may
//   schedule new events. You write that loop, and show that it handles events in the right order and
//   loses none.
//   An event Ev { t, seq, kind } is due at time t (an integer tick). seq is its scheduling number,
//   handed out by the queue's counter next_seq, and kind selects its handler. key_lt(a, b) says "a
//   pops before b": a smaller t, or the same t and a smaller seq (first in, first out: FIFO).
//   The Queue comes with verified methods schedule and pop, and with wf() ("well formed"). Its Vec v
//   is sorted from the last to pop down to the first, so the next event is v's last entry. now is the
//   time of the last popped event. count_gt(s, t) counts the events of s with a time > t.
//   The handlers form a countdown: child(e) says that an event of kind k > 0 schedules one event of
//   kind k - 1, k ticks later, and that kind 0 schedules nothing. children(s, seq0) lists the children
//   of the events of s, handled from first to last, numbered from seq0 on.
//   A Sim holds the queue q and the log. For a call that changes a Sim a into b, handled(a, b) is what
//   the call added to the log. together(x, y) is the multiset of all events of x and y (a multiset
//   counts how often each value occurs and ignores the order).
//   Write three things:
//     wf()                      the invariant of a Sim, your choice. The given fn new, whose body is
//                               frozen, must verify with it, so `false` is no way out.
//     schedule(t, kind)         an event from outside, at a time t >= now. Every pending and logged
//                               event stays as it is, and the queue stays well formed.
//     run_until(t_end, budget)  handle events in order until no pending event has a time <= t_end
//                               (return true), or until `budget` events are handled (return false).
//   run_until ensures
//     causality, FIFO  the whole log is in key_lt order, so no event is handled after a later one, and
//                      events with the same t are handled in the order in which they were scheduled;
//     a sorted queue   the queue is still well formed, so the pending events stay sorted;
//     the clock        now is the time of the last event handled, and stays as it is if none was;
//     nothing lost     the handled and the still pending events are, as a multiset, the events pending
//                      before the call and the children of the handled ones;
//     progress         false means that exactly `budget` events were handled.
//   The budget makes the loop end by its contract. That a simulation ends by itself is not claimed.
//   Example: schedule(2, 2) and schedule(4, 0) on a new Sim, then run_until(4, 10). Written
//   (t, seq, kind), it handles (2, 0, 2), whose child is (4, 2, 1); then (4, 1, 0), which was scheduled
//   before that child; then (4, 2, 1), whose child is (5, 3, 0). It returns true, with (5, 3, 0)
//   pending. With budget 2 it returns false, with (4, 2, 1) pending.
//
// GUIDE
//   Entries R1–R9 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each hole below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::multiset::Multiset;

verus! {

// BEGIN SPEC
// Scheduling numbers stay below 2^63, so the counter never overflows.
const SEQ_MAX: u64 = 0x8000_0000_0000_0000;

#[derive(Clone, Copy)]
struct Ev {
    t: u64,
    seq: u64,
    kind: u8,
}

// a pops before b: the earlier time first, and at equal times the smaller scheduling number.
spec fn key_lt(a: Ev, b: Ev) -> bool {
    a.t < b.t || (a.t == b.t && a.seq < b.seq)
}

// How many events of s have a time > t.
spec fn count_gt(s: Seq<Ev>, t: u64) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_gt(s.drop_last(), t) + if s.last().t > t { 1nat } else { 0nat }
    }
}

struct Queue {
    v: Vec<Ev>,     // pending events: the last entry pops first
    next_seq: u64,  // the scheduling number of the next new event
    now: u64,       // the time of the last popped event
}

impl Queue {
    spec fn wf(&self) -> bool {
        &&& forall|i: int, j: int| 0 <= i < j < self.v.len() ==> key_lt(#[trigger] self.v[j], #[trigger] self.v[i])
        &&& forall|i: int| 0 <= i < self.v.len() ==> self.now <= (#[trigger] self.v[i]).t && self.v[i].seq < self.next_seq
        &&& self.next_seq < SEQ_MAX
    }
}

// GIVEN, with a proof: the queue's two methods and a lemma for them. Work from the contracts.
proof fn lemma_count(s: Seq<Ev>, t: u64, p: int)
    requires
        0 <= p <= s.len(),
        forall|k: int| 0 <= k < p ==> s[k].t > t,
        forall|k: int| p <= k < s.len() ==> s[k].t <= t,
    ensures
        count_gt(s, t) == p,
    decreases s.len(),
{
    if s.len() > 0 {
        if p == s.len() {
            lemma_count(s.drop_last(), t, p - 1);
        } else {
            lemma_count(s.drop_last(), t, p);
        }
    }
}

impl Queue {
    fn schedule(&mut self, t: u64, kind: u8)
        requires
            old(self).wf(),
            t >= old(self).now,
            old(self).next_seq + 1 < SEQ_MAX,
        ensures
            final(self).v@ == old(self).v@.insert(
                count_gt(old(self).v@, t) as int,
                Ev { t, seq: old(self).next_seq, kind },
            ),
            final(self).next_seq == old(self).next_seq + 1,
            final(self).now == old(self).now,
            final(self).wf(),
    {
        let mut lo: usize = 0;
        let mut hi: usize = self.v.len();
        while lo < hi
            invariant
                self.wf(),
                lo <= hi <= self.v.len(),
                forall|k: int| 0 <= k < lo ==> self.v[k].t > t,
                forall|k: int| hi <= k < self.v.len() ==> self.v[k].t <= t,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            // WHY: > and not >=. An event with the same t was scheduled earlier and pops first.
            if self.v[mid].t > t {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        proof {
            lemma_count(self.v@, t, lo as int);
        }
        self.v.insert(lo, Ev { t, seq: self.next_seq, kind });
        self.next_seq = self.next_seq + 1;
    }

    fn pop(&mut self) -> (r: Option<Ev>)
        requires
            old(self).wf(),
        ensures
            match r {
                Some(e) => {
                    &&& old(self).v.len() > 0
                    &&& e == old(self).v@.last()
                    &&& final(self).v@ == old(self).v@.drop_last()
                    &&& final(self).now == e.t
                },
                None => {
                    &&& old(self).v.len() == 0
                    &&& final(self).v@ == old(self).v@
                    &&& final(self).now == old(self).now
                },
            },
            final(self).next_seq == old(self).next_seq,
            final(self).wf(),
    {
        match self.v.pop() {
            Some(e) => {
                self.now = e.t;
                Some(e)
            },
            None => None,
        }
    }
}

// The handler of e: an event of kind k > 0 schedules one child of kind k - 1, k ticks later. An
// event of kind 0 schedules nothing.
spec fn child(e: Ev) -> Option<(u64, u8)> {
    if e.kind > 0 { Some((e.kind as u64, (e.kind - 1) as u8)) } else { None }
}

// The children of the events of s, which are handled from first to last. They get the scheduling
// numbers seq0, seq0 + 1, and so on.
spec fn children(s: Seq<Ev>, seq0: int) -> Seq<Ev>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let e = s.first();
        match child(e) {
            Some((d, k)) => seq![Ev { t: (e.t + d) as u64, seq: seq0 as u64, kind: k }]
                + children(s.drop_first(), seq0 + 1),
            None => children(s.drop_first(), seq0),
        }
    }
}

// Every event of s pops before all the later ones.
spec fn in_order(s: Seq<Ev>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> key_lt(#[trigger] s[i], #[trigger] s[j])
}

struct Sim {
    q: Queue,      // the pending events, the counter and the clock
    log: Vec<Ev>,  // every handled event, in the order of handling
}

// The events that a run from a to b has handled: the part of b's log that a's log did not have.
spec fn handled(a: Sim, b: Sim) -> Seq<Ev> {
    b.log@.skip(a.log@.len() as int)
}

// All events of a and of b, as one multiset: how often each event occurs, without an order.
spec fn together(a: Seq<Ev>, b: Seq<Ev>) -> Multiset<Ev> {
    a.to_multiset().add(b.to_multiset())
}

impl Sim {
    fn new() -> (s: Sim)
        ensures
            s.wf(),
            s.q.v@.len() == 0,
            s.q.next_seq == 0,
            s.q.now == 0,
            s.log@.len() == 0,
    {
        Sim { q: Queue { v: Vec::new(), next_seq: 0, now: 0 }, log: Vec::new() }
    }
}
// END SPEC

impl Sim {
    /* SKELETON · wf
      ★ This is the creative part. Both fns below may assume wf() at the start and must prove it at the
      end (R1). The queue's own wf() relates only pending events. Say what else is always true:
        1. the queue is well formed;
        2. the log is in the order that run_until promises;                                    R1
        3. where the logged events stand with respect to the clock and to the counter. A new event
           gets a time >= now and the number next_seq, and it must come after the whole log;   R1
        4. where the logged events stand with respect to the PENDING events. A forall over two
           sequences, with a #[trigger] in each.                                               R2
      Checkpoints (with the reference proofs of the two fns).
      - Without 1: "precondition not satisfied" at the calls of self.q.schedule and self.q.pop, and at
        run_until's call of schedule; "postcondition not satisfied" on two clauses of run_until,
        final(self).q.wf() and `done ==> …`: the queue is then not known to be sorted, so its last
        entry says nothing about the others.
      - Without 2: "postcondition not satisfied" on in_order(final(self).log@) in run_until.
      - Without 3, or with only the clock or only the counter: "postcondition not satisfied" on
        final(self).wf() in schedule.
      - Without 4: "invariant not satisfied at end of loop body" on self.wf() in run_until, and
        "precondition not satisfied" at its call of schedule.
      - With a wf() that is too strong, such as "log and queue are empty": "postcondition not
        satisfied" on final(self).wf() in schedule.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
    spec fn wf(&self) -> bool {
        &&& self.q.wf()
        &&& in_order(self.log@)
        &&& forall|i: int| 0 <= i < self.log.len() ==>
            (#[trigger] self.log[i]).t <= self.q.now && self.log[i].seq < self.q.next_seq
        &&& forall|i: int, j: int| 0 <= i < self.log.len() && 0 <= j < self.q.v.len() ==>
            key_lt(#[trigger] self.log[i], #[trigger] self.q.v[j])
    }

    /* SKELETON · schedule
      1. Call the queue's method. Its contract gives every clause except the last one.
      2. final(self).wf(): the new event lands at index count_gt(…) of the queue. The verifier does
         not know that this index lies in the queue (R2). The milestone lemma_count_le says so: prove
         it by induction (R3), and call it in a proof block before step 1.
      Checkpoint. Without the lemma call: "postcondition not satisfied" on final(self).wf(), with ✘ on
      your part 4 of wf().
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn schedule(&mut self, t: u64, kind: u8)
        requires
            old(self).wf(),
            t >= old(self).q.now,
            old(self).q.next_seq + 1 < SEQ_MAX,
        ensures
            final(self).q.v@ == old(self).q.v@.insert(
                count_gt(old(self).q.v@, t) as int,
                Ev { t, seq: old(self).q.next_seq, kind },
            ),
            final(self).q.next_seq == old(self).q.next_seq + 1,
            final(self).q.now == old(self).q.now,
            final(self).log@ == old(self).log@,
            final(self).q.wf(),
            final(self).wf(),
// END SPEC
    {
        proof {
            lemma_count_le(self.q.v@, t);
        }
        self.q.schedule(t, kind);
    }

    /* SKELETON · run_until
      1. The code. A counter n and a loop `while n < budget`. In the body: return true when no pending
         event is due by t_end; otherwise pop the next event, log it, count it, and schedule its child
         if it has one (kind > 0). After the loop, return false.                                R8
      2. Invariants, simple ones: self.wf(), n <= budget, the two number bounds from `requires`
         restated, the old log is a prefix of the log, the log has grown by n, the events handled so
         far have times <= t_end, and the clock: now has its old value while n == 0, and after that
         it is the time of the log's last event.                                            R8 R9 W2
         Keep the counter's old value in a ghost variable s0.                                   R7
      3. ★ Invariants about children. Let h be handled(*old(self), *self).
           the counter       next_seq has grown by the number of children of h, and by at most n (this
                             keeps the next number below SEQ_MAX);
           nothing lost      the last ensures clause, at this point of the loop.
      4. Before the loop, h is empty: one `=~=`.                                                R9
      5. In the body, take ghost snapshots of h and of the pending events before the pop.       R7
         After the pop and the push, say with two `=~=` what e did to each of them.          R7 R9 W1
         Then account for the step on both sides of "nothing lost":
           lemma_move            e goes from the pending events to the log                      R5 W1
           lemma_children_snoc   the list of children has grown by the child of e, at its end   R4
           lemma_add_one         the child is one more event in the queue, and one more in the
                                 list of children: two calls. In the queue it lands at index
                                 count_gt(…), and lemma_count_le says that this is an index.   R5 R6
         lemma_add_one speaks of insert, and lemma_children_snoc of push. One `=~=` says that a push
         is an insert at the end.
      6. The milestones below. lemma_move and lemma_add_one need only the library group (R5).
         lemma_children_snoc is an induction on s from the front (R4), with two cases, s empty or not.
         In the second, decide which number the recursive call gets.
      Nothing is needed for the order of the log: with your wf(), the popped event comes after the
      log, and its child comes after it because the delay is at least 1.
      Checkpoints (with the reference wf() and proofs. An extra assert of yours that restates a goal
      takes the error instead: "assertion failed" on that assert).
      - Without a bound on t_end in the invariant: "possible arithmetic underflow/overflow" on the
        child's time. Without the bound on s0 + budget, or without "by at most n": "precondition not
        satisfied" at the call of schedule.
      - Without the clock in the invariant: "postcondition not satisfied" on the clause for q.now.
      - Without the equation for next_seq in step 3: "invariant not satisfied at end of loop body" on
        "nothing lost" (the child's number is then unknown), and "postcondition not satisfied" on the
        next_seq clause.
      - Without step 4: "invariant not satisfied before loop" on "nothing lost".
      - Without the `=~=` about the pending events, lemma_move, one of the two calls of lemma_add_one,
        or the `=~=` about push and insert: "invariant not satisfied at end of loop body" on "nothing
        lost". Without lemma_children_snoc or the `=~=` about h: the same, and also on the equation for
        next_seq.
      - In lemma_children_snoc, with seq0 passed on whether or not the first event has a child, or
        without an assert that mentions children(s, seq0 + 1) in the empty case: "postcondition not
        satisfied" on its ensures.
      - Without the call of lemma_count_le: "precondition not satisfied" at lemma_add_one.
      - With >= in place of > in the test against t_end, or with `true` after the loop: "postcondition
        not satisfied" on the clause `done ==> …`.
      - With the time tested after the pop, so that an event that is not due is dropped:
        "postcondition not satisfied" on the clause for q.now (the pop has moved the clock) and on the
        last clause (nothing lost).
      - With the child scheduled at e.t, without the delay: "invariant not satisfied at end of loop
        body" on "nothing lost".
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn run_until(&mut self, t_end: u64, budget: u64) -> (done: bool)
        requires
            old(self).wf(),
            t_end <= 0x4000_0000_0000_0000,
            old(self).q.next_seq + budget < SEQ_MAX,
        ensures
            final(self).wf(),
            final(self).q.wf(),
            old(self).log@.is_prefix_of(final(self).log@),
            in_order(final(self).log@),
            forall|i: int| 0 <= i < handled(*old(self), *final(self)).len() ==>
                (#[trigger] handled(*old(self), *final(self))[i]).t <= t_end,
            handled(*old(self), *final(self)).len() <= budget,
            !done ==> handled(*old(self), *final(self)).len() == budget,
            done ==> forall|i: int| 0 <= i < final(self).q.v.len() ==>
                (#[trigger] final(self).q.v[i]).t > t_end,
            final(self).q.now == (if handled(*old(self), *final(self)).len() == 0 {
                old(self).q.now
            } else {
                final(self).log@.last().t
            }),
            final(self).q.next_seq == old(self).q.next_seq
                + children(handled(*old(self), *final(self)), old(self).q.next_seq as int).len(),
            together(handled(*old(self), *final(self)), final(self).q.v@) == together(
                old(self).q.v@,
                children(handled(*old(self), *final(self)), old(self).q.next_seq as int),
            ),
// END SPEC
    {
        let ghost s0 = self.q.next_seq as int;
        let mut n: u64 = 0;
        assert(handled(*old(self), *self) =~= Seq::empty());
        while n < budget
            invariant
                self.wf(),
                n <= budget,
                t_end <= 0x4000_0000_0000_0000,
                s0 == old(self).q.next_seq,
                s0 + budget < SEQ_MAX,
                self.log.len() == old(self).log.len() + n,
                old(self).log@.is_prefix_of(self.log@),
                forall|i: int| 0 <= i < n ==> (#[trigger] handled(*old(self), *self)[i]).t <= t_end,
                self.q.now == (if n == 0 { old(self).q.now } else { self.log@.last().t }),
                self.q.next_seq == s0 + children(handled(*old(self), *self), s0).len(),
                self.q.next_seq <= s0 + n,
                together(handled(*old(self), *self), self.q.v@)
                    == together(old(self).q.v@, children(handled(*old(self), *self), s0)),
            decreases budget - n,
        {
            let m = self.q.v.len();
            // WHY: look before the pop. An event that is popped and not logged would be lost.
            if m == 0 || self.q.v[m - 1].t > t_end {
                return true;
            }
            let ghost h = handled(*old(self), *self);
            let ghost p = self.q.v@;
            let e = self.q.pop().unwrap();
            self.log.push(e);
            n = n + 1;
            let ghost q = self.q.v@;
            proof {
                assert(p =~= q.push(e));
                assert(handled(*old(self), *self) =~= h.push(e));
                lemma_move(h, q, e);
                lemma_children_snoc(h, e, s0);
            }
            if e.kind > 0 {
                let t = e.t + e.kind as u64;
                self.schedule(t, e.kind - 1);
                proof {
                    let c = children(h, s0);
                    let x = Ev { t, seq: (s0 + c.len()) as u64, kind: (e.kind - 1) as u8 };
                    lemma_count_le(q, t);
                    lemma_add_one(h.push(e), q, count_gt(q, t) as int, x);
                    assert(c.push(x) =~= c.insert(c.len() as int, x));
                    lemma_add_one(old(self).q.v@, c, c.len() as int, x);
                }
            }
        }
        false
    }
}

// MILESTONE (optional: change or delete)
// The index at which the queue inserts lies in the sequence.
proof fn lemma_count_le(s: Seq<Ev>, t: u64)
    ensures
        count_gt(s, t) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_le(s.drop_last(), t);
    }
}

// MILESTONE (optional: change or delete)
// One more handled event e: its child, if it has one, comes last and gets the next number.
proof fn lemma_children_snoc(s: Seq<Ev>, e: Ev, seq0: int)
    ensures
        children(s.push(e), seq0) == match child(e) {
            Some((d, k)) => children(s, seq0).push(
                Ev { t: (e.t + d) as u64, seq: (seq0 + children(s, seq0).len()) as u64, kind: k },
            ),
            None => children(s, seq0),
        },
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(e).drop_first() =~= s);
        assert(children(s, seq0 + 1) == Seq::<Ev>::empty());
    } else {
        let next = if child(s.first()) is Some { seq0 + 1 } else { seq0 };
        assert(s.push(e).drop_first() =~= s.drop_first().push(e));
        lemma_children_snoc(s.drop_first(), e, next);
    }
}

// MILESTONE (optional: change or delete)
// Moving e from the pending events to the log changes no total.
proof fn lemma_move(h: Seq<Ev>, q: Seq<Ev>, e: Ev)
    ensures
        together(h.push(e), q) == together(h, q.push(e)),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

// MILESTONE (optional: change or delete)
// One more event x in b, at any index i, is one more event in total.
proof fn lemma_add_one(a: Seq<Ev>, b: Seq<Ev>, i: int, x: Ev)
    requires
        0 <= i <= b.len(),
    ensures
        together(a, b.insert(i, x)) == together(a, b).insert(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. wf: think of the moment when the queue is empty and a new event arrives at time now. Which facts
    about the log put it after every logged event? Then think of a pop: which fact puts the popped
    event after the log? (R1, R2.) For "nothing lost", follow one event e: it moves from the
    pending events to the log (W1), and its child joins both sides of the equation (R5, R6).
H2. wf has four parts: self.q.wf(), in_order(self.log@), every logged event has t <= now and
    seq < next_seq, and every logged event is key_lt every pending event.
    lemma_children_snoc: as R4, induction on s.drop_first(). The recursive call takes the number that
    children passes on: seq0 + 1 if s.first() has a child, otherwise seq0. In the base case, also
    mention children(s, seq0 + 1), which is empty.
    The two multiset lemmas need only the library group of R5.
    In run_until write the invariants with handled(*old(self), *self), as in the ensures, and s0.
H3. forall|i: int, j: int| 0 <= i < self.log.len() && 0 <= j < self.q.v.len() ==>
        key_lt(#[trigger] self.log[i], #[trigger] self.q.v[j])
    invariant  (the simple ones of step 2, and among them the clock)
        self.q.now == (if n == 0 { old(self).q.now } else { self.log@.last().t }),
        self.q.next_seq == s0 + children(handled(*old(self), *self), s0).len(),
        self.q.next_seq <= s0 + n,
        together(handled(*old(self), *self), self.q.v@)
            == together(old(self).q.v@, children(handled(*old(self), *self), s0)),
    after the pop and the push, with h, p the snapshots and q = self.q.v@:
        assert(p =~= q.push(e)); assert(handled(*old(self), *self) =~= h.push(e));
        lemma_move(h, q, e); lemma_children_snoc(h, e, s0);
    after the child x is scheduled at time t, with c = children(h, s0):
        lemma_count_le(q, t); lemma_add_one(h.push(e), q, count_gt(q, t) as int, x);
        assert(c.push(x) =~= c.insert(c.len() as int, x));
        lemma_add_one(old(self).q.v@, c, c.len() as int, x);
*/
