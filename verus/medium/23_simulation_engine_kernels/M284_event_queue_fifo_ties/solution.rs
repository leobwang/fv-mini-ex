// M284 | Event queue: equal times pop in scheduling order | 15-20 min | binary search for an upper bound in a descending Vec, lexicographic key with a tie-break counter, counting spec with an induction lemma, Vec::insert/pop, &mut struct with old/final
// GOAL
//   A discrete-event simulator repeatedly takes the earliest pending event from a queue, sets its
//   clock to that event's time and runs the event's handler, which may schedule more events. Several
//   events often have the same time. They must then run in the order in which they were scheduled
//   (first in, first out: FIFO), or two runs of one simulation can differ.
//   An event Ev { t, seq, kind } is due at time t (an integer tick). seq is its scheduling number,
//   which the queue hands out from the counter next_seq, and kind tells the simulator which handler
//   to run. (This Ev is not the Ev { t, id } of the calendar queue among the easy problems.)
//   key_lt(a, b) says "a pops before b": a smaller t, or the same t and a smaller seq.
//   The Queue keeps its pending events in a Vec v from the LAST to pop down to the FIRST to pop, so
//   the next event is v's last entry and Vec::pop takes it. now is the time of the last popped event.
//   wf() ("well formed") says: v is strictly descending by key, no pending event is earlier than
//   now, every pending seq is below next_seq, and next_seq is below SEQ_MAX = 2^63, so that adding 1
//   to it cannot overflow. Implement two methods that keep wf():
//     schedule(t, kind)  insert a new event with the next seq. Its index in v is count_gt(v, t),
//                        the number of pending events with a time > t. So it stands in front of the
//                        events with the same t and pops after them. Requires t >= now (nothing
//                        is scheduled in the past) and next_seq + 1 < SEQ_MAX (one more number
//                        is left).
//     pop()              remove and return the next event and set now to its t. Return None, and
//                        change nothing, when the queue is empty.
//   Example, times only: v = [9, 7, 7, 5] and schedule(7, _). One time is > 7, so the new event goes
//   to index 1: [9, NEW, 7, 7, 5]. The 5 pops first, then the two old 7s, then NEW, then the 9.
//   Find the index with a binary search. (A linear scan also meets the contract, which does not count
//   comparisons, but it skips part of the exercise.) Vec::insert moves up to v.len() entries; a
//   binary heap avoids that, but it does not keep equal times in order without a number like seq.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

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
// END SPEC

// The split p of s between times > t and times <= t is the number of times > t.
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
    /* SKELETON · schedule
      1. A window lo..hi of indices not decided yet, at first all of self.v, and a loop that runs
         while lo < hi, with a decreases clause.                                              R3
      2. Invariants:
           self.wf()                     restated: the loop body needs the order of v           R1
           lo <= hi <= self.v.len()      where the window lies                                  R3
           ★ every event left of lo …    what "decided" means on the left, about its t          R3
           ★ every event from hi on …    the same on the right                                  R3
         ★ = the creative part. Choose the two so that, once lo == hi, lo is count_gt(self.v@, t).
         Decide first on which side an event with the SAME t belongs.
      3. In the body: the midpoint without overflow, one comparison of times, and move lo or hi.
         By wf() that one comparison decides a whole side of the window.                    R1, R3
      4. The verifier does not connect the two regions to count_gt by itself. Above this impl
         block, write a lemma (a proof fn) about any s and an index p: when p splits s the way your
         two regions split v once lo == hi, count_gt(s, t) == p. Use induction on s, like count_gt
         itself. There are two cases: the last event of s belongs to the first p, or it does not. R4
      5. After the loop, call the lemma in a proof block, while self.v is still the old Vec.    W1
      6. Insert the new event at lo, with seq = self.next_seq, and then add 1 to the counter.
         wf() needs no further step: ties are decided by the fresh number.              R2, R5, W2
      Checkpoints.
      - Without self.wf() in the invariant: "invariant not satisfied at end of loop body" on both
        regions.
      - Without the left (or the right) region: "precondition not satisfied" at the call of your
        lemma, and "postcondition not satisfied" on final(self).wf().
      - With an equal time sent to the wrong side by the comparison alone (> and >= exchanged):
        "invariant not satisfied at end of loop body" on one of the regions. With both regions changed
        to fit it, which is the classic tie bug (the new event overtakes the old events with the same
        t): "postcondition not satisfied" on final(self).wf(), and one more error. It is "precondition
        not satisfied" at the call of your lemma, or, when the lemma has the same wrong split,
        "postcondition not satisfied" on the lemma's ensures.
      - Without a recursive call in one of the lemma's two cases: "postcondition not satisfied" on
        the lemma's ensures.
      - Without the call of step 5, or with it after the insert: "postcondition not satisfied" on the
        final(self).v@ clause.
      - Without the new value of the counter: "postcondition not satisfied" on the
        final(self).next_seq clause and on final(self).wf().
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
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
// END SPEC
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

    /* SKELETON · pop
      1. Pop from self.v and match on the result.                                           R6, R7
      2. An event e: set the clock to e.t and return the event. Nothing: return None.           R7
      No assert is needed: by wf() every event left in v pops after e, so none is earlier than e.t.
      Checkpoints.
      - Without the new value of the clock (also with self.v.pop() as the whole body): "postcondition
        not satisfied" on the match, with ✘ on the now line of the Some arm.
      - With the first entry of v removed in place of the last: "postcondition not satisfied" on the
        match, with ✘ on the e == … line, and on final(self).wf().
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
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
// END SPEC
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

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. schedule: keep a window of undecided indices (R3) and compare one time per pass. An event with
    the same t as the new one must pop before it, so it belongs to the RIGHT part, with the smaller
    times. pop is Vec::pop plus the clock (R6, R7).
H2. The two regions (R3): every event left of lo has a time > t, every event from hi on has a time
    <= t. wf() in the invariant (R1) carries a comparison at mid to that whole side. For the lemma
    (R4), let p be the split. If p == s.len(), the last event counts and s.drop_last() has the split
    p - 1; otherwise it does not count and the split stays p. Call it at p = lo before the insert (W1).
H3. invariant self.wf(), lo <= hi <= self.v.len(),
        forall|k: int| 0 <= k < lo ==> self.v[k].t > t,
        forall|k: int| hi <= k < self.v.len() ==> self.v[k].t <= t,
    body: if self.v[mid].t > t { lo = mid + 1; } else { hi = mid; }
    proof fn lemma_count(s: Seq<Ev>, t: u64, p: int)
        requires 0 <= p <= s.len(), forall|k: int| 0 <= k < p ==> s[k].t > t,
            forall|k: int| p <= k < s.len() ==> s[k].t <= t,
        ensures count_gt(s, t) == p,
        decreases s.len(),
    with a call of lemma_count(s.drop_last(), t, …) in each case, when s is not empty.
*/
