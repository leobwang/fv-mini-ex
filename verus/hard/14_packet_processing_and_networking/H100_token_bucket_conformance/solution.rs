// H100 | Token bucket conformance | 45-90 min | #[verifier::type_invariant] you write, frozen constructor, ghost Seq log, windowed sum over a pushed Seq, induction on drop_last, nonlinear_arith, assert forall, whole-struct assignment [R46]
// GOAL
//   RFC 2697 token-bucket policer (the committed bucket of the single-rate three-color marker).
//   A bucket Tb holds `tokens`, at most `burst` (the bucket depth), and gains `rate` tokens per
//   cycle; `last` is the cycle of the latest call. offer(now, cost) first refills: the tokens
//   become refilled(now) = min(burst, tokens + rate * (now - last)). Then a packet of `cost`
//   tokens is admitted exactly when cost <= refilled(now), and admitting takes the cost away.
//   The ghost `log` lists (cycle, cost) for every admitted packet; admitted_in(log, t1, t2) is
//   the total cost logged at cycles t with t1 <= t < t2. The point: after every call, every
//   window [t1, t2) holds at most burst + rate * (t2 - t1) tokens of admitted traffic, the
//   (sigma, rho) = (burst, rate) arrival curve of network calculus, also after idle periods and
//   when the refill hits the cap. You write the type invariant inv that makes this provable,
//   and offer.
//   Subset: one bucket, color-blind; a packet that does not conform is dropped (no marking, no
//   excess bucket); integer tokens and a u64 cycle counter that never goes back; the caller
//   keeps rate * (now - last) + burst within u64. new is frozen with its body, so inv must hold
//   for new's literal with no proof.
//
// GUIDE
//   Entries R1–R7 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and offer below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · inv
  The bucket's type invariant: you choose its body (R1). Verus checks it at every Tb literal,
  new's frozen one included, and use_type_invariant hands it to offer (R2). The ensures of offer
  never mention it: they are about the fields and the log. One `&&&` conjunct per role (roles,
  not formulas):
    the tokens fit             the bucket never holds more than burst. offer's addition
                               tokens + rate * (now - last) stays in u64 only with it          R2
    nothing logged ahead       every logged cycle is at most last. It is what makes a window
                               that starts after last empty, and a window that reaches past
                               last count the same as one that ends at last + 1                R4
    tight at last              for every start t1 <= last: the traffic logged from t1 up to
                               and including last, plus the tokens still in the bucket, is at
                               most what the curve allows for the window [t1, last).
                               The refill and the take each keep it, and the take needs it R7
    every window               the arrival curve itself, for every window [t1, t2): the ensures
                               asks for it, and the tight form says nothing about the windows
                               [t1, t2) with t2 <= last                                    R7
  The arrival curve alone is not an invariant. Take rate < burst, a packet of cost burst logged
  at last, and a full bucket: every window meets the curve, but offer(last, burst) admits a
  second packet, and [last, last + 1) then holds 2 * burst. The tight form rules such a state
  out: it ties the tokens left to the traffic already sent.
  Quantify windows over int. When a conjunct's natural trigger has arithmetic in an argument
  (`self.last + 1`), mark it with #[trigger] (R7).
  Checkpoints (measured with the solution's other bodies; try them on a copy with
  `tools/check-file <copy>`). Without the first conjunct: "possible arithmetic
  underflow/overflow" on offer's `self.tokens + gain`. Without the second: "precondition not
  satisfied" on the requires of lemma_after_last, at its calls in lemma_refill and lemma_take.
  Without the tight form: "assertion failed" on the assert forall of lemma_refill and on both in
  lemma_take. Without the last conjunct: "assertion failed" on the second assert forall in
  lemma_take, and "postcondition not satisfied" on offer's last ensures. Without the #[trigger]
  in the tight form: "Could not automatically infer triggers for this quantifier" (Verus stops
  before verifying).
*/
// BEGIN SPEC
spec fn admitted_in(log: Seq<(int, int)>, t1: int, t2: int) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        admitted_in(log.drop_last(), t1, t2)
            + if t1 <= log.last().0 && log.last().0 < t2 { log.last().1 } else { 0 }
    }
}

struct Tb {
    tokens: u64,
    last: u64,
    rate: u64,
    burst: u64,
    log: Ghost<Seq<(int, int)>>,
}

impl Tb {
    /// The bucket's type invariant: you choose the body.
    #[verifier::type_invariant]
    spec fn inv(self) -> bool
// END SPEC
    {
        &&& self.tokens <= self.burst
        &&& forall|i: int| 0 <= i < self.log@.len() ==> #[trigger] self.log@[i].0 <= self.last
        // WHY: the property alone is not inductive; this form also counts the tokens left.
        &&& forall|t1: int| t1 <= self.last ==> #[trigger] admitted_in(self.log@, t1, self.last + 1)
                + self.tokens <= self.burst + self.rate * (self.last - t1)
        &&& forall|t1: int, t2: int| t1 <= t2 ==> #[trigger] admitted_in(self.log@, t1, t2)
                <= self.burst + self.rate * (t2 - t1)
    }

    /* SKELETON · offer
      offer is a refill followed, when the packet fits, by a take at the same cycle. Each half
      changes the whole struct, and each has a milestone lemma whose ensures is inv of the new
      literal: call it on the value *self BEFORE the assignment, then assign the whole struct
      at once with `*self = Tb { .. }`. A single field assignment re-checks inv with the other
      fields still old. W1 has this shape on a jar.
      1. Ask for inv of *self, so tokens <= burst is known.                                   R2
      2. gain = rate * (now - last) (the requires keeps it and tokens + gain in u64), then t =
         refilled(now) with an if/else.                                                       R2
      3. Refill: lemma_refill on *self, then *self = the literal with tokens t, last now, the
         same rate, burst and log.                                                         R1 W1
      4. If cost <= self.tokens: lemma_take on *self, then *self = the literal with the cost
         taken away and (last, cost) pushed on the log; return true. Else return false.    R1 W1
      The milestones:
        lemma_admitted_push    one `=~=`                                                      R3
        lemma_after_last       induction on log: one recursive call gives both ensures        R4
        lemma_refill           an assert forall over the starts t1 <= now. Inside: the
                               after-last lemma for the window [t1, now + 1), then a split on
                               t1 <= last. If so, the old tight form plus rate times the idle
                               cycles, which needs rate * (now - t1) split at last (R5); the
                               capped and the uncapped refill then follow by linear
                               arithmetic. If not, the window holds nothing logged and
                               t <= burst.                                               R4 R5 R7
        lemma_take             an assert forall for the tight form (push lemma at the window
                               [t1, last + 1)), and one for every window (push lemma at
                               [t1, t2); when the window holds last, also the after-last
                               lemma and rate * (last - t1) <= rate * (t2 - t1)).     R3 R4 R6 R7
      Checkpoints. Without the lemma_refill call, or without the lemma_take call: "constructed
      value may fail to meet its declared type invariant" on the literal after it. With
      `self.tokens = t; self.last = now;` instead of the refill literal: "value may fail to
      meet its declared type invariant after assignment". Without step 1: "possible arithmetic
      underflow/overflow" on `self.tokens + gain`, and "precondition not satisfied" on
      lemma_refill's `tb.inv()`. An empty milestone body: "postcondition not satisfied" on its
      ensures. In lemma_refill, without the after-last call or without the R5 assert:
      "assertion failed" on its assert forall. In lemma_take, without either push lemma call:
      "assertion failed" on the assert forall it is in; without the after-last call or the R6
      assert: "assertion failed" on the second assert forall.
    */
// BEGIN SPEC
    /// The tokens after the refill at cycle now: min(burst, tokens + rate * (now - last)).
    spec fn refilled(self, now: u64) -> int {
        let full = self.tokens + self.rate * (now - self.last);
        if full < self.burst { full } else { self.burst as int }
    }

    /// Given: a full bucket at cycle now, nothing admitted yet.
    fn new(rate: u64, burst: u64, now: u64) -> (r: Tb)
        ensures
            r.tokens == burst,
            r.last == now,
            r.rate == rate,
            r.burst == burst,
            r.log@ == Seq::<(int, int)>::empty(),
    {
        Tb { tokens: burst, last: now, rate, burst, log: Ghost(Seq::empty()) }
    }

    fn offer(&mut self, now: u64, cost: u64) -> (r: bool)
        requires
            now >= old(self).last,
            old(self).rate * (now - old(self).last) + old(self).burst <= u64::MAX,
        ensures
            final(self).rate == old(self).rate,
            final(self).burst == old(self).burst,
            final(self).last == now,
            r == (cost <= old(self).refilled(now)),
            r ==> final(self).tokens == old(self).refilled(now) - cost,
            r ==> final(self).log@ == old(self).log@.push((now as int, cost as int)),
            !r ==> final(self).tokens == old(self).refilled(now),
            !r ==> final(self).log@ == old(self).log@,
            forall|t1: int, t2: int| t1 <= t2 ==>
                admitted_in(final(self).log@, t1, t2) <= final(self).burst + final(self).rate * (t2 - t1),
// END SPEC
    {
        proof { use_type_invariant(&*self); }
        let gain = self.rate * (now - self.last);
        let t = if self.tokens + gain < self.burst { self.tokens + gain } else { self.burst };
        proof { lemma_refill(*self, now, t); }
        // WHY: one whole-struct assignment; a field assignment would re-check inv half-updated.
        *self = Tb { tokens: t, last: now, rate: self.rate, burst: self.burst, log: Ghost(self.log@) };
        if cost <= self.tokens {
            proof { lemma_take(*self, cost); }
            *self = Tb {
                tokens: self.tokens - cost,
                last: self.last,
                rate: self.rate,
                burst: self.burst,
                log: Ghost(self.log@.push((self.last as int, cost as int))),
            };
            true
        } else {
            false
        }
    }
}

// MILESTONE (optional: change or delete)
// Pushing an entry adds its cost to every window that contains its cycle.
proof fn lemma_admitted_push(log: Seq<(int, int)>, e: (int, int), t1: int, t2: int)
    ensures
        admitted_in(log.push(e), t1, t2)
            == admitted_in(log, t1, t2) + if t1 <= e.0 && e.0 < t2 { e.1 } else { 0 },
{
    assert(log.push(e).drop_last() =~= log);
}

// MILESTONE (optional: change or delete)
// With every logged cycle at most l: a window that reaches past l counts the same as the window
// that ends at l + 1, and a window that starts after l is empty.
proof fn lemma_after_last(log: Seq<(int, int)>, t1: int, t2: int, l: int)
    requires
        forall|i: int| 0 <= i < log.len() ==> #[trigger] log[i].0 <= l,
    ensures
        t2 > l ==> admitted_in(log, t1, t2) == admitted_in(log, t1, l + 1),
        t1 > l ==> admitted_in(log, t1, t2) == 0,
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_after_last(log.drop_last(), t1, t2, l);
    }
}

// MILESTONE (optional: change or delete)
// The refill at cycle now keeps inv: tokens t, last now, the same log.
proof fn lemma_refill(tb: Tb, now: u64, t: u64)
    requires
        tb.inv(),
        now >= tb.last,
        t == tb.refilled(now),
    ensures
        (Tb { tokens: t, last: now, rate: tb.rate, burst: tb.burst, log: tb.log }).inv(),
{
    assert forall|t1: int| t1 <= now implies
        #[trigger] admitted_in(tb.log@, t1, now + 1) + t <= tb.burst + tb.rate * (now - t1) by {
        lemma_after_last(tb.log@, t1, now + 1, tb.last as int);
        if t1 <= tb.last {
            // WHY: the solver does not distribute a product of two variables by itself.
            assert(tb.rate * (now - t1) == tb.rate * (tb.last - t1) + tb.rate * (now - tb.last)) by (nonlinear_arith);
        }
    }
}

// MILESTONE (optional: change or delete)
// Admitting a packet of cost <= tokens at cycle last keeps inv.
proof fn lemma_take(tb: Tb, cost: u64)
    requires
        tb.inv(),
        cost <= tb.tokens,
    ensures
        (Tb {
            tokens: (tb.tokens - cost) as u64,
            last: tb.last,
            rate: tb.rate,
            burst: tb.burst,
            log: Ghost(tb.log@.push((tb.last as int, cost as int))),
        }).inv(),
{
    let log2 = tb.log@.push((tb.last as int, cost as int));
    assert forall|t1: int| t1 <= tb.last implies #[trigger] admitted_in(log2, t1, tb.last + 1)
        + (tb.tokens - cost) <= tb.burst + tb.rate * (tb.last - t1) by {
        lemma_admitted_push(tb.log@, (tb.last as int, cost as int), t1, tb.last + 1);
    }
    assert forall|t1: int, t2: int| t1 <= t2 implies #[trigger] admitted_in(log2, t1, t2)
        <= tb.burst + tb.rate * (t2 - t1) by {
        lemma_admitted_push(tb.log@, (tb.last as int, cost as int), t1, t2);
        if t1 <= tb.last && tb.last < t2 {
            lemma_after_last(tb.log@, t1, t2, tb.last as int);
            assert(tb.rate * (tb.last - t1) <= tb.rate * (t2 - t1)) by (nonlinear_arith)
                requires t1 <= tb.last, tb.last < t2, 0 <= tb.rate;
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split offer into a refill and a take at the same cycle, each a whole-struct assignment
    after a lemma whose ensures is inv of the new literal (W1). The lemmas need two facts about
    admitted_in: what a push adds (R3) and what windows past the last logged cycle hold (R4).
    The invariant is the property plus a "tight" form at last that also counts the tokens left.
H2. inv: tokens <= burst; every log[i].0 <= last; for t1 <= last, admitted_in(log, t1, last + 1)
    + tokens <= burst + rate * (last - t1); for t1 <= t2, admitted_in(log, t1, t2) <= burst +
    rate * (t2 - t1). lemma_after_last: recurse on log.drop_last(). lemma_refill: in an assert
    forall over t1 <= now, call lemma_after_last(log, t1, now + 1, last); for t1 <= last split
    rate * (now - t1) at last (R5). lemma_take: lemma_admitted_push at (t1, last + 1) in one
    assert forall; at (t1, t2) in the other, plus, when t1 <= last < t2, lemma_after_last(log,
    t1, t2, last) and the R6 assert.
H3. inv:  &&& self.tokens <= self.burst
          &&& forall|i: int| 0 <= i < self.log@.len() ==> #[trigger] self.log@[i].0 <= self.last
          &&& forall|t1: int| t1 <= self.last ==> #[trigger] admitted_in(self.log@, t1, self.last + 1)
                  + self.tokens <= self.burst + self.rate * (self.last - t1)
          &&& forall|t1: int, t2: int| t1 <= t2 ==> #[trigger] admitted_in(self.log@, t1, t2)
                  <= self.burst + self.rate * (t2 - t1)
    offer:  proof { use_type_invariant(&*self); }
            let gain = self.rate * (now - self.last);
            let t = if self.tokens + gain < self.burst { self.tokens + gain } else { self.burst };
            proof { lemma_refill(*self, now, t); }
            *self = Tb { tokens: t, last: now, rate: self.rate, burst: self.burst, log: Ghost(self.log@) };
            if cost <= self.tokens { proof { lemma_take(*self, cost); } *self = Tb { tokens:
            self.tokens - cost, last: self.last, …, log: Ghost(self.log@.push((self.last as int,
            cost as int))) }; true } else { false }
    lemma_refill, inside the assert forall:
            lemma_after_last(tb.log@, t1, now + 1, tb.last as int);
            if t1 <= tb.last { assert(tb.rate * (now - t1) == tb.rate * (tb.last - t1)
                + tb.rate * (now - tb.last)) by (nonlinear_arith); }
*/
