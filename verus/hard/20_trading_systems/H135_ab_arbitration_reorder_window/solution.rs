// H135 | A/B arbitration with a reorder window | 1-2 h | learner-written struct invariant (wf), Vec<Option<u64>> ring indexed by seq % 8, Ghost<Map<int, u64>> and Ghost<Set<int>> fields, trigger mention, loops around a &mut self call, =~= in a loop invariant and before a return, set_int_range and difference, exists witness and choose, milestones
// GOAL
//   An exchange sends every market-data packet twice, on two feeds A and B. Packets carry
//   sequence numbers seq = 0, 1, 2, ... and a payload (here one u64). Each feed delivers its
//   packets in increasing seq order and may drop any of them; A and B interleave arbitrarily,
//   so on_packet may be called with any seq at any time. Both copies of a seq carry the same
//   payload (a frozen requires). M242's arbiter declared a gap lost at once. This one waits: it
//   keeps a reorder window of W = 8 seqs, [next, next + 8) (in general [lo, hi) is the set
//   set_int_range(lo, hi) of ints k with lo <= k < hi), buffering each packet of the window
//   in a ring of 8 slots (slot s % 8 holds the payload of a buffered seq s), and declares a seq
//   lost only when a packet 8 or more seqs further on forces the window past it.
//   State: next (every seq below it is resolved), slots, out (the (seq, payload) pairs passed
//   downstream, in order) and two ghost fields: recv maps every seq that arrived to its payload,
//   and lost is the set of seqs declared lost.
//   Policy of on_packet(seq, payload). In every case recv gains seq -> payload.
//     Dup     seq < next, or seq was received already: nothing else changes.
//     Accept  otherwise. Slide: while next < seq - 7, pass the front seq next downstream if
//             it is buffered, else declare it lost, and advance next. Then buffer seq, and
//             drain: while the front seq is buffered, pass it downstream and advance.
//   The ensures pin the result: after Accept, every seq in [max(old next, seq - 7), next) was
//   received and next itself was not, and lost gained exactly the seqs in [old next, seq - 7)
//   that never arrived. safe() (frozen): the seqs in out strictly increase, lie below next, and
//   carry their received payloads; every seq below next is in exactly one of out and lost; lost
//   lies below next. With the pinned next and lost, this fixes out exactly.
//   Write wf (a spec fn, yours): new establishes it, on_packet keeps it, and it implies safe().
//   seq < 2^62 keeps next + 8 far from overflow. A \ B is A.difference(B), A without B's
//   elements; and A ∪ B is A.union(B). The MILESTONE helpers are optional.
//
// GUIDE
//   Entries R1–R7 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes). M242's entries (contains witness, choose, assert forall) are
//   assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant, the functions and the MILESTONE helpers below each have a SKELETON: the order
//   in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Action {
    Dup,
    Accept,
}

struct Arbiter {
    next: u64,
    slots: Vec<Option<u64>>,
    out: Vec<(u64, u64)>,
    recv: Ghost<Map<int, u64>>,
    lost: Ghost<Set<int>>,
}

spec fn max(a: int, b: int) -> int {
    if a >= b { a } else { b }
}

// seq k was passed downstream
spec fn emitted(out: Seq<(u64, u64)>, k: int) -> bool {
    exists|i: int| 0 <= i < out.len() && out[i].0 == k
}

impl Arbiter {
    spec fn safe(&self) -> bool {
        &&& forall|i: int, j: int| 0 <= i < j < self.out.len() ==> self.out[i].0 < self.out[j].0
        &&& forall|i: int| 0 <= i < self.out.len() ==> {
            &&& self.out[i].0 < self.next
            &&& self.recv@.dom().contains(self.out[i].0 as int)
            &&& self.recv@[self.out[i].0 as int] == self.out[i].1
        }
        &&& forall|k: int| 0 <= k < self.next ==> (self.lost@.contains(k) <==> !emitted(self.out@, k))
        &&& forall|k: int| self.lost@.contains(k) ==> 0 <= k < self.next
    }
}
// END SPEC

impl Arbiter {
    /* SKELETON · wf
      Your invariant: new must establish it, on_packet and the helpers require it and give it
      back, and safe() must follow from it. The roles of its conjuncts (the formulas are yours):
        a. safe() itself.
        b. the ring has 8 slots (every slot index is then in bounds).                         R2
        c. the window: every received seq is below next + 8. Nothing beyond the window is
           buffered, so when next advances, the slot it frees is empty for next + 8.
        d. the range: every received seq is below 2^62 (on_packet's requires), so a front seq
           that is buffered can be passed (next + 1 cannot overflow).                         R6
        e. the ring: for every seq s of the window [next, next + 8), slot s % 8 is Some of s's
           received payload when s was received, and None when it was not. The slot index
           s % 8 has arithmetic, so this forall's trigger is "s was received" (R6).        R1 R2
      Checkpoints (try each on a copy of your finished file: `tools/check-file <copy>`), each a
      conjunct deleted (they assume on_packet's step 1 =~= assert is in: without it, extra
      errors can show on on_packet's `final(self).wf()`). Without b: "precondition not satisfied" at every slot read and set,
      and "postcondition not satisfied" on advance_front's `final(self).wf()`. Without c:
      "postcondition not satisfied" on advance_front's `final(self).wf()`, with
      ✘ `….slots.view().index(s % 8) == if ….recv.dom().to_iset().contains(s) …` (the freed
      slot), also on on_packet's Dup clause, ✘ `a == Dup`, and drain's entry bound
      "invariant not satisfied before loop". Without d: "precondition not satisfied" at
      drain's advance_front call, ✘ `(mut_ref_current(tmp%)).next < 4611686018427387904`.
      Without e: nothing ties a slot to recv: "postcondition not satisfied" on advance_front's
      `final(self).wf()`, on drain's `!final(self).recv@.dom().contains(…)` and on both case
      clauses of on_packet, and "assertion failed" on advance_front's witness and on drain's
      mention.
    */
    spec fn wf(&self) -> bool {
        &&& self.safe()
        &&& self.slots.len() == 8
        &&& forall|k: int| self.recv@.dom().contains(k) ==> k < self.next + 8
        &&& forall|k: int| self.recv@.dom().contains(k) ==> k < 0x4000_0000_0000_0000
        &&& forall|s: int| self.next <= s < self.next + 8 ==> self.slots@[s % 8] == (if self.recv@.dom().contains(s) {
            Some(self.recv@[s])
        } else {
            None
        })
    }

    /* SKELETON · new
      1. slots: 8 empty slots, `vec![None; 8]`. out: a new Vec. recv and lost: Ghost of the
         empty map and the empty set. Nothing is received, so wf needs no proof text.
      While wf is `true // TODO`, new verifies even with `Vec::new()`; it is done only once wf
      is written.
      Checkpoint (on a copy of your finished file: `tools/check-file <copy>`). With
      `Vec::new()` for slots: "postcondition not satisfied" on `a.wf()`,
      ✘ `spec_vec_len(a.slots) == 8`.
    */
    // BEGIN SPEC
    fn new() -> (a: Arbiter)
        ensures
            a.wf(),
            a.safe(),
            a.next == 0,
            a.out@ == Seq::<(u64, u64)>::empty(),
            a.recv@ == Map::<int, u64>::empty(),
            a.lost@ == Set::<int>::empty(),
    // END SPEC
    {
        Arbiter {
            next: 0,
            slots: vec![None; 8],
            out: Vec::new(),
            recv: Ghost(Map::empty()),
            lost: Ghost(Set::empty()),
        }
    }

    /* SKELETON · on_packet
      The MILESTONE helpers below the function (outside BEGIN/END SPEC) do the loops:
      advance_front moves next by one, slide_to repeats it up to a target, drain repeats it while
      the front seq is buffered. on_packet only decides and calls them.
      1. Dup: seq < self.next, or seq < self.next + 8 and slot seq % 8 is Some (exec code cannot
         read recv; wf's ring conjunct makes the slot mean "received", and c says nothing
         beyond the window was received). Test seq < self.next first: then self.next <= seq <
         2^62, so self.next + 8 cannot overflow. Record seq -> payload in recv. When seq was
         received already, that insert gives back the same map (same payload, frozen
         requires), but the solver has to find that element by element: add a proof block, if old recv's domain
         contains seq, assert self.recv@ =~= old(self).recv@. Without it the file can still
         verify, but wf's proof here is unstable (see Checkpoints). Return Action::Dup.  R1 R2 R3 R7
      2. Slide: the target f is seq - 7 when seq > self.next + 7, else self.next (max(next,
         seq - 7)); call slide_to(f).
      3. Buffer: set slot seq % 8 to Some(payload) and record seq -> payload in recv. Now
         f <= seq < f + 8, so seq is in the window.                                     R1 R2 R3
      4. Drain: call drain().
      5. slide_to left lost as old lost ∪ ([old next, f) \ old recv). The ensures writes
         [old next, seq - 7): the same set (both ranges are empty when f is old next), but only
         element by element. Assert that equality with =~=, then return Action::Accept.       R7
      Checkpoints (on a copy of your finished file: `tools/check-file <copy>`). Without step
      5's assert: "postcondition not satisfied" on the `!(seq < old(self).next || …) ==>` clause,
      ✘ `….lost == ….lost.union(set_int_range(…, old(seq) - 7).difference(….recv.dom()))`.
      Without the recv update of step 1: "postcondition not satisfied" on
      `final(self).recv@ == old(self).recv@.insert(seq as int, payload)`. Without step 1's
      =~= assert: the file still verifies, but the proof is flaky. Measured with the Dup test
      split into two `if`s, each ending in `return Action::Dup;`: deleting drain's step 3 then
      also gave "postcondition not satisfied" on on_packet's `final(self).wf()` at a
      Dup return, every clause of its tree marked ✔, and the note that the proof is "flaky".
    */
    // BEGIN SPEC
    fn on_packet(&mut self, seq: u64, payload: u64) -> (a: Action)
        requires
            old(self).wf(),
            seq < 0x4000_0000_0000_0000,
            // A and B carry identical copies
            old(self).recv@.dom().contains(seq as int) ==> old(self).recv@[seq as int] == payload,
        ensures
            final(self).wf(),
            final(self).safe(),
            final(self).recv@ == old(self).recv@.insert(seq as int, payload),
            seq < old(self).next || old(self).recv@.dom().contains(seq as int) ==> a == Action::Dup
                && final(self).next == old(self).next
                && final(self).out@ == old(self).out@
                && final(self).lost@ == old(self).lost@,
            !(seq < old(self).next || old(self).recv@.dom().contains(seq as int)) ==> a == Action::Accept
                && max(old(self).next as int, seq - 7) <= final(self).next
                && (forall|k: int| max(old(self).next as int, seq - 7) <= k < final(self).next
                    ==> final(self).recv@.dom().contains(k))
                && !final(self).recv@.dom().contains(final(self).next as int)
                && final(self).lost@ == old(self).lost@.union(
                    vstd::set_lib::set_int_range(old(self).next as int, seq - 7).difference(old(self).recv@.dom())),
    // END SPEC
    {
        // WHY: seq < self.next is tested first, so on the right of || self.next <= seq < 2^62
        // and self.next + 8 cannot overflow.
        if seq < self.next || (seq < self.next + 8 && self.slots[(seq % 8) as usize].is_some()) {
            self.recv = Ghost(self.recv@.insert(seq as int, payload));
            // WHY: a seq received already is re-inserted with the same payload, which gives back
            // the same map. Stating it with =~= keeps wf's proof stable; without it this
            // function verifies, but an edit elsewhere in the file can make it fail (flaky).
            proof {
                if old(self).recv@.dom().contains(seq as int) {
                    assert(self.recv@ =~= old(self).recv@);
                }
            }
            return Action::Dup;
        }
        let f = if seq > self.next + 7 { seq - 7 } else { self.next };
        self.slide_to(f);
        self.slots.set((seq % 8) as usize, Some(payload));
        self.recv = Ghost(self.recv@.insert(seq as int, payload));
        self.drain();
        // WHY: [old next, f) and [old next, seq - 7) are the same range only element by element
        // (both are empty when f is old next).
        assert(self.lost@ =~= old(self).lost@.union(
            vstd::set_lib::set_int_range(old(self).next as int, seq - 7).difference(old(self).recv@.dom())));
        Action::Accept
    }

    /* SKELETON · advance_front
      1. Read slot next % 8 into a local (a copy of the Option), then set the slot to None: by
         wf's window conjunct, seq next + 8 (the same slot) was not received.              R2 R3
      2. match the copy: Some(p) pushes (self.next, p) onto out; None inserts next into lost.
         Then next += 1. The ring part of wf needs no text: two seqs less than 8 apart use
         different slots, and the solver knows it (R2).                                    R1 R3
      3. A proof block for safe()'s partition: when next was received, the new last entry of
         out holds it (M242's witness); and an assert forall that every seq emitted in old
         out is emitted in the new out (choose its old index, M242 W1).
      Checkpoints (on a copy of your finished file: `tools/check-file <copy>`). Without the
      witness of step 3: "postcondition not satisfied" on `final(self).wf()`,
      ✘ `!(emitted(….out.view(), k))`. Without the assert inside the assert forall: "assertion
      failed" on the assert forall.
    */
    // MILESTONE (optional: change or delete)
    fn advance_front(&mut self)
        requires
            old(self).wf(),
            old(self).next < 0x4000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self).next == old(self).next + 1,
            final(self).recv@ == old(self).recv@,
            final(self).lost@ == if old(self).recv@.dom().contains(old(self).next as int) {
                old(self).lost@
            } else {
                old(self).lost@.insert(old(self).next as int)
            },
    {
        let i = (self.next % 8) as usize;
        let cur = self.slots[i];
        self.slots.set(i, None);
        match cur {
            Some(p) => {
                self.out.push((self.next, p));
            },
            None => {
                self.lost = Ghost(self.lost@.insert(self.next as int));
            },
        }
        self.next = self.next + 1;
        proof {
            if old(self).recv@.dom().contains(old(self).next as int) {
                assert(self.out@[self.out.len() - 1].0 == old(self).next);
            }
            // WHY: emitted is an exists; each old entry keeps its index after the push.
            assert forall|k: int| emitted(old(self).out@, k) implies emitted(self.out@, k) by {
                let j = choose|j: int| 0 <= j < old(self).out.len() && old(self).out@[j].0 == k;
                assert(self.out@[j].0 == k);
            }
        }
    }

    /* SKELETON · slide_to
      1. A loop while self.next < f whose body calls advance_front.                           R4
      2. Invariants: wf (each call requires it); old next <= next <= f <= 2^62 (the call
         needs next < 2^62); recv equal to old recv; and lost equal to old lost ∪
         ([old next, next) \ old recv), written with =~=. decreases f - next.           R4 R5 W1
      Checkpoints (on a copy of your finished file: `tools/check-file <copy>`). With `==` for
      `=~=` in the lost invariant: "invariant not satisfied before loop" and "invariant not
      satisfied at end of loop body" on it. Without the wf invariant: "precondition not
      satisfied" at the advance_front call, ✘ `(mut_ref_current(tmp%)).wf()`, and
      "postcondition not satisfied" on `final(self).wf()`.
    */
    // MILESTONE (optional: change or delete)
    fn slide_to(&mut self, f: u64)
        requires
            old(self).wf(),
            old(self).next <= f <= 0x4000_0000_0000_0000,
        ensures
            final(self).wf(),
            final(self).next == f,
            final(self).recv@ == old(self).recv@,
            final(self).lost@ == old(self).lost@.union(
                vstd::set_lib::set_int_range(old(self).next as int, f as int).difference(old(self).recv@.dom())),
    {
        while self.next < f
            invariant
                self.wf(),
                old(self).next <= self.next <= f <= 0x4000_0000_0000_0000,
                self.recv@ == old(self).recv@,
                // WHY: == with a ghost field's view is not proved element by element here.
                self.lost@ =~= old(self).lost@.union(
                    vstd::set_lib::set_int_range(old(self).next as int, self.next as int).difference(old(self).recv@.dom())),
            decreases f - self.next,
        {
            self.advance_front();
        }
    }

    /* SKELETON · drain
      1. A loop while slot next % 8 is Some (`.is_some()`), calling advance_front.         R3 R4
      2. Invariants: wf; recv and lost unchanged; every seq in [old next, next) received; and
         a bound fixed at entry: every received seq is below old next + 8. With it,
         old next <= next <= old next + 8 holds and decreases old next + 8 - next.            R4
      3. In the body, before the call: the call needs next < 2^62. wf's range conjunct gives
         it once it fires on "next was received", and the loop test speaks only of the slot.
         Mention it: assert that recv's domain contains next.                                 R6
      Checkpoints (on a copy of your finished file: `tools/check-file <copy>`). Without step
      3: "precondition not satisfied" at the advance_front call,
      ✘ `(mut_ref_current(tmp%)).next < 4611686018427387904`. Without the entry bound:
      "decreases not satisfied at end of loop" and "invariant not satisfied at end of loop body"
      on the bounds invariant. Without "every seq in [old next, next) received": "postcondition
      not satisfied" on the forall clause.
    */
    // MILESTONE (optional: change or delete)
    fn drain(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).next <= final(self).next,
            forall|k: int| old(self).next <= k < final(self).next ==> final(self).recv@.dom().contains(k),
            !final(self).recv@.dom().contains(final(self).next as int),
            final(self).recv@ == old(self).recv@,
            final(self).lost@ == old(self).lost@,
    {
        while self.slots[(self.next % 8) as usize].is_some()
            invariant
                self.wf(),
                old(self).next <= self.next <= old(self).next + 8,
                self.recv@ == old(self).recv@,
                self.lost@ == old(self).lost@,
                forall|k: int| self.recv@.dom().contains(k) ==> k < old(self).next + 8,
                forall|k: int| old(self).next <= k < self.next ==> self.recv@.dom().contains(k),
            decreases old(self).next + 8 - self.next,
        {
            // WHY: fires wf's "received ==> below 2^62" at next; the loop test names only the slot.
            assert(self.recv@.dom().contains(self.next as int));
            self.advance_front();
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. wf is safe() plus four facts: the ring's length, two bounds on the received seqs (facts
    about recv), and what each slot of the window holds (R1, R2). The helpers are short:
    advance_front is M242's witness proof after one slot read (R3); slide_to and drain are loops
    around it (R4) with a =~= invariant (R5) and, in drain, one mention (R6). on_packet ends with
    a =~= assert (R7).
H2. The window conjunct is a forall over s in [next, next + 8) of slots@[s % 8] == (if s was
    received then Some(recv[s]) else None). drain's invariants: wf, recv and lost unchanged,
    [old next, next) received, every received seq < old next + 8, and old next <= next <=
    old next + 8; in its body assert(self.recv@.dom().contains(self.next as int)). on_packet's
    Dup branch: after the insert, when old recv already held seq, assert recv =~= old recv
    (R7), or wf's proof there is unstable.
H3. spec fn wf(&self) -> bool {
        &&& self.safe()
        &&& self.slots.len() == 8
        &&& forall|k: int| self.recv@.dom().contains(k) ==> k < self.next + 8
        &&& forall|k: int| self.recv@.dom().contains(k) ==> k < 0x4000_0000_0000_0000
        &&& forall|s: int| self.next <= s < self.next + 8 ==> self.slots@[s % 8]
            == (if self.recv@.dom().contains(s) { Some(self.recv@[s]) } else { None })
    }
    slide_to invariant: self.lost@ =~= old(self).lost@.union(vstd::set_lib::set_int_range(
        old(self).next as int, self.next as int).difference(old(self).recv@.dom()))
    on_packet, Dup branch, after the insert:
        proof { if old(self).recv@.dom().contains(seq as int) { assert(self.recv@ =~= old(self).recv@); } }
    on_packet, before Action::Accept: assert(self.lost@ =~= old(self).lost@.union(
        vstd::set_lib::set_int_range(old(self).next as int, seq - 7).difference(old(self).recv@.dom())));
*/
