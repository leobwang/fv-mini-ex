// M242 | A/B feed arbitration with immediate gap declaration | 15-20 min | &mut self with a frozen wf, Ghost<Set<int>> fields, set_int_range, Seq::contains witnesses, choose, assert forall
// GOAL
//   An exchange sends every market-data packet twice, on two feeds A and B (two network paths).
//   Packets carry sequence numbers seq = 0, 1, 2, ... Each feed delivers its packets in
//   increasing seq order and may drop any of them; the two feeds interleave arbitrarily, so
//   on_packet may be called with any seq at any time. Both copies of a seq carry the same
//   payload, so the arbiter looks only at seq. It keeps next (every seq below it is resolved)
//   and out (the seqs passed downstream, in order), plus two ghost sets: recv (every seq that
//   arrived) and lost (every seq declared lost). Policy, with no waiting for the other feed:
//     seq < next   Dup: the seq is resolved already (a late copy of a lost seq stays lost).
//     seq == next  Emit: append seq to out; next = seq + 1 (seq < u64::MAX, so it fits).
//     seq > next   Gap { lo: next, hi: seq }: declare every seq in [next, seq) lost (none of
//                  them was received), then emit seq as above.
//   recv gains seq in every case. wf, kept by every call: out is strictly increasing, and its
//   seqs are received and below next; every received seq is below next; every seq in [0, next)
//   is either in out or in lost, never both; lost lies in [0, next). new (given, frozen) is the
//   start state: next = 0 and out, recv, lost empty, so wf holds before the first packet.
//   set_int_range(lo, hi) is the set of ints k with lo <= k < hi. BANNED: `broadcast use` and
//   the vstd lemmas that prove contains-after-push for you; they would close the proof in one
//   line, and the lesson is the witness proof inside them.
// BANNED: broadcast, lemma_seq_contains_after_push, lemma_seq_concat_contains_all_elements, lemma_contains_to_index
//
// GUIDE
//   Entries R1–R6 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · on_packet
  1. Dup first: when seq < self.next, record seq in recv (assign the field a new Ghost value)
     and return Action::Dup. No other field changes.                                     R1 R2
  2. Otherwise let lo = self.next, and declare [lo, seq) lost: the old lost set united with
     set_int_range over that range (empty when seq == lo, so no `if` is needed).            R3
  3. Emit seq: push it onto out, set next to seq + 1, record seq in recv.                R1 R2
  4. In a proof block, help wf hold again (R1). Only its "in out or in lost" clause needs help:
     `contains` is an exists, so "k is in out" needs an index of out that holds k.
       seq itself    the last entry of the new out is seq                                  R4
       an old entry  every x that old(self).out@ contains, self.out@ contains: an
                     assert forall that chooses x's old index and names the index where
                     the new out holds x (W1 shows it for a prepend, which shifts every
                     entry by one; work out where a push leaves them)                 R5 R6 W1
     The other direction ("k is not in out") and the rest of wf need no help.
  5. Return Action::Emit when seq == lo, and Action::Gap { lo, hi: seq } otherwise.
  Checkpoints. Without step 4's line for seq: "postcondition not satisfied" on
  final(self).wf(), ✘ on its clause ….lost.to_iset().contains(k) ==
  !(….out.view().contains(clip(u64, k))). Without the assert forall of step 4: the same error
  on the same clause. Without the recv update of step 1: "postcondition not satisfied" on
  final(self).recv@ == old(self).recv@.insert(seq as int), ✘ ….recv == ….recv.insert(old(seq)).
  Without step 2: "postcondition not satisfied" on final(self).wf() and on the
  seq > old(self).next clause, ✘ ….lost == ….lost.union(set_int_range(…, old(seq))).
*/
// BEGIN SPEC
struct Arbiter {
    next: u64,
    out: Vec<u64>,
    recv: Ghost<Set<int>>,
    lost: Ghost<Set<int>>,
}

enum Action {
    Emit,
    Dup,
    Gap { lo: u64, hi: u64 },
}

impl Arbiter {
    spec fn wf(&self) -> bool {
        &&& forall|i: int, j: int| 0 <= i < j < self.out.len() ==> self.out[i] < self.out[j]
        &&& forall|i: int| 0 <= i < self.out.len()
            ==> self.out[i] < self.next && self.recv@.contains(self.out[i] as int)
        &&& forall|k: int| self.recv@.contains(k) ==> 0 <= k < self.next
        &&& forall|k: int| 0 <= k < self.next
            ==> (self.lost@.contains(k) <==> !self.out@.contains(k as u64))
        &&& forall|k: int| self.lost@.contains(k) ==> 0 <= k < self.next
    }

    fn new() -> (r: Arbiter)
        ensures
            r.wf(),
            r.next == 0,
            r.out@ == Seq::<u64>::empty(),
            r.recv@ == Set::<int>::empty(),
            r.lost@ == Set::<int>::empty(),
    {
        Arbiter { next: 0, out: Vec::new(), recv: Ghost(Set::empty()), lost: Ghost(Set::empty()) }
    }

    fn on_packet(&mut self, seq: u64) -> (a: Action)
        requires
            old(self).wf(),
            seq < u64::MAX,
        ensures
            final(self).wf(),
            final(self).recv@ == old(self).recv@.insert(seq as int),
            seq < old(self).next ==> a == Action::Dup
                && final(self).next == old(self).next
                && final(self).out@ == old(self).out@
                && final(self).lost@ == old(self).lost@,
            seq == old(self).next ==> a == Action::Emit
                && final(self).next == seq + 1
                && final(self).out@ == old(self).out@.push(seq)
                && final(self).lost@ == old(self).lost@,
            seq > old(self).next ==> a == (Action::Gap { lo: old(self).next, hi: seq })
                && final(self).next == seq + 1
                && final(self).out@ == old(self).out@.push(seq)
                && final(self).lost@ == old(self).lost@.union(
                    vstd::set_lib::set_int_range(old(self).next as int, seq as int))
                && forall|k: int| old(self).next <= k < seq ==> !old(self).recv@.contains(k),
// END SPEC
    {
        if seq < self.next {
            // WHY: recv records every arrival, a duplicate too; every other field stays as it was.
            self.recv = Ghost(self.recv@.insert(seq as int));
            return Action::Dup;
        }
        let lo = self.next;
        // WHY: set_int_range(lo, lo) is empty, so Emit (seq == lo) leaves lost as it was.
        self.lost = Ghost(self.lost@.union(vstd::set_lib::set_int_range(lo as int, seq as int)));
        self.out.push(seq);
        self.next = seq + 1;
        self.recv = Ghost(self.recv@.insert(seq as int));
        proof {
            // WHY: `contains` is an exists. "seq is in out" needs the index that holds it.
            assert(self.out@[self.out.len() - 1] == seq);
            // WHY: the same for each old entry: its old index holds it in the new out too.
            assert forall|x: u64| old(self).out@.contains(x) implies self.out@.contains(x) by {
                let i = choose|i: int| 0 <= i < old(self).out.len() && old(self).out@[i] == x;
                assert(self.out@[i] == x);
            }
        }
        if seq == lo {
            Action::Emit
        } else {
            Action::Gap { lo, hi: seq }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The code is three short branches (R1, R2, R3); the work is wf's "in out or in lost" clause.
    The verifier proves "k is not in out" by itself, but "k is in out" only from an index that
    holds k (R4, R5).
H2. After the push, two facts finish wf: the last entry of out is seq (R4), and every seq the old
    out contains, the new out contains (W1: choose the old index (R5) inside an assert forall
    (R6)). Use old(self).out@ for the old out.
H3. proof {
        assert(self.out@[self.out.len() - 1] == seq);
        assert forall|x: u64| old(self).out@.contains(x) implies self.out@.contains(x) by {
            let i = choose|i: int| 0 <= i < old(self).out.len() && old(self).out@[i] == x;
            assert(self.out@[i] == x);
        }
    }
*/
