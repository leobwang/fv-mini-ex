// M222 | Poll a CQ by its owner bit | 15-20 min | by (bit_vector) index split, wrapping u32 index with a ghost nat mirror, Ghost fields, quantified ring invariant, forall instance at a computed index, Option result with is and <==>
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only; this problem is one completion queue
//   (CQ): a ring of 8 slots where the NIC reports finished work requests. A slot holds a CQE
//   (completion queue entry) Cqe { wr_id, owner }. The NIC numbers its entries l = 0, 1, 2, ...
//   and writes entry l into slot l % 8 with owner bit (l / 8) % 2, the parity of its pass round
//   the ring. Every slot starts with owner 1. The driver keeps a 32-bit consumer index ci and
//   polls with an mlx5-like owner-bit test: slot ci & 7 holds a new CQE exactly when its owner
//   equals (ci >> 3) & 1. Ghost state: hist, the wr_ids the NIC has written, in order (n is
//   hist.len()), and ci_g, the unbounded number of entries polled, so ci == ci_g % 2^32. The
//   frozen wf says that ci_g <= n <= ci_g + 8 (the NIC never overwrites an unpolled entry), and
//   which entry each slot holds. (1) lemma_ring_index: the mask forms equal the arithmetic ones.
//   (2) nic_write: the NIC writes entry n, given its own 32-bit producer index pi == n % 2^32.
//   (3) poll: return Some(hist[ci_g]) and advance ci and ci_g exactly when ci_g < n, else return
//   None with ci_g unchanged. So poll never returns a stale CQE left from the previous pass.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Cqe {
    wr_id: u64,
    owner: u8,
}

struct Cq {
    slots: Vec<Cqe>,
    ci: u32,
    ci_g: Ghost<nat>,
    hist: Ghost<Seq<u64>>,
}

impl Cq {
    spec fn wf(&self) -> bool {
        let n = self.hist@.len();
        &&& self.slots.len() == 8
        &&& self.ci == self.ci_g@ % 0x1_0000_0000
        &&& self.ci_g@ <= n <= self.ci_g@ + 8
        &&& forall|l: int| n - 8 <= l < n && 0 <= l ==>
                #[trigger] self.slots@[l % 8] == (Cqe { wr_id: self.hist@[l], owner: ((l / 8) % 2) as u8 })
        &&& forall|i: int| n <= i < 8 ==> #[trigger] self.slots@[i].owner == 1
    }
}
// END SPEC

// Adding a multiple of 16 changes neither the slot nor the pass parity.
proof fn lemma_add_sixteens(c: int, q: int)
    ensures
        (c + 16 * q) % 8 == c % 8,
        ((c + 16 * q) / 8) % 2 == (c / 8) % 2,
{
    assert((c + 16 * q) / 8 == c / 8 + 2 * q);
}

// 2^32 is a multiple of 16, so g and its low 32 bits c have the same slot and pass parity.
proof fn lemma_low_bits(c: int, g: int)
    requires
        c == g % 0x1_0000_0000,
    ensures
        c % 8 == g % 8,
        (c / 8) % 2 == (g / 8) % 2,
{
    let q = 0x1000_0000 * (g / 0x1_0000_0000);
    assert(g == c + 16 * q);
    lemma_add_sixteens(c, q);
}

/* SKELETON · lemma_ring_index
  1. Prove each mask fact about c alone, with by (bit_vector): c & 7 is c % 8, and
     (c >> 3) & 1 is (c / 8) % 2. bit_vector sees neither g nor the requires.               R1 R2
  2. Nothing more: from c == g % 2^32 the verifier gets c % 8 == g % 8 and
     (c / 8) % 2 == (g / 8) % 2 by itself, since 16 divides 2^32.                             R3
  Checkpoints. Without the step-1 assert for &: "postcondition not satisfied" on the c & 7
  clause. Without the one for >>: "postcondition not satisfied" on the (c >> 3) & 1 clause.
  The fact written about g inside bit_vector, (c & 7) as int == g % 8: rejected before
  verification, "IntRange error: expected finite-width integer for bit-vector, got Int(Nat)".
  A wrong constant (c & 7 == c % 16): "bitvector assertion not satisfied".
*/
// BEGIN SPEC
proof fn lemma_ring_index(c: u32, g: nat)
    requires
        c == g % 0x1_0000_0000,
    ensures
        (c & 7) as int == g % 8,
        ((c >> 3) & 1) as int == (g / 8) % 2,
// END SPEC
{
    // WHY: only for speed: the arithmetic apart from the masks.
    lemma_low_bits(c as int, g as int);
    assert(c & 7 == c % 8) by (bit_vector);
    assert((c >> 3) & 1 == (c / 8) % 2) by (bit_vector);
}

// Entry n - 8 is in the same slot as entry n, written on the pass before.
proof fn lemma_pass_before(n: int)
    requires
        n >= 8,
    ensures
        (n - 8) % 8 == n % 8,
        ((n - 8) / 8) % 2 != (n / 8) % 2,
{
    assert((n - 8) / 8 == n / 8 - 1);
}

// The owner bit in the slot of entry ci_g tells whether that entry has been written.
proof fn lemma_owner_test(q: Cq)
    requires
        q.wf(),
    ensures
        q.ci_g@ < q.hist@.len() ==>
            q.slots@[q.ci_g@ as int % 8].owner == (q.ci_g@ as int / 8) % 2
            && q.slots@[q.ci_g@ as int % 8].wr_id == q.hist@[q.ci_g@ as int],
        q.ci_g@ == q.hist@.len() ==>
            q.slots@[q.ci_g@ as int % 8].owner != (q.ci_g@ as int / 8) % 2,
{
    let n = q.hist@.len();
    if q.ci_g@ == n && n >= 8 {
        // WHY: the stale case. The slot then holds entry n - 8, and wf's forall describes it only
        // at the index (n - 8) % 8, a term nothing else mentions.
        lemma_pass_before(n as int);
        assert(q.slots@[(n - 8) % 8].owner == (((n - 8) / 8) % 2) as u8);
    }
}

impl Cq {
    /* SKELETON · nic_write
      1. Call lemma_ring_index(pi, n) in a proof block, n = self.hist@.len(): now pi & 7 is the
         slot n % 8 and (pi >> 3) & 1 the pass parity (n / 8) % 2.                         R3 W1
      2. Write the CQE: self.slots.set at index (pi & 7) as usize, owner ((pi >> 3) & 1) as u8.
      3. Record it in the ghost history: self.hist = Ghost(self.hist@.push(wr_id)).           R5
      4. Nothing else: wf's window moves from [n - 8, n) to [n - 7, n + 1). Entry n replaces
         entry n - 8 in slot n % 8, and the verifier checks that every other slot keeps its
         entry by itself (division by the literal 8 is linear arithmetic for it).
      The spec does not force the masks: here pi % 8 and (pi / 8) % 2 also verify, with no
      lemma call. The masks are what the hardware computes, so this skeleton uses them. In poll
      the lemma is needed in either form.
      Checkpoints. Without step 1: "precondition not satisfied" on self.slots.set, and
      "postcondition not satisfied" on final(self).wf() (plus a harmless "recommendation not
      met" on the as u8 cast). Without step 3: "postcondition not satisfied" on
      final(self).wf() and on the hist clause.
    */
// BEGIN SPEC
    fn nic_write(&mut self, pi: u32, wr_id: u64)
        requires
            old(self).wf(),
            pi == old(self).hist@.len() % 0x1_0000_0000,
            old(self).hist@.len() < old(self).ci_g@ + 8,
        ensures
            final(self).wf(),
            final(self).hist@ == old(self).hist@.push(wr_id),
            final(self).ci_g@ == old(self).ci_g@,
// END SPEC
    {
        proof {
            lemma_ring_index(pi, self.hist@.len());
        }
        let s = (pi & 7) as usize;
        let o = ((pi >> 3) & 1) as u8;
        self.slots.set(s, Cqe { wr_id, owner: o });
        self.hist = Ghost(self.hist@.push(wr_id));
    }

    /* SKELETON · poll
      1. Call lemma_ring_index(self.ci, self.ci_g@). Slot s = (self.ci & 7) as usize, expected
         owner ph = ((self.ci >> 3) & 1) as u8.                                           R3 W1
      2. If self.slots[s].owner != ph, return None and change nothing. The verifier proves
         ci_g == n there by itself: if ci_g < n, entry ci_g lies in wf's window, in slot s,
         with owner ph, and the read of self.slots[s] fires wf's forall at it.                R7
      3. The owner matched, so in a proof block prove that ci_g == n is impossible (the stale
         case). Work out which entry slot s holds when ci_g == n. For n < 8 the slot was never
         written, and wf's second forall (owner 1) fires by itself. For n >= 8, assert a fact
         about that slot, written at the index where wf's window forall describes it, so the
         forall fires there. Its owner is the other parity, which the verifier then sees.     R6
      4. Read self.slots[s].wr_id, then ci = ci.wrapping_add(1) and ci_g = Ghost(ci_g + 1),
         and return Some(wr_id).                                                     R4 R5 W2
      The solution proves steps 2 and 3 in a lemma about *self, only for speed. The checkpoints are
      for a body with the assert of step 3 in poll itself.
      Checkpoints. Without step 1: "precondition not satisfied" on both self.slots[s] reads
      (s < 8 is not known) and "postcondition not satisfied" on the <==> clause. Without the
      step-3 assert: "postcondition not satisfied" on final(self).wf() and on
      r is Some <==> old(self).ci_g@ < old(self).hist@.len() (the input: n >= 8, ci_g == n,
      the slot still holding the entry from the previous pass). Advancing ci with self.ci + 1:
      "possible arithmetic underflow/overflow". The "recommendation not met" notes printed with
      these are harmless.
    */
// BEGIN SPEC
    fn poll(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).hist@ == old(self).hist@,
            r is Some <==> old(self).ci_g@ < old(self).hist@.len(),
            r is Some ==> r->0 == old(self).hist@[old(self).ci_g@ as int]
                && final(self).ci_g@ == old(self).ci_g@ + 1,
            r is None ==> final(self).ci_g@ == old(self).ci_g@,
// END SPEC
    {
        proof {
            lemma_ring_index(self.ci, self.ci_g@);
            // WHY: only for speed: step 3's stale case and the fresh entry, apart from the exec code.
            lemma_owner_test(*self);
        }
        let s = (self.ci & 7) as usize;
        let ph = ((self.ci >> 3) & 1) as u8;
        if self.slots[s].owner != ph {
            return None;
        }
        let w = self.slots[s].wr_id;
        // WHY: ci is a 32-bit hardware index; it wraps, and ci == ci_g % 2^32 still holds.
        self.ci = self.ci.wrapping_add(1);
        self.ci_g = Ghost(self.ci_g@ + 1);
        Some(w)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the mask facts about c with bit_vector (R1, R2) and let the verifier carry them to g
    (R3). In both methods, call the lemma first, then index slots with the mask (W1). Ghost
    fields change by assignment (R5).
H2. nic_write is the lemma call, one set and the hist push. poll: on an owner mismatch return
    None. On a match, the iff needs ci_g < n, so rule out ci_g == n: the slot then holds the
    entry 8 before n, with the other parity (or, for n < 8, the initial owner 1). wf's forall
    describes that entry only at its own index term, so mention it (R6, W2).
H3. proof {
        let n = self.hist@.len();
        if self.ci_g@ == n && n >= 8 {
            assert(self.slots@[(n - 8) % 8].owner == (((n - 8) / 8) % 2) as u8);
        }
    }
*/
