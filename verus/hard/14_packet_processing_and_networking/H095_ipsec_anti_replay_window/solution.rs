// H095 | IPsec anti-replay window | 45-90 min | ghost Set field, struct inv you write, u64 bitmap, variable shifts by (bit_vector), assert forall over bit positions, three-case update
// GOAL
//   RFC 4303 §3.4.3 anti-replay check for IPsec ESP. The receiver keeps a window over the last
//   64 sequence numbers: top is the highest sequence number accepted so far, and bit i of the
//   u64 bitmap bm (bit 0 is the least significant) records whether sequence number top - i was
//   accepted. The ghost set acc holds every sequence number accepted so far; exec code never
//   reads it. check_and_update(seq) must accept exactly when seq is ahead of the window
//   (seq > top), or inside it (top - seq < 64) and not in acc. An accepted seq joins acc, and
//   top becomes seq when seq > top. So no sequence number is ever accepted twice, and every
//   fresh one inside the window is accepted. You write the invariant inv that links bm to acc,
//   then new and check_and_update.
//   Subset: one security association; 64-bit extended sequence numbers that start at 1 and
//   never wrap (no inference of the high 32 bits); a fixed 64-packet window; every packet
//   already authenticated. As in the RFC, a packet older than the window (top - seq >= 64) is
//   rejected even if it was never seen.
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and the two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · inv
  The window's invariant: you choose its body. new must establish it and check_and_update must
  keep it. It is the only link between the bitmap and the ghost set, because exec code cannot
  read acc: the answer has to come from bm. One `&&&` conjunct per role (roles, not formulas):
    nothing accepted lies ahead     every accepted number is at most top. When the window
                                    moves up to seq, the positions for the numbers between
                                    the old top and seq must read as "not accepted"           R4
    the bitmap mirrors acc          on every bit position that names a sequence number (below
                                    64 and at most top, so that top - i is a real number; the
                                    milestones then reason only about those positions), the
                                    bit is 1 exactly when that number is in acc. State a bit
                                    in the form the milestones' ensures use                   R4
  Quantify the positions as u64, so a position goes into the shifts and the milestones without
  casts; the number at position i is then `(self.top - i) as u64`.
  Checkpoints (measured with the solution's other bodies; try them on a copy with
  `tools/check-file <copy>`). Without the first conjunct: "assertion failed" on the assert
  forall in lemma_advance. Without the second: "assertion failed" on the assert forall in
  lemma_advance and in lemma_mark, and "postcondition not satisfied" on check_and_update's
  `r == (…)`.
*/
// BEGIN SPEC
struct Replay {
    top: u64,
    bm: u64,
    acc: Ghost<Set<u64>>,
}

impl Replay {
    /// The window's invariant: you choose the body.
    spec fn inv(&self) -> bool
// END SPEC
    {
        // WHY: without this conjunct, the positions that a forward move uncovers (between the
        // old top and seq) could name numbers already in acc, and the reset bitmap would lie.
        &&& forall|x: u64| self.acc@.contains(x) ==> x <= self.top
        // WHY: i <= top, so top - i never goes below 0; the bit is stated as `(bm >> i) & 1`,
        // the shape the two bit lemmas' ensures use, so their instances match without rewriting.
        &&& forall|i: u64| i < 64 && i <= self.top ==>
                (((self.bm >> i) & 1 == 1) <==> self.acc@.contains((self.top - i) as u64))
    }

    /* SKELETON · new
      1. The literal is written for you: top 0, an empty bitmap, an empty ghost set (R6).
      2. inv at these constants. Its bitmap conjunct is about shifts of the constant 0, which the
         ordinary solver cannot evaluate: one bit_vector assert of a forall over the positions,
         before the literal.                                                                R2
      Checkpoint (on a copy, `tools/check-file <copy>`). Without the R2 assert: "postcondition
      not satisfied" on `r.inv()`.
    */
// BEGIN SPEC
    fn new() -> (r: Replay)
        ensures
            r.inv(),
            r.top == 0,
            r.acc@ == Set::<u64>::empty(),
// END SPEC
    {
        // WHY: the ordinary solver cannot evaluate `(0 >> i) & 1`, even on the constant 0.
        assert(forall|i: u64| i < 64 ==> (0u64 >> i) & 1 == 0) by (bit_vector);
        Replay { top: 0, bm: 0, acc: Ghost(Set::empty()) }
    }

    /* SKELETON · check_and_update
      Three cases on the old top. In each accepting case, call the milestone lemma on the struct
      value *self BEFORE the fields change (its ensures is inv of the new literal), then assign
      the fields, the ghost set included (R6). W1 has this shape on a parking lot.
      1. Ahead, seq > top: d = seq - top. The new bitmap is the old one shifted up by d, with
         bit 0 set for seq; when d >= 64 it is bit 0 alone, since nothing of the old window
         survives and an exec shift by 64 or more is an error (R5). lemma_advance gives inv for
         (seq, new bitmap, acc plus seq). Return true.                                   R5 R6
      2. Too old, top - seq >= 64: return false, before anything shifts by that amount.      R5
      3. In the window, d = top - seq < 64: seq's bit is bit d, and inv at position d says
         whether seq is in acc. Set: a replay, return false. Clear: lemma_mark gives inv for bm
         with bit d set and acc plus seq; set the bit, add seq to acc, return true.           R6
      The milestones:
        lemma_shl_bit, lemma_set_bit   one bit_vector assert each, with requires (R1)         R1
        lemma_advance                  an assert forall over the new positions (R4). Inside,
                                       the two shapes of the new bitmap: for d >= 64 a bit
                                       fact about the constant 1 (R2); for d < 64 both bit
                                       lemmas, lemma_set_bit at position 0, which matches the
                                       code's `| 1` only after a bit_vector assert about the
                                       constant shift (R3)                               R2 R3 R4
        lemma_mark                     an assert forall over the positions of the new
                                       literal, with lemma_set_bit at each position           R4
      Checkpoints. Without the lemma_advance call, or without the lemma_mark call: "postcondition
      not satisfied" on `final(self).inv()`. Without the d >= 64 case in step 1: "possible bit
      shift underflow/overflow" on the shift. Without step 2: the same error, on the bit test of
      step 3. Without the acc update in step 1: "postcondition not satisfied" on
      `final(self).inv()` and on `r ==> final(self).acc@ == old(self).acc@.insert(seq)`. In
      lemma_advance, without any one of its four facts (the constant-1 fact, the constant-shift
      fact, either lemma call): "assertion failed" on its assert forall; the same in lemma_mark
      without its lemma call. Without the requires of a bit lemma's bit_vector assert:
      "bitvector assertion not satisfied".
    */
// BEGIN SPEC
    fn check_and_update(&mut self, seq: u64) -> (r: bool)
        requires
            old(self).inv(),
            seq >= 1,
        ensures
            final(self).inv(),
            r == (seq > old(self).top || (old(self).top - seq < 64 && !old(self).acc@.contains(seq))),
            r ==> final(self).acc@ == old(self).acc@.insert(seq),
            !r ==> final(self).acc@ == old(self).acc@,
            final(self).top == if seq > old(self).top { seq } else { old(self).top },
// END SPEC
    {
        if seq > self.top {
            let d = seq - self.top;
            // WHY: an exec shift by 64 or more is an error; nothing of the old window survives.
            let nbm: u64 = if d >= 64 { 1 } else { (self.bm << d) | 1 };
            proof { lemma_advance(*self, seq, nbm); }
            self.bm = nbm;
            self.top = seq;
            self.acc = Ghost(self.acc@.insert(seq));
            true
        } else {
            let d = self.top - seq;
            // WHY: too old, rejected even if fresh (RFC 4303); also keeps the shift below 64.
            if d >= 64 {
                return false;
            }
            if (self.bm >> d) & 1 == 1 {
                false
            } else {
                proof { lemma_mark(*self, seq); }
                self.bm = self.bm | (1u64 << d);
                self.acc = Ghost(self.acc@.insert(seq));
                true
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// Shifting bm up by s: positions below s read 0, position i >= s reads bit i - s of bm.
proof fn lemma_shl_bit(bm: u64, s: u64, i: u64)
    requires
        s < 64,
        i < 64,
    ensures
        ((bm << s) >> i) & 1 == if i < s { 0 } else { (bm >> ((i - s) as u64)) & 1 },
{
    // WHY: the bit-vector solver sees only these requires, not the fn's own. Only i < 64 is
    // needed (a shift by 64 or more is 0 here); s < 64 is harmless.
    assert(((bm << s) >> i) & 1 == if i < s { 0 } else { (bm >> ((i - s) as u64)) & 1 }) by (bit_vector)
        requires s < 64, i < 64;
}

// MILESTONE (optional: change or delete)
// Setting bit d: position d reads 1, every other position is unchanged.
proof fn lemma_set_bit(bm: u64, d: u64, i: u64)
    requires
        d < 64,
        i < 64,
    ensures
        ((bm | (1u64 << d)) >> i) & 1 == if i == d { 1 } else { (bm >> i) & 1 },
{
    assert(((bm | (1u64 << d)) >> i) & 1 == if i == d { 1u64 } else { (bm >> i) & 1 }) by (bit_vector)
        requires d < 64, i < 64;
}

// MILESTONE (optional: change or delete)
// Moving the window up to seq (shift, or reset when it moves 64 or more) keeps inv.
proof fn lemma_advance(r: Replay, seq: u64, nbm: u64)
    requires
        r.inv(),
        seq > r.top,
        nbm == (if seq - r.top >= 64 { 1u64 } else { (r.bm << ((seq - r.top) as u64)) | 1 }),
    ensures
        (Replay { top: seq, bm: nbm, acc: Ghost(r.acc@.insert(seq)) }).inv(),
{
    let d = (seq - r.top) as u64;
    assert forall|i: u64| i < 64 && i <= seq implies
        (((nbm >> i) & 1 == 1) <==> r.acc@.insert(seq).contains((seq - i) as u64)) by {
        if d >= 64 {
            // WHY: a reset bitmap: only position 0 (seq itself) reads 1.
            assert((1u64 >> i) & 1 == if i == 0 { 1u64 } else { 0 }) by (bit_vector);
        } else {
            // WHY: the code writes `| 1`; lemma_set_bit speaks of `1 << 0`.
            assert(1u64 << 0u64 == 1) by (bit_vector);
            lemma_set_bit(r.bm << d, 0, i);
            lemma_shl_bit(r.bm, d, i);
        }
    }
}

// MILESTONE (optional: change or delete)
// Marking seq inside the window (setting its bit) keeps inv.
proof fn lemma_mark(r: Replay, seq: u64)
    requires
        r.inv(),
        seq <= r.top,
        r.top - seq < 64,
    ensures
        (Replay { top: r.top, bm: r.bm | (1u64 << ((r.top - seq) as u64)), acc: Ghost(r.acc@.insert(seq)) }).inv(),
{
    let d = (r.top - seq) as u64;
    let nbm = r.bm | (1u64 << d);
    assert forall|i: u64| i < 64 && i <= r.top implies
        (((nbm >> i) & 1 == 1) <==> r.acc@.insert(seq).contains((r.top - i) as u64)) by {
        lemma_set_bit(r.bm, d, i);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv has two jobs: acc has nothing above top, and bm mirrors acc on the window, read from top
    downward (the guide's Lot.inv, with spot k replaced by the number top - i). new is R2.
    check_and_update is W1's shape three times over: guard the shift (R5), call the lemma on
    *self, assign the fields together (R6). The milestones hold all the bit work: R1 for the two
    bit lemmas, R4 (with R2 and R3 inside) for lemma_advance and lemma_mark.
H2. inv: every x in acc has x <= top; for i: u64 with i < 64 && i <= top, bit i of bm is 1
    exactly when acc contains (top - i) as u64. new: a bit_vector forall that (0 >> i) & 1 == 0.
    Ahead: nbm = if d >= 64 { 1 } else { (bm << d) | 1 }. lemma_advance: assert forall over
    i < 64 && i <= seq; for d >= 64 the fact (1 >> i) & 1 == (if i == 0 { 1 } else { 0 }); for
    d < 64 the fact 1 << 0 == 1, then lemma_set_bit(r.bm << d, 0, i) and lemma_shl_bit(r.bm, d, i).
    lemma_mark: lemma_set_bit(r.bm, d, i) inside the assert forall.
H3. inv:  &&& forall|x: u64| self.acc@.contains(x) ==> x <= self.top
          &&& forall|i: u64| i < 64 && i <= self.top ==>
                  (((self.bm >> i) & 1 == 1) <==> self.acc@.contains((self.top - i) as u64))
    new:  assert(forall|i: u64| i < 64 ==> (0u64 >> i) & 1 == 0) by (bit_vector);
    bit lemmas: assert(<the ensures, with 1u64 for the literal 1>) by (bit_vector)
                    requires s < 64, i < 64;   (d < 64 in lemma_set_bit; only i < 64 is needed)
    ahead:  let d = seq - self.top; let nbm: u64 = if d >= 64 { 1 } else { (self.bm << d) | 1 };
            proof { lemma_advance(*self, seq, nbm); }  then assign bm, top, acc; true
    window: let d = self.top - seq; if d >= 64 { return false; }
            if (self.bm >> d) & 1 == 1 { false } else { proof { lemma_mark(*self, seq); } … }
*/
