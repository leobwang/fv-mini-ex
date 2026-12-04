// H065 | LSB-first bit writer | 1-1.5 h | struct wf() you write, View, &mut self, bit(x, i), by (bit_vector) with requires, bit_vector forall into a Seq ==, induction on drop_last, zero padding
// GOAL
//   A DEFLATE bit stream (RFC 1951 §3.1.1) fills each byte from its least significant bit up,
//   and writes non-Huffman fields (such as the block header below) least significant bit first.
//   Huffman codes go in most significant bit first, so a DEFLATE encoder bit-reverses a code
//   before passing it to write_bits. (M123, bits to number, reads its bits MSB first.)
//   bit(x, i) is bit i of the u64 word x (bit 0 is the least significant). byte_bits(b) is the 8
//   bits of byte b, bit 0 first; bytes_bits(s) is the bits of every byte of s, in order;
//   lsb_bits(v, k) is the k lowest bits of v, bit 0 first. A BitWriter keeps the finished bytes
//   out, plus nacc pending bits in the low bits of the byte acc: its view is bytes_bits(out@)
//   followed by lsb_bits(acc, nacc). You write its invariant wf, then new (an empty writer),
//   write_bits (append the k low bits of v, k <= 32) and finish (the bytes, with the last one
//   padded by zero bits up to a multiple of 8). Check value (given, proved): a DEFLATE block
//   header is BFINAL (1 bit, 1 = last block) = 1, then BTYPE (2 bits, block type; the value 1
//   means fixed Huffman codes), each written LSB first, so the stream is 1, 1, 0; padded with
//   zeros it is the byte 0x03.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and the three functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}
// END SPEC

// BEGIN SPEC
spec fn byte_bits(b: u8) -> Seq<bool> {
    Seq::new(8, |i: int| bit(b as u64, i as u64))
}

spec fn bytes_bits(s: Seq<u8>) -> Seq<bool>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { bytes_bits(s.drop_last()) + byte_bits(s.last()) }
}

spec fn lsb_bits(v: u64, k: nat) -> Seq<bool> {
    Seq::new(k, |i: int| bit(v, i as u64))
}

proof fn deflate_header_check_value()
    ensures
        bytes_bits(seq![0x03u8]) == lsb_bits(1, 1) + lsb_bits(1, 2) + lsb_bits(0, 5),
{
    assert(bytes_bits(seq![0x03u8]) == lsb_bits(1, 1) + lsb_bits(1, 2) + lsb_bits(0, 5)) by (compute);
}
// END SPEC

// MILESTONE (optional: change or delete)
// Pushing a byte appends its 8 bits.
proof fn lemma_bytes_bits_push(s: Seq<u8>, b: u8)
    ensures
        bytes_bits(s.push(b)) == bytes_bits(s) + byte_bits(b),
{
    assert(s.push(b).drop_last() =~= s);
}

// MILESTONE (optional: change or delete)
// 8 bits per byte.
proof fn lemma_bytes_bits_len(s: Seq<u8>)
    ensures
        bytes_bits(s).len() == 8 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_bytes_bits_len(s.drop_last());
    }
}

/* SKELETON · wf
  The writer's invariant: you choose its body. Every method requires it and gives it back, so it
  holds the facts about acc and nacc that the shifts and the padding rely on. One `&&&` conjunct
  per role (roles, not formulas):
    the byte is never full while pending   a full byte goes to out at once, so nacc stays a
                                           valid shift amount for a u8                       R2
    the pending byte is clean above nacc   every bit of acc at position nacc or higher is 0:
                                           push_bit ors the next bit in without clearing it
                                           first, and finish pushes acc as the last byte,
                                           whose top bits must be the zero padding           R3
  Write the second as one shift, (acc >> nacc) == 0 on u64 casts (`self.acc as u64` is fine in
  spec code): the bit_vector asserts below then take it as a single requires line, and the steps
  and counts in these SKELETONs assume that form. A forall with bit also works; then it is
  restated as a forall in those requires, and finish needs no assert of its own (step 3).
  Checkpoints (measured with the solution's methods). Without the first conjunct: "possible bit
  shift underflow/overflow" on the shift in push_bit, and "postcondition not satisfied" on
  finish's ensures. Without the second: "requires not satisfied" on the clean-above line of the
  bit_vector asserts in push_bit and finish.
*/
// BEGIN SPEC
struct BitWriter {
    out: Vec<u8>,
    acc: u8,
    nacc: u32,
}

impl View for BitWriter {
    type V = Seq<bool>;

    closed spec fn view(&self) -> Seq<bool> {
        bytes_bits(self.out@) + lsb_bits(self.acc as u64, self.nacc as nat)
    }
}

impl BitWriter {
    /// The writer's invariant: you choose the body.
    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& self.nacc < 8
        &&& (self.acc as u64) >> (self.nacc as u64) == 0
    }

    /* SKELETON · new
      1. The empty writer: no bytes, acc = 0, nacc = 0. Its view is the empty sequence with no
         proof.
      2. wf at these constants. If your clean-above clause uses a shift (or bit, which is one),
         the ordinary solver cannot evaluate it even at 0 and 0: shifts have no arithmetic
         meaning outside bit_vector. One `assert(<that clause at 0 and 0>) by (bit_vector);`
         before the literal, with no requires.                                             R1
      Checkpoint. Without the R1 assert: "postcondition not satisfied" on `w.wf()`.
    */
// BEGIN SPEC
    fn new() -> (w: Self)
        ensures
            w.wf(),
            w@ == Seq::<bool>::empty(),
// END SPEC
    {
        // WHY: `>>` has no arithmetic meaning for the ordinary solver, not even 0 >> 0.
        assert(0u64 >> 0u64 == 0) by (bit_vector);
        BitWriter { out: Vec::new(), acc: 0, nacc: 0 }
    }

    /* SKELETON · write_bits
      1. The milestone push_bit below appends one bit b. This is where the work is:
         a. Copy the fields into locals, a = self.acc and n = self.nacc. A bit_vector assert
            cannot mention self.acc: Verus stops with "unsupported for bit-vector".           R2
         b. The bit as a byte, bb: u8 = if b { 1 } else { 0 }, and the new pending byte
            acc = a | (bb << n). The shift amount n < 8 comes from wf.                        R2
         c. One bit_vector assert of three facts joined with &&: the bits below n are unchanged
            (a parenthesised forall over j: u64, `#[trigger]` on the new byte's
            bit(acc as u64, j), a term the goal mentions), bit n is b, and acc is clean above
            n + 1 (R3). Its requires, exactly four:
              hypothesis                  why                                          entry
              the definition of acc       the solver does not see the `let`            R2
              the definition of bb        the bool b as 1 or 0                         R2
              n < 8                       from wf; for n >= 8 the u8 shift bb << n is 0  R2
              a clean above n             from wf; it keeps acc's top bits 0           R3
            No =~= is needed afterwards: an `==` between sequences in an ensures is proved
            entry by entry, and the forall's trigger supplies each entry (R3).
         d. Full byte (n == 7): call the milestone lemma_bytes_bits_push for out@ and acc (R4),
            push acc onto out, reset acc and nacc to 0, and give wf at 0 the R1 assert again.
            Otherwise store acc and n + 1.
      2. write_bits: one loop, for i in 0..k, whose body calls self.push_bit with bit i of v,
         (v >> i) & 1 == 1. That is bit(v as u64, i as u64), and the verifier sees it by itself.
         Invariants. Inside the loop the `requires` are not known, so restate what you need (R6):
           k <= 32                         restated, so the shift v >> i is safe          R6
           self.wf()                       push_bit requires it                           R6
           the bits written so far         old(self)@ followed by the i low bits of v     R6
      Checkpoints. Without the bit_vector assert in push_bit: "postcondition not satisfied" on
      both its ensures. Without any one of its four requires: "bitvector assertion not
      satisfied". Without the lemma_bytes_bits_push call: "postcondition not satisfied" on the
      view ensures of push_bit. Without the R1 assert after the flush: "postcondition not
      satisfied" on `final(self).wf()`. Without k <= 32: "possible bit shift underflow/overflow"
      on the push_bit call line. Without self.wf(): "precondition not satisfied" on the push_bit
      call and "postcondition not satisfied" on `final(self).wf()`. Without the bits-so-far
      invariant: "postcondition not satisfied" on the view ensures of write_bits.
    */
// BEGIN SPEC
    fn write_bits(&mut self, v: u32, k: u32)
        requires
            old(self).wf(),
            k <= 32,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + lsb_bits(v as u64, k as nat),
// END SPEC
    {
        for i in 0..k
            invariant
                k <= 32,
                self.wf(),
                self@ == old(self)@ + lsb_bits(v as u64, i as nat),
        {
            self.push_bit((v >> i) & 1 == 1);
        }
    }

    // MILESTONE (optional: change or delete)
    // Append one bit; a full byte moves to out.
    fn push_bit(&mut self, b: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(b),
    {
        // WHY: a bit_vector assert cannot read self.acc; it speaks about these locals.
        let a = self.acc;
        let n = self.nacc;
        let bb: u8 = if b { 1 } else { 0 };
        let acc = a | (bb << n);
        assert((forall|j: u64| j < n ==> #[trigger] bit(acc as u64, j) == bit(a as u64, j)) && bit(acc as u64, n as u64) == b && (acc as u64) >> (n + 1) == 0) by (bit_vector)
            requires
                acc == a | (bb << n),
                bb == (if b { 1u8 } else { 0u8 }),
                n < 8,
                (a as u64) >> (n as u64) == 0,
                ;
        if n == 7 {
            proof { lemma_bytes_bits_push(self.out@, acc); }
            assert(0u64 >> 0u64 == 0) by (bit_vector);
            self.out.push(acc);
            self.acc = 0;
            self.nacc = 0;
        } else {
            self.acc = acc;
            self.nacc = n + 1;
        }
    }

    /* SKELETON · finish
      1. The length first. Prove the milestone lemma_bytes_bits_len (8 bits per byte) by
         induction on s.drop_last() (R5), and call it on self.out@, so that self@.len() % 8 is
         nacc.                                                                              R5
      2. Take out = self.out (finish owns self). With no pending bits, out is the answer: the
         padding is empty.
      3. Pending bits (nacc > 0): push acc as the last byte. Its bits are the nacc pending ones,
         then zeros. Copy acc and nacc into locals (R2), then one bit_vector assert: a forall
         over j: u64 with n <= j < 8 that bit j of acc is not set, `#[trigger]` on
         bit(a as u64, j). Its requires, exactly one: wf's clean-above clause, restated for the
         locals (R3). (If you wrote that clause with bit, it already is this forall: skip the
         assert.) Then the milestone lemma_bytes_bits_push for the new byte (R4).           R3 R4
      Checkpoints. Without the lemma_bytes_bits_len call, without the bit_vector assert, or
      without the lemma_bytes_bits_push call: "postcondition not satisfied" on the ensures.
      Without the assert's requires: "bitvector assertion not satisfied".
    */
// BEGIN SPEC
    fn finish(self) -> (r: Vec<u8>)
        requires
            self.wf(),
        ensures
            bytes_bits(r@) == self@ + Seq::new(((8 - self@.len() % 8) % 8) as nat, |_i: int| false),
// END SPEC
    {
        proof { lemma_bytes_bits_len(self.out@); }
        let mut out = self.out;
        if self.nacc > 0 {
            let a = self.acc;
            let n = self.nacc;
            // WHY: the zero padding is acc's own top bits, which wf keeps clean.
            assert(forall|j: u64| n <= j < 8 ==> !#[trigger] bit(a as u64, j)) by (bit_vector)
                requires
                    (a as u64) >> (n as u64) == 0,
                    ;
            proof { lemma_bytes_bits_push(out@, a); }
            out.push(a);
        }
        out
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. wf has two jobs: nacc below 8, and acc clean (all zero) from bit nacc up. push_bit is R2's
    locals plus R3's forall into a sequence ==, with R4's lemma and R1's zero fact when the byte
    is full (W1 is the same shape, clearing instead of or-ing). write_bits is R6's loop over
    push_bit. finish is W2 (length lemma, then push lemma) plus a padding fact like W3's, which
    comes from wf here instead of from a mask.
H2. The clean-above clause is `acc >> nacc == 0`, on u64 casts. push_bit's assert is about the
    locals a, n, bb, acc and needs four requires: the two `let`s, n < 8 and a >> n == 0 (R2, R3).
    The flush branch is lemma_bytes_bits_push(self.out@, acc) plus `0u64 >> 0u64 == 0`.
    finish: lemma_bytes_bits_len(self.out@), then for nacc > 0 a forall that bits n..7 of acc are
    0, and lemma_bytes_bits_push(out@, a).
H3. wf:        &&& self.nacc < 8
               &&& (self.acc as u64) >> (self.nacc as u64) == 0
    push_bit:  assert((forall|j: u64| j < n ==> #[trigger] bit(acc as u64, j) == bit(a as u64, j))
                   && bit(acc as u64, n as u64) == b && (acc as u64) >> (n + 1) == 0)
                   by (bit_vector) requires acc == a | (bb << n), bb == (if b { 1u8 } else { 0u8 }),
                   n < 8, (a as u64) >> (n as u64) == 0;
    The rest is H2's calls, the three invariants of SKELETON write_bits step 2, and finish's
    forall with that same clean-above clause as its one requires.
*/
