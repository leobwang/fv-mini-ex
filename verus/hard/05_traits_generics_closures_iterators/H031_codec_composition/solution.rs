// H031 | Composable binary codecs | 45-75 min | trait proof fn laws, static spec fn, blanket generic impl, Option<(T, nat)> match, Seq concat and subrange, =~= under a spec fn, &mut Vec out-parameter
// GOAL
//   A Codec turns a value into bytes and back. x.enc() is the encoding of x (a Seq<u8>). dec(s) is
//   a static spec fn (no self; written T::dec(s)): the value at the front of the bytes s and the
//   number n of bytes it used, as Some((x, n)), or None. Every impl proves two laws, which are
//   proof fns of the trait: roundtrip (decoding x.enc() followed by any bytes rest gives back x
//   and x.enc().len()) and dec_len (dec never uses more bytes than s has). encode(out) appends
//   x.enc() to the Vec out; decode(buf, pos) runs dec on buf from position pos and returns the
//   value and the position just after it. Implement Codec for u8 (one byte), for u16 (two bytes,
//   low byte first) and, generically, for Pair<A, B> of any two codecs (a's bytes, then b's).
//   Their enc and dec are frozen. Inside Pair's impl, A and B are unknown types, so Pair's laws
//   come only from A's and B's laws. Then write write_then_read: encode x at the end of buf and
//   decode it back from the old end. The frozen client runs it on a packet header
//   Pair<u16, Pair<u8, u16>> (port, flags, length) after a 3-byte prefix.
//
// GUIDE
//   Entries R1–R10, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each impl and each Pair method below has a SKELETON: the order in which those entries are
//   used. The SKELETONs of Pair's roundtrip and decode say where the three milestones above the
//   impl are used (lemma_dec_in_bounds serves decode, not dec_len).

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Codec: Sized {
    spec fn enc(self) -> Seq<u8>;

    spec fn dec(s: Seq<u8>) -> Option<(Self, nat)>;

    proof fn roundtrip(x: Self, rest: Seq<u8>)
        ensures
            Self::dec(x.enc() + rest) == Some((x, x.enc().len())),
    ;

    proof fn dec_len(s: Seq<u8>)
        ensures
            Self::dec(s) matches Some((_, n)) ==> n <= s.len(),
    ;

    fn encode(&self, out: &mut Vec<u8>)
        ensures
            final(out)@ == old(out)@ + self.enc(),
    ;

    fn decode(buf: &Vec<u8>, pos: usize) -> (r: Option<(Self, usize)>)
        requires
            pos <= buf.len(),
        ensures
            match Self::dec(buf@.subrange(pos as int, buf.len() as int)) {
                None => r is None,
                Some((x, n)) => r == Some((x, (pos + n) as usize)),
            },
    ;
}
// END SPEC

/* SKELETON · u8's encode and decode
  Inside this impl enc and dec have bodies, so the verifier unfolds them (R1). That is why the
  empty bodies of roundtrip and dec_len already verify: leave them. Pair's laws will need work.  R1
  1. encode: push the byte onto out. After the push, out@ is old(out)@ + seq![*self] by itself.
  2. decode: if pos < buf.len(), return the byte at pos with pos + 1; otherwise None. The ensures
     reads buf@.subrange(pos, len)[0], which the verifier knows is buf[pos].
  Checkpoints. With a body left as the stub: "postcondition not satisfied", pointing at that fn's
  `ensures` in the trait.
*/
impl Codec for u8 {
    // BEGIN SPEC
    spec fn enc(self) -> Seq<u8> {
        seq![self]
    }

    spec fn dec(s: Seq<u8>) -> Option<(u8, nat)> {
        if s.len() >= 1 {
            Some((s[0], 1nat))
        } else {
            None
        }
    }
    // END SPEC

    proof fn roundtrip(x: u8, rest: Seq<u8>) {
    }

    proof fn dec_len(s: Seq<u8>) {
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }

    fn decode(buf: &Vec<u8>, pos: usize) -> (r: Option<(u8, usize)>) {
        if pos < buf.len() {
            Some((buf[pos], pos + 1))
        } else {
            None
        }
    }
}

/* SKELETON · u16's encode and decode
  As for u8, the laws verify with empty bodies (R1).                                          R1
  1. encode: push the low byte (*self % 256) as u8, then the high byte (*self / 256) as u8.
  2. decode: first ask whether two bytes are left, as buf.len() - pos >= 2 (pos + 2 can
     overflow). Then read the two bytes, widen each to u16, and return lo + 256 * hi with
     pos + 2. The sum is at most 255 + 256 * 255 = 65535, so it fits. No assert is needed for
     that: a u8 widened with `as u16` is known to be at most 255 by itself.                      R2
  Checkpoints. Testing `pos + 2 <= buf.len()` instead: "possible arithmetic underflow/overflow"
  on that line.
*/
impl Codec for u16 {
    // BEGIN SPEC
    spec fn enc(self) -> Seq<u8> {
        seq![(self % 256) as u8, (self / 256) as u8]
    }

    spec fn dec(s: Seq<u8>) -> Option<(u16, nat)> {
        if s.len() >= 2 {
            Some(((s[0] + 256 * s[1]) as u16, 2nat))
        } else {
            None
        }
    }
    // END SPEC

    proof fn roundtrip(x: u16, rest: Seq<u8>) {
    }

    proof fn dec_len(s: Seq<u8>) {
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.push((*self % 256) as u8);
        out.push((*self / 256) as u8);
    }

    fn decode(buf: &Vec<u8>, pos: usize) -> (r: Option<(u16, usize)>) {
        if buf.len() - pos >= 2 {  // WHY: pos + 2 <= buf.len() could overflow
            let lo = buf[pos] as u16;
            let hi = buf[pos + 1] as u16;
            Some((lo + 256 * hi, pos + 2))
        } else {
            None
        }
    }
}

// BEGIN SPEC
struct Pair<A, B> {
    a: A,
    b: B,
}
// END SPEC

// MILESTONE (optional: change or delete)
// Decoding a T from x's encoding followed by y and then rest gives back x: roundtrip, once the
// bytes are regrouped as x.enc() + (y + rest).
proof fn lemma_dec_first<T: Codec>(x: T, y: Seq<u8>, rest: Seq<u8>)
    ensures
        T::dec(x.enc() + y + rest) == Some((x, x.enc().len())),
{
    assert(x.enc() + y + rest =~= x.enc() + (y + rest));
    T::roundtrip(x, y + rest);
}

// MILESTONE (optional: change or delete)
// dec_len at an offset: what T decodes from position p of s ends inside s.
proof fn lemma_dec_in_bounds<T: Codec>(s: Seq<u8>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        T::dec(s.subrange(p, s.len() as int)) matches Some((_, n)) ==> p + n <= s.len(),
{
    T::dec_len(s.subrange(p, s.len() as int));
}

// MILESTONE (optional: change or delete)
// Skipping n more bytes after position p is the same as starting at p + n.
proof fn lemma_dec_shift<T: Codec>(s: Seq<u8>, p: int, n: int)
    requires
        0 <= p,
        0 <= n,
        p + n <= s.len(),
    ensures
        T::dec(s.subrange(p, s.len() as int).subrange(n, s.len() - p)) == T::dec(
            s.subrange(p + n, s.len() as int),
        ),
{
    assert(s.subrange(p, s.len() as int).subrange(n, s.len() - p) =~= s.subrange(p + n, s.len() as int));
}

impl<A: Codec, B: Codec> Codec for Pair<A, B> {
    // BEGIN SPEC
    spec fn enc(self) -> Seq<u8> {
        self.a.enc() + self.b.enc()
    }

    spec fn dec(s: Seq<u8>) -> Option<(Pair<A, B>, nat)> {
        match A::dec(s) {
            None => None,
            Some((a, n)) => match B::dec(s.subrange(n as int, s.len() as int)) {
                None => None,
                Some((b, m)) => Some((Pair { a, b }, n + m)),
            },
        }
    }
    // END SPEC

    /* SKELETON · roundtrip
      Here A and B are unknown: A::dec and B::dec have no body, and the only facts about them are
      their laws, called as lemmas A::roundtrip(…) and B::roundtrip(…) (R3, R4). Let s be
      x.enc() + rest, that is (a's bytes + b's bytes) + rest; Pair's dec reads A from s, then B
      from what follows.
      1. A's part. A::roundtrip(x.a, t) speaks of A::dec(x.a.enc() + t), and s is grouped the
         other way. Regroup with =~= (R5), then call A's law with t = b's bytes + rest. The
         milestone lemma_dec_first is exactly this step.                                        R5, R4
      2. What B reads: s from position x.a.enc().len() on is b's bytes + rest. Say so with one
         =~= (R6).                                                                              R6
      3. B's part: call B's law on x.b and rest.                                                R4
      Then Pair { a: x.a, b: x.b } == x, and the lengths add up, by themselves.
      Checkpoints. Without any one of steps 1, 2 or 3: "postcondition not satisfied", pointing at
      roundtrip's `ensures` in the trait. Inside lemma_dec_first, without the =~= or without the
      law call: "postcondition not satisfied" on its own ensures.
    */
    proof fn roundtrip(x: Pair<A, B>, rest: Seq<u8>) {
        lemma_dec_first(x.a, x.b.enc(), rest);
        let s = x.enc() + rest;
        // WHY: B::dec runs on s after a's bytes; the verifier does not see that this is x.b.enc() + rest
        assert(s.subrange(x.a.enc().len() as int, s.len() as int) =~= x.b.enc() + rest);
        B::roundtrip(x.b, rest);
    }

    /* SKELETON · dec_len
      1. A's law on s gives n <= s.len() for the n that A::dec(s) returns.                     R4
      2. To use B's law you must name that n: match on A::dec(s), and in the Some((_, n)) arm call
         B's law on the rest of s from n (R7).                                                  R7
      Checkpoints. Without step 1 or without step 2: "postcondition not satisfied", pointing at
      dec_len's `ensures` in the trait (✘ `n <= old(s).len()`).
    */
    proof fn dec_len(s: Seq<u8>) {
        A::dec_len(s);
        match A::dec(s) {
            None => {},
            Some((_, n)) => {
                B::dec_len(s.subrange(n as int, s.len() as int));
            },
        }
    }

    /* SKELETON · encode
      1. Encode a into out, then b. Each call's ensures describes out after it (R8). The ensures
         wants old(out)@ + (a's bytes + b's bytes); the two calls give (old + a's) + b's. An ==
         between two Seqs written in an ensures is proved element by element, so no =~= is
         needed.                                                                                R8
      Checkpoints. Without either call: "postcondition not satisfied", pointing at encode's
      `ensures` in the trait.
    */
    fn encode(&self, out: &mut Vec<u8>) {
        self.a.encode(out);
        self.b.encode(out);
    }

    /* SKELETON · decode
      1. Before the first call, show that what A decodes from pos ends inside buf: the milestone
         lemma_dec_in_bounds, in a proof block (R9). Without it, A::decode's returned position p
         is only (pos + n) as usize, a cast that the verifier cannot undo.                      R9
      2. Call A::decode(buf, pos) and match. None: return None. Some((a, p)): p == pos + n and
         p <= buf.len(), which is B::decode's requires.
      3. Pair's dec runs B on the subrange of the subrange; B::decode(buf, p) speaks of the
         subrange from p. The milestone lemma_dec_shift with n = p - pos says they decode alike
         (R10).                                                                                  R10
      4. Call B::decode(buf, p) and match. None: None. Some((b, q)): return Pair { a, b } with q.
         W2 is the same order on other objects.                                                 W2
      Checkpoints. Without step 1: "postcondition not satisfied", pointing at decode's `ensures`
      in the trait, and "precondition not satisfied" at the lemma_dec_shift call (✘ `0 <= tmp%`
      and ✘ `pos + tmp% <= tmp%.len()`: p - pos is unknown).
      Without step 3: "postcondition not satisfied" only. Inside the milestones: without the
      dec_len call, or without the =~=, each "postcondition not satisfied" on its own ensures.
    */
    fn decode(buf: &Vec<u8>, pos: usize) -> (r: Option<(Pair<A, B>, usize)>) {
        // WHY: without it, A::decode's position is only (pos + n) as usize, and p - pos is unknown
        proof { lemma_dec_in_bounds::<A>(buf@, pos as int); }
        match A::decode(buf, pos) {
            None => None,
            Some((a, p)) => {
                proof { lemma_dec_shift::<B>(buf@, pos as int, p - pos); }
                match B::decode(buf, p) {
                    None => None,
                    Some((b, q)) => Some((Pair { a, b }, q)),
                }
            },
        }
    }
}

/* SKELETON · write_then_read
  1. Remember the old end, pos = buf.len(), then encode x into buf.                             R8
  2. In a proof block: roundtrip on *x with rest = Seq::empty() (R4; x is a reference, so the law
     takes *x). Then say with =~= that buf@ from pos on is x.enc() (R6).                         R4, R6
  3. Return T::decode(buf, pos). Its ensures, with step 2, is the second ensures.
  The law speaks of T::dec(x.enc() + Seq::empty()) and decode of T::dec(x.enc()), yet no second
  =~= joins them (contrast R5): vstd's default lemma Seq::add_empty_right already says
  s + Seq::empty() == s for every s (the R5 probe on `+ Seq::empty()`).
  The spec cannot force decode here: for a generic T there is no other way to make a T.
  Checkpoints. Without the roundtrip call, or without the =~=: "postcondition not satisfied" on
  `r == Some((*x, final(buf).len()))`.
*/
// BEGIN SPEC
fn write_then_read<T: Codec>(buf: &mut Vec<u8>, x: &T) -> (r: Option<(T, usize)>)
    ensures
        final(buf)@ == old(buf)@ + x.enc(),
        r == Some((*x, final(buf).len())),
// END SPEC
{
    let pos = buf.len();
    x.encode(buf);
    proof {
        T::roundtrip(*x, Seq::empty());
        assert(buf@.subrange(pos as int, buf.len() as int) =~= x.enc());
    }
    T::decode(buf, pos)
}

// Given: a 5-byte packet header (port, flags, length) written after a 3-byte prefix reads back
// whole, ending at byte 8.
// BEGIN SPEC
fn client(buf: &mut Vec<u8>, port: u16, flags: u8, len: u16)
    requires
        old(buf).len() == 3,
{
    let h = Pair { a: port, b: Pair { a: flags, b: len } };
    let r = write_then_read(buf, &h);
    assert(r == Some((h, 8usize)));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. u8 and u16 are a few lines each (R2); their laws prove themselves (R1). Pair is the work:
    every fact about A::dec and B::dec comes from calling A's and B's laws (R4, R3), and every
    time a law speaks of one byte sequence and the goal of another, an =~= joins them (R5, R6,
    R10). Prove the three milestones first, then use them.
H2. roundtrip: lemma_dec_first(x.a, x.b.enc(), rest), one =~= for the bytes after a's, then
    B::roundtrip(x.b, rest). dec_len: A::dec_len(s), then match A::dec(s) and call B::dec_len in
    the Some arm (R7). decode: lemma_dec_in_bounds::<A>(buf@, pos as int) first, then after
    A::decode returns p, lemma_dec_shift::<B>(buf@, pos as int, p - pos) (W2). write_then_read:
    T::roundtrip(*x, Seq::empty()) and one =~=.
H3. lemma_dec_first:    assert(x.enc() + y + rest =~= x.enc() + (y + rest)); T::roundtrip(x, y + rest);
    lemma_dec_in_bounds: T::dec_len(s.subrange(p, s.len() as int));
    lemma_dec_shift:    assert(s.subrange(p, s.len() as int).subrange(n, s.len() - p)
                            =~= s.subrange(p + n, s.len() as int));
    roundtrip step 2:   let s = x.enc() + rest;
                        assert(s.subrange(x.a.enc().len() as int, s.len() as int) =~= x.b.enc() + rest);
    write_then_read:    assert(buf@.subrange(pos as int, buf.len() as int) =~= x.enc());
*/
