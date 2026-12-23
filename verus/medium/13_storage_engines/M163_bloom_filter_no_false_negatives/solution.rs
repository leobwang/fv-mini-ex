// M163 | Bloom filter has no false negatives | 15-20 min | Bloom filter, word/bit index split, by (bit_vector) with requires, bit_vector forall, assert forall implies by, &mut helper with frame clause, Ghost<Set> field, choose, exists witness [R41]
// GOAL
//   A Bloom filter answers "might key k have been inserted?" from a bit array instead of the keys.
//   This one has 256 bits in 4 u64 words: bit i is bit i % 64 of word i / 64 (bit 0 is the least
//   significant), has_bit(w, i) = (w[i / 64] >> (i % 64)) & 1 == 1. A key k owns two positions,
//   given by two frozen hash functions h1(k) = k % 256 and h2(k) = (k / 256) % 256 (only the
//   positions matter here, not how well they spread). keys is a ghost field (proof-only state,
//   erased when the code runs): the set of keys inserted so far. hashed(keys, i): bit i is a position
//   of some key in keys. wf: there are 4 words, every key in keys has both of its bits set, and
//   every set bit i is hashed(keys, i). So the set bits are exactly the union, over the inserted
//   keys, of each key's two positions: the filter of a key set is the union of single-key filters,
//   and a filter with all bits set is not wf when keys has one key. old(self) and final(self) are
//   self at entry and at return.
//   Write new (no bit set, keys empty); insert(k), which sets exactly bits h1(k) and h2(k): every
//   bit after is the bit before or one of k's two positions (a frame clause: all other bits keep
//   their value); and may_contain(k): are both of k's bits set? Its last ensures is the theorem:
//   no false negatives, an inserted key always answers true. That theorem is wf's forall read at
//   k, so it costs no step; the work is keeping wf true across insert: the frame clause says k's
//   bits are set and no old key's bit is cleared, and each bit set afterwards needs a key that
//   accounts for it (k, or a key that was there before). A key never inserted may still answer
//   true when other keys set its two bits (a false positive).
//
// GUIDE
//   Entries R1–R8 and the worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn h1(k: u64) -> u64 {
    k % 256
}

spec fn h2(k: u64) -> u64 {
    (k / 256) % 256
}

spec fn has_bit(w: Seq<u64>, i: u64) -> bool {
    (w[(i / 64) as int] >> (i % 64)) & 1 == 1
}

// some key in keys has bit i as one of its two positions
spec fn hashed(keys: Set<u64>, i: u64) -> bool {
    exists|k: u64| #[trigger] keys.contains(k) && (i == h1(k) || i == h2(k))
}

struct Bloom {
    words: Vec<u64>,
    keys: Ghost<Set<u64>>,
}

impl Bloom {
    spec fn wf(&self) -> bool {
        &&& self.words.len() == 4
        &&& forall|k: u64| #[trigger] self.keys@.contains(k) ==>
                has_bit(self.words@, h1(k)) && has_bit(self.words@, h2(k))
        &&& forall|i: u64| i < 256 && has_bit(self.words@, i) ==> #[trigger] hashed(self.keys@, i)
    }
}
// END SPEC

// Sets bit i and states exactly what changed (insert calls it twice).
fn set_bit(words: &mut Vec<u64>, i: u64)
    requires
        old(words).len() == 4,
        i < 256,
    ensures
        // WHY: after a call the caller knows only these ensures, so without the length the second
        // call's requires fails.
        final(words).len() == 4,
        forall|j: u64| j < 256 ==> has_bit(final(words)@, j) == (has_bit(old(words)@, j) || j == i),
{
    let w = (i / 64) as usize;
    let b = i % 64;
    let x = words[w];
    words.set(w, x | (1u64 << b));
    assert forall|j: u64| j < 256 implies has_bit(words@, j) == (has_bit(old(words)@, j) || j == i) by {
        // WHY: the bit-vector solver cannot read a Seq, so it gets the word x and the shift c, not has_bit.
        let c = j % 64;
        assert(((x | (1u64 << b)) >> c) & 1 == 1 <==> ((x >> c) & 1 == 1 || c == b)) by (bit_vector)
            requires b < 64;
    }
}

impl Bloom {
    /* SKELETON · new
      1. words: four zero words, vec![0u64; 4]. keys: the empty ghost set, Ghost(Set::empty()).
         wf's part about each key then holds with no step: there is no key to check.
      2. "No bit is set" is a fact about >> and & on the word 0, which only the bit-vector solver
         knows. One bit-vector assert before the struct literal: a forall over the shift amount j,
         saying bit 0 of 0u64 >> j is not 1. has_bit on a zero word unfolds to exactly that term,
         so the forall fires with no further step. It also gives wf's last part: no bit is set,
         so no bit needs a key.                                                               R2
      Checkpoints. Without step 2: "postcondition not satisfied" on r.wf(), with
      ✘ hashed(r.keys, i), and on forall|i: u64| i < 256 ==> !has_bit(r.words@, i), with
      ✘ !(has_bit(r.words.view(), i)).
      The same assert without by (bit_vector): "assertion failed" on it (R1's first probe).
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn new() -> (r: Bloom)
        ensures
            r.wf(),
            r.keys@ == Set::<u64>::empty(),
            forall|i: u64| i < 256 ==> !has_bit(r.words@, i),
// END SPEC
    {
        let words = vec![0u64; 4];
        assert(forall|j: u64| (0u64 >> j) & 1 != 1) by (bit_vector);
        Bloom { words, keys: Ghost(Set::empty()) }
    }

    /* SKELETON · insert
      1. Write a helper outside the spec regions that sets one bit and says exactly what changed:
           fn set_bit(words: &mut Vec<u64>, i: u64)
             requires  old(words) has length 4, and i < 256
             ensures   final(words) has length 4             the second call needs it          R4
                       for every j < 256, has_bit(final(words)@, j) is has_bit(old(words)@, j)
                       or j == i                (insert's last ensures, with one position)
      2. set_bit's body: word w = i / 64 and bit b = i % 64 (as usize for the index); read
         x = words[w]; write words.set(w, x | (1u64 << b)).                                    R3
      3. set_bit's proof: assert forall over j < 256 that the frame clause holds at j (R6). In its
         block, one bit-vector fact about the new word at the shift c = j % 64: bit c of
         x | (1u64 << b) is 1 exactly when bit c of x is 1 or c == b. It needs b < 64 in its own
         requires (R1). Positions in the other three words need no step. W1 is this proof for
         clearing a bit.                                                                R6, R1, W1
      4. insert: set_bit at k % 256, then at (k / 256) % 256 (exec copies of h1(k) and h2(k)),
         passing &mut self.words. Then add k to the ghost set in a proof block (R5). The keys
         clause, the exact clause and all of wf but its last part follow from set_bit's ensures
         with no step.                                                                         R5
      5. wf's last part, after the ghost update: assert forall over i < 256 with bit i set now
         that hashed(self.keys@, i) holds (R6). In its block, split on whether bit i was set in
         old(self).words@.
           It was: the old wf gives hashed(old(self).keys@, i), but only once you write that term,
           its trigger (R7). Name the key with choose, and say it is still in self.keys@ (R8).
           It was not: i is a position of k, so say that k is in self.keys@ (R8).       R6, R7, R8
      Checkpoints. Without step 5: one error, "postcondition not satisfied" on final(self).wf(),
      with ✘ hashed((mut_ref_future(old(self))).keys, i). An empty block in step 5, either case
      left out, or the chosen key not said to be in self.keys@: "assertion failed" on hashed(…) in
      that assert forall. Without writing hashed(old(self).keys@, i): that error and "assertion
      failed" on the chosen key's assert.
      The rest are measured with step 5 in place. set_bit without the length ensures:
      "precondition not satisfied" at the second set_bit call (✘ spec_vec_len((mut_ref_current(tmp%))) == 4), and "postcondition not
      satisfied" on final(self).wf(). Without the ghost update: "postcondition not satisfied" on
      final(self).keys@ == old(self).keys@.insert(k), and "assertion failed" on step 5's assert that k
      is in self.keys@. set_bit ensuring only has_bit(final(words)@, i), with no frame clause:
      "postcondition not satisfied" on final(self).wf() (the old keys' bits might have been
      cleared) and "assertion failed" on step 5's assert forall (any other bit might have been set).
      In step 3: no assert forall at all gives "postcondition not satisfied" on set_bit's frame
      clause; an empty block gives "assertion failed" on the assert forall; the bit-vector assert
      without its requires gives "bitvector assertion not satisfied". has_bit inside a bit-vector
      assert is rejected before verification: "unsupported for bit-vector: expression conversion
      …" pointing at has_bit's w[(i / 64) as int], or, if the formula mentions old(words),
      "`old` is not supported in `bit_vector` assert".
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn insert(&mut self, k: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).keys@ == old(self).keys@.insert(k),
            forall|i: u64| i < 256 ==>
                has_bit(final(self).words@, i) == (has_bit(old(self).words@, i) || i == h1(k) || i == h2(k)),
// END SPEC
    {
        set_bit(&mut self.words, k % 256);
        set_bit(&mut self.words, (k / 256) % 256);
        proof { self.keys@ = self.keys@.insert(k); }
        assert forall|i: u64| i < 256 && has_bit(self.words@, i) implies hashed(self.keys@, i) by {
            if has_bit(old(self).words@, i) {
                // WHY: the old wf's last forall fires only at a hashed(…) term, so write it.
                assert(hashed(old(self).keys@, i));
                let q = choose|q: u64| #[trigger] old(self).keys@.contains(q) && (i == h1(q) || i == h2(q));
                assert(self.keys@.contains(q));
            } else {
                assert(self.keys@.contains(k));
            }
        }
    }

    /* SKELETON · may_contain
      1. The positions: a = k % 256 and b = (k / 256) % 256, exec copies of h1(k) and h2(k).
      2. Read each bit with has_bit's own formula, (self.words[(a / 64) as usize] >> (a % 64)) & 1
         == 1, and join the two tests with &&. wf gives 4 words, and a / 64 < 4 follows by linear
         arithmetic, so the reads are in bounds. The same formula as the spec: the r == clause
         needs no step.                                                                        R3
      3. No step for the last ensures either: it mentions self.keys@.contains(k), wf's trigger,
         so wf's forall fires at k and gives both bits.
      Checkpoints. A mask test self.words[(a / 64) as usize] & (1u64 << (a % 64)) != 0 in place
      of the shift (R3's second probe): "postcondition not satisfied" on the r == clause and on
      the last ensures. Returning true: "postcondition not satisfied" on the r == clause only.
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn may_contain(&self, k: u64) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (has_bit(self.words@, h1(k)) && has_bit(self.words@, h2(k))),
            self.keys@.contains(k) ==> r,
// END SPEC
    {
        let a = k % 256;
        let b = (k / 256) % 256;
        (self.words[(a / 64) as usize] >> (a % 64)) & 1 == 1
            && (self.words[(b / 64) as usize] >> (b % 64)) & 1 == 1
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. new: zero words, the empty ghost set, and one bit-vector fact about the word 0 (R2). insert: a
    helper that sets one bit and states exactly what changed, called twice, then the ghost update
    (R4, R5), then a key for every set bit (R6, R7, R8). may_contain: has_bit's own
    formula in exec code (R3).
H2. The helper's proof is W1 with | instead of & !: an assert forall over all 256 positions (R6),
    whose block proves one bit-vector fact about the changed word at the shift j % 64, with
    b < 64 in its requires (R1). Its ensures must keep the length (R4) and give the exact effect
    on every bit; insert's ensures then need no step, except wf's last part. For that part, a set
    bit was set before (the old wf gives its key: R7, then choose) or is one of k's two. Say that
    the key is in the new set (R8).
H3. In set_bit, after words.set(w, x | (1u64 << b)):
      assert forall|j: u64| j < 256 implies has_bit(words@, j) == (has_bit(old(words)@, j) || j == i) by {
          let c = j % 64;
          assert(((x | (1u64 << b)) >> c) & 1 == 1 <==> ((x >> c) & 1 == 1 || c == b)) by (bit_vector)
              requires b < 64;
      }
    In insert, after the ghost update, inside
    assert forall|i: u64| i < 256 && has_bit(self.words@, i) implies hashed(self.keys@, i) by { … },
    the case has_bit(old(self).words@, i):
      assert(hashed(old(self).keys@, i));
      let q = choose|q: u64| #[trigger] old(self).keys@.contains(q) && (i == h1(q) || i == h2(q));
      assert(self.keys@.contains(q));
    In new: assert(forall|j: u64| (0u64 >> j) & 1 != 1) by (bit_vector);
*/
