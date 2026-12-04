// M153 | Bitmap frame allocator | 15-20 min | word-scan loop with an earlier-words-full invariant, (!w).trailing_zeros(), set/clear-bit bit_vector lemmas, all-ones lemma, &mut self loop invariant, Result double-free detection
// GOAL
//   A bitmap frame allocator keeps one bit per physical frame (4 KiB page), as Linux's old bootmem
//   allocator did. Frames are numbered 0, 1, 2, ...; frame f is bit f % 64 of the 64-bit word
//   words[f / 64], and bit(x, i) says bit i of the u64 x is 1 (bit 0 is the least significant).
//   nframes() = 64 * words.len() is the number of frames, at most 2^40. The ghost set used
//   (proof-only state) holds the allocated frames, and wf() says used is exactly the set of frames
//   whose bit is 1. alloc returns Some(f) with f < nframes(), f not in used before (fresh) and
//   used grown by exactly f, or None only when every frame is allocated, changing nothing.
//   free(f), for f < nframes(), returns Err(()) exactly when f is not allocated (a double free,
//   detected; nothing changes), and otherwise Ok(()) with used shrunk by exactly f. Both keep
//   wf() and nframes().
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn bit(x: u64, i: u64) -> bool {
    (x >> i) & 1 == 1
}

struct Bitmap {
    words: Vec<u64>,
    used: Ghost<Set<nat>>,
}

impl Bitmap {
    spec fn nframes(&self) -> nat {
        (self.words.len() * 64) as nat
    }

    spec fn wf(&self) -> bool {
        &&& self.nframes() <= 0x100_0000_0000
        &&& forall|f: nat| #[trigger] self.used@.contains(f) <==>
                f < self.nframes() && bit(self.words@[(f / 64) as int], (f % 64) as u64)
    }
}
// END SPEC

impl Bitmap {
    /* SKELETON · alloc
      1. Scan the words in order: for i in 0..self.words.len(). The body writes self before it
         returns, so the verifier treats self as changed by the loop, and the requires are not
         known inside it. Three invariants:                                                R5 R6
           *self == *old(self)        no write on the paths that go round again             R6
           self.wf()                  restated; nframes() <= 2^40 keeps i * 64 + k in u64   R6
           earlier words are full:    every word before i is 0xFFFF_FFFF_FFFF_FFFF          R5
      2. In the body read w = self.words[i]. If w is not all ones:
         a. x = !w is nonzero: one bit_vector assert. Then k = x.trailing_zeros() as u64, and
            the verifier knows k < 64.                                                      R1
         b. bit k of w is 0: one bit_vector assert that carries trailing_zeros's fact about x
            over to w.                                                                      R2
         c. y = w | (1u64 << k) and the set-bit assert: bit k of y is 1, every other bit
            j < 64 of y is bit j of w. Write y back with self.words.set(i, y).              R3
         d. The frame is f = (i as u64) * 64 + k. Insert it into used in a proof block and
            return Some(f). That f / 64 == i and f % 64 == k is known without help, so wf()
            and freshness follow. W1 is steps a-d on one 32-bit word.                       W1
         Computing f before step c is fine; a-c are ordered by what each assert needs.
      3. After the loop every word is all ones. The all-ones assert (every bit j < 64 of
         0xFFFF_FFFF_FFFF_FFFF is 1) turns that into "every frame is in used". Return None.    R4
      Checkpoints. Without the earlier-words-full invariant: "postcondition not satisfied" on
      the `match r` clause at `None`. Without `*self == *old(self)`: "precondition not
      satisfied" on `self.words[i]` and on `self.words.set(i, y)`, plus "postcondition not
      satisfied" at `None` on `final(self).nframes() == old(self).nframes()` and on the
      `match r` clause. Without `self.wf()`: "possible arithmetic underflow/overflow" on
      `(i as u64) * 64 + k`, plus "postcondition not satisfied" on `final(self).wf()` and on the
      `match r` clause. Without 2a: "requires not satisfied" on the `(x >> k) & 1u64 == 1u64` of
      2b's assert, and "possible bit shift underflow/overflow" on `1u64 << k`. Without 2b:
      "postcondition not satisfied" on the `match r` clause, ✘ on
      `!old(self).used@.contains(f as nat)`. Without 2c's assert: "postcondition not satisfied"
      on `final(self).wf()`. Without step 3's assert: "postcondition not satisfied" on the
      `match r` clause at `None`.
    */
// BEGIN SPEC
    fn alloc(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nframes() == old(self).nframes(),
            match r {
                Some(f) => {
                    &&& f < old(self).nframes()
                    &&& !old(self).used@.contains(f as nat)
                    &&& final(self).used@ == old(self).used@.insert(f as nat)
                },
                None => {
                    &&& forall|g: nat| g < old(self).nframes() ==> old(self).used@.contains(g)
                    &&& *final(self) == *old(self)
                },
            },
// END SPEC
    {
        for i in 0..self.words.len()
            invariant
                // WHY: the body writes self before returning, so the loop forgets self without this.
                *self == *old(self),
                self.wf(),
                forall|w: int| 0 <= w < i ==> self.words@[w] == 0xFFFF_FFFF_FFFF_FFFFu64,
        {
            let w = self.words[i];
            if w != 0xFFFF_FFFF_FFFF_FFFF {
                let x = !w;
                // WHY: without it trailing_zeros may be 64, and 1u64 << k may overflow.
                assert(x != 0u64) by (bit_vector) requires x == !w, w != 0xFFFF_FFFF_FFFF_FFFFu64;
                let k = x.trailing_zeros() as u64;
                assert(!bit(w, k)) by (bit_vector) requires x == !w, (x >> k) & 1u64 == 1u64;
                let y = w | (1u64 << k);
                assert(bit(y, k) && forall|j: u64| j < 64u64 && j != k ==> bit(y, j) == bit(w, j))
                    by (bit_vector) requires y == w | (1u64 << k), k < 64u64;
                self.words.set(i, y);
                let f = (i as u64) * 64 + k;
                proof { self.used@ = self.used@.insert(f as nat); }
                return Some(f);
            }
        }
        assert(forall|j: u64| j < 64u64 ==> bit(0xFFFF_FFFF_FFFF_FFFFu64, j)) by (bit_vector);
        None
    }

    /* SKELETON · free
      1. Word index and offset: wi = (f / 64) as usize, k = f % 64. Read x = self.words[wi]: the
         requires f < nframes() gives f / 64 < words.len(), so the read needs no proof.
      2. Is frame f allocated? Test bit k of x spelled as bit's body, (x >> k) & 1 == 1. If not,
         return Err(()): wf() at entry makes that exactly the double-free arm, with no assert.
      3. Otherwise y = x & !(1u64 << k) and the clear-bit assert: bit k of y is 0, every other
         bit j < 64 of y is bit j of x. Its only requires is the definition of y. Write y back
         with set, remove f from used in a proof block, return Ok(()).                      R7
      Checkpoints. Without the clear-bit assert: "postcondition not satisfied" on
      `final(self).wf()`. Without the ghost remove: "postcondition not satisfied" on
      `final(self).wf()` and on the `match r` clause. Testing the bit as `x & (1u64 << k) != 0`
      instead: "postcondition not satisfied" on the `match r` clause, ✘ in both arms.
    */
// BEGIN SPEC
    fn free(&mut self, f: u64) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
            f < old(self).nframes(),
        ensures
            final(self).wf(),
            final(self).nframes() == old(self).nframes(),
            match r {
                Ok(_) => {
                    &&& old(self).used@.contains(f as nat)
                    &&& final(self).used@ == old(self).used@.remove(f as nat)
                },
                Err(_) => !old(self).used@.contains(f as nat) && *final(self) == *old(self),
            },
// END SPEC
    {
        let wi = (f / 64) as usize;
        let k = f % 64;
        let x = self.words[wi];
        // WHY: bit's own body, so the Err arm follows from wf() with no proof.
        if (x >> k) & 1 == 1 {
            let y = x & !(1u64 << k);
            assert(!bit(y, k) && forall|j: u64| j < 64u64 && j != k ==> bit(y, j) == bit(x, j))
                by (bit_vector) requires y == x & !(1u64 << k);
            self.words.set(wi, y);
            proof { self.used@ = self.used@.remove(f as nat); }
            Ok(())
        } else {
            Err(())
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alloc scans for the first word that is not all ones (R5), in a loop that must be told self
    has not changed yet and that wf() holds (R6). In that word, the lowest 0 bit of w is the
    lowest 1 bit of !w (R1, R2); W1 is that part on one u32. After the loop, every bit is 1 (R4).
    free tests the bit, then clears it (R7).
H2. alloc's invariant: *self == *old(self), self.wf(), and every word before i is
    0xFFFF_FFFF_FFFF_FFFF. Body, when w is not all ones: a bit_vector assert that !w != 0, then
    k = (!w).trailing_zeros(), a bit_vector assert that bit k of w is 0, the set-bit assert on
    y = w | (1u64 << k), set, f = i * 64 + k, insert f into used. After the loop: the all-ones
    assert. free: return Err(()) unless (x >> k) & 1 == 1; else the clear-bit assert, set, remove.
H3. let x = !w;
    assert(x != 0u64) by (bit_vector) requires x == !w, w != 0xFFFF_FFFF_FFFF_FFFFu64;
    let k = x.trailing_zeros() as u64;
    assert(!bit(w, k)) by (bit_vector) requires x == !w, (x >> k) & 1u64 == 1u64;
    assert(bit(y, k) && forall|j: u64| j < 64u64 && j != k ==> bit(y, j) == bit(w, j))
        by (bit_vector) requires y == w | (1u64 << k), k < 64u64;
    after the loop: assert(forall|j: u64| j < 64u64 ==> bit(0xFFFF_FFFF_FFFF_FFFFu64, j)) by (bit_vector);
*/
