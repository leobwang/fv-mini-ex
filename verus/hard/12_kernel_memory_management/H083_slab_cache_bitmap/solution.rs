// H083 | Slab cache with double-free detection | 45-90 min | u16 bitmaps with bit_vector, u16::trailing_zeros, set-builder wf with exists, choose and witness terms, two-state milestone lemmas, address validation by / and % (no proof needed), Result double-free detection
// GOAL
//   A slab cache hands out fixed-size kernel objects carved from whole physical pages (4 KiB
//   frames), as Linux's SLUB allocator does, and catches a bad free. pages holds the cache's slab
//   frames: at most 4, all distinct, each frame number < 2^40. Frame p spans the bytes
//   p*4096 .. p*4096 + 4095 and holds 16 objects of 256 bytes; slot j (0 <= j < 16) of frame p
//   starts at addr(p, j) = p*4096 + 256*j. used[s] is the 16-bit bitmap of pages[s]:
//   bit(x, j) says bit j of x is 1 (bit 0 is the least significant), and slot j of pages[s] is
//   allocated exactly when bit(used[s], j). The ghost set objs (proof-only state) holds the
//   address of every allocated object, and wf() says objs is exactly
//   { addr(pages[s], j) : s < pages.len(), j < 16, bit(used[s], j) }.
//   alloc returns Some(a) with a 256-aligned (a % 256 == 0), inside a slab page (a / 4096 is in
//   pages), the bytes [a, a + 256) overlapping no object allocated before, and objs grown by
//   exactly a; it returns None only when every slot of every page is allocated, changing
//   nothing. free(a) takes any u64: it returns Err(()) exactly when a is not an allocated object
//   (a wild pointer, a misaligned address or a double free), changing nothing, and otherwise
//   Ok(()) with objs shrunk by exactly a. grow(f) requires fewer than 4 pages, f < 2^40 and f not
//   already in pages; it adds frame f as a new slab page with no object allocated, keeping objs.
//   All three keep wf(); alloc and free keep pages.
//
// GUIDE
//   Entries R1–R11 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three methods below have a SKELETON: the order in which those entries are used. alloc's
//   SKELETON also plans the four milestones above it.
//   `./check verus H083` prints only the last 25 lines of Verus's output, so with several errors
//   the first ones are cut off; `./check -v verus H083` prints all of it.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn bit(x: u16, j: u16) -> bool {
    (x >> j) & 1 == 1
}

spec fn addr(p: u64, j: u16) -> nat {
    (p * 4096 + 256 * j) as nat
}

struct Cache {
    pages: Vec<u64>,
    used: Vec<u16>,
    objs: Ghost<Set<nat>>,
}

impl Cache {
    spec fn wf(&self) -> bool {
        &&& self.pages.len() <= 4
        &&& self.used.len() == self.pages.len()
        &&& self.pages@.no_duplicates()
        &&& forall|s: int| 0 <= s < self.pages.len() ==> self.pages[s] < 0x100_0000_0000
        &&& forall|a: nat| #[trigger] self.objs@.contains(a) <==>
                exists|s: int, j: u16| 0 <= s < self.pages.len() && j < 16
                    && #[trigger] bit(self.used[s], j) && a == addr(self.pages[s], j)
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// Setting a bit adds one address. d is c with page s's bitmap replaced by w, where w has bit j
// set and every other bit as before, and with that slot's address inserted into objs.
proof fn lemma_set_slot(c: Cache, d: Cache, s: int, j: u16, w: u16)
    requires
        c.wf(),
        0 <= s < c.pages.len(),
        j < 16,
        bit(w, j),
        forall|k: u16| k < 16 && k != j ==> #[trigger] bit(w, k) == bit(c.used[s], k),
        d.pages@ == c.pages@,
        d.used@ == c.used@.update(s, w),
        d.objs@ == c.objs@.insert(addr(c.pages[s], j)),
    ensures
        d.wf(),
{
    // WHY: d.wf() is a forall with an exists inside; only this direction needs witnesses.
    assert forall|o: nat| d.objs@.contains(o) <==>
        exists|t: int, k: u16| 0 <= t < d.pages.len() && k < 16
            && #[trigger] bit(d.used[t], k) && o == addr(d.pages[t], k) by {
        if d.objs@.contains(o) {
            if o == addr(c.pages[s], j) {
                assert(bit(d.used[s], j));
            } else {
                let (t, k) = choose|t: int, k: u16| 0 <= t < c.pages.len() && k < 16
                    && #[trigger] bit(c.used[t], k) && o == addr(c.pages[t], k);
                assert(bit(d.used[t], k));
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// Clearing a set bit removes one address. d is c with page s's bitmap replaced by w, where w
// has bit j clear and every other bit as before, and with that slot's address removed.
proof fn lemma_clear_slot(c: Cache, d: Cache, s: int, j: u16, w: u16)
    requires
        c.wf(),
        0 <= s < c.pages.len(),
        j < 16,
        bit(c.used[s], j),
        !bit(w, j),
        forall|k: u16| k < 16 && k != j ==> #[trigger] bit(w, k) == bit(c.used[s], k),
        d.pages@ == c.pages@,
        d.used@ == c.used@.update(s, w),
        d.objs@ == c.objs@.remove(addr(c.pages[s], j)),
    ensures
        c.objs@.contains(addr(c.pages[s], j)),
        d.wf(),
{
    assert forall|o: nat| d.objs@.contains(o) <==>
        exists|t: int, k: u16| 0 <= t < d.pages.len() && k < 16
            && #[trigger] bit(d.used[t], k) && o == addr(d.pages[t], k) by {
        if d.objs@.contains(o) {
            let (t, k) = choose|t: int, k: u16| 0 <= t < c.pages.len() && k < 16
                && #[trigger] bit(c.used[t], k) && o == addr(c.pages[t], k);
            assert(bit(d.used[t], k));
        }
    }
}

// MILESTONE (optional: change or delete)
// When every bitmap is 0xFFFF, every slot of every page is in objs.
proof fn lemma_full(c: Cache)
    requires
        c.wf(),
        forall|s: int| 0 <= s < c.used.len() ==> c.used[s] == 0xFFFFu16,
    ensures
        forall|s: int, j: u16| 0 <= s < c.pages.len() && j < 16
            ==> c.objs@.contains(#[trigger] addr(c.pages[s], j)),
{
    assert(forall|k: u16| k < 16u16 ==> bit(0xFFFFu16, k)) by (bit_vector);
    assert forall|s: int, j: u16| 0 <= s < c.pages.len() && j < 16
        implies c.objs@.contains(#[trigger] addr(c.pages[s], j)) by {
        assert(bit(c.used[s], j));
    }
}

impl Cache {
    // MILESTONE (optional: change or delete)
    // The index of frame p in pages, or None when p is not a slab page.
    fn find_page(&self, p: u64) -> (r: Option<usize>)
        ensures
            match r {
                Some(s) => s < self.pages.len() && self.pages[s as int] == p,
                None => !self.pages@.contains(p),
            },
    {
        for s in 0..self.pages.len()
            invariant
                forall|t: int| 0 <= t < s ==> self.pages[t] != p,
        {
            if self.pages[s] == p {
                return Some(s);
            }
        }
        None
    }

    /* SKELETON · alloc
      Milestones first (above). Each is optional, but its statement is the plan:
        lemma_set_slot    setting slot j of page s adds addr(pages[s], j) to objs, keeping wf()
        lemma_clear_slot  clearing a set slot removes its address (which was in objs)
        lemma_full        every bitmap 0xFFFF: every slot's address is in objs
        find_page         the index of a frame in pages, or None when it is not there      R7
      The two slot lemmas end in d.wf(), whose last clause is a forall over o with an exists
      inside. Prove it with one assert forall over o (R10). Only one of its two directions
      needs a proof: find which, split it into cases, and for each case decide which
      (page, slot) pair witnesses o in d and how to bring it into view (R9, R8). W2 is
      lemma_clear_slot with one index and no bits; lemma_set_slot has one case more.
      lemma_full: the all-ones assert on a u16 (R5), then an assert forall over (s, j) whose
      body names a witness (R8).
      1. Scan the pages: for s in 0..self.used.len(). Three invariants:                       R6
           *self == *old(self)     the body writes self only just before it returns           R6
           self.wf()               restated; it bounds pages[s] < 2^40 for the address         R6
           earlier pages are full  every bitmap before s is 0xFFFFu16                         R6
      2. In the body read w = self.used[s]. If w != 0xFFFF:
         a. !w is nonzero: one bit_vector assert; then j = (!w).trailing_zeros() as u16,
            and j < 16 is known.                                                               R1
         b. bit j of w is 0: carry trailing_zeros's fact about !w over to w.                    R2
         c. y = w | (1u16 << j) and the set-bit assert: bit j of y is 1, every other bit
            k < 16u16 of y is bit k of w. W1 is steps a-c on one 32-bit word.                R3 W1
         d. a = self.pages[s] * 4096 + 256 * (j as u64), then self.used.set(s, y). In a proof
            block, insert a into objs and call lemma_set_slot on the states before and after
            (W2 shows the call). Return Some(a). Computing a before or after the set is fine.
         The alignment, page and overlap clauses need no proof: the solver splits a into page
         and slot by itself (R11), and step b makes the slot fresh.
      3. After the loop every bitmap is 0xFFFF: lemma_full(*self) gives the None clause.         R5
      Checkpoints. Without `*self == *old(self)`: "precondition not satisfied" on
      `self.used[s]` and on `self.pages[s]`, plus "postcondition not satisfied" on the
      `match r` clause. Without `self.wf()`: "possible arithmetic underflow/overflow" and
      "precondition not satisfied" on `self.pages[s] * 4096 + 256 * (j as u64)`. Without the
      earlier-pages-full invariant: "precondition not satisfied" at `lemma_full(*self)`.
      Without 2a: "requires not satisfied" on 2b's assert and "possible bit shift
      underflow/overflow" on `1u16 << j`. Without 2b: "postcondition not satisfied" on the
      `match r` clause, ✘ on the overlap clause `o + 256 <= a`. Without 2c's assert:
      "precondition not satisfied" at the lemma_set_slot call, on `bit(w, j)`; the tree also
      marks the next requires, `bit(w, k) == bit(c.used[s], k)`, with ✘. Without the
      ghost insert: "precondition not satisfied" at that call, on
      `d.objs@ == c.objs@.insert(addr(c.pages[s], j))`, plus "postcondition not satisfied" on
      the `match r` clause. Without the lemma_set_slot call: "postcondition not satisfied" on
      `final(self).wf()`. Without step 3: "postcondition not satisfied" on the `match r`
      clause, ✘ on the None arm's `contains`. In the slot lemmas, without either witness
      assert: "assertion failed" on the assert forall. In lemma_full, without the all-ones
      assert: "assertion failed" on `assert(bit(c.used[s], j))`. In find_page, without its
      invariant: "postcondition not satisfied" on the `match r` clause.
    */
// BEGIN SPEC
    fn alloc(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pages@ == old(self).pages@,
            match r {
                Some(a) => {
                    &&& a % 256 == 0
                    &&& old(self).pages@.contains(a / 4096)
                    &&& forall|o: nat| #[trigger] old(self).objs@.contains(o)
                        ==> a + 256 <= o || o + 256 <= a
                    &&& final(self).objs@ == old(self).objs@.insert(a as nat)
                },
                None => {
                    &&& forall|s: int, j: u16| 0 <= s < old(self).pages.len() && j < 16
                        ==> old(self).objs@.contains(#[trigger] addr(old(self).pages[s], j))
                    &&& *final(self) == *old(self)
                },
            },
// END SPEC
    {
        for s in 0..self.used.len()
            invariant
                // WHY: the body writes self before returning, so the loop forgets self without this.
                *self == *old(self),
                self.wf(),
                forall|t: int| 0 <= t < s ==> self.used[t] == 0xFFFFu16,
        {
            let w = self.used[s];
            if w != 0xFFFF {
                let x = !w;
                // WHY: without it trailing_zeros may be 16, and 1u16 << j may overflow.
                assert(x != 0u16) by (bit_vector) requires x == !w, w != 0xFFFFu16;
                let j = x.trailing_zeros() as u16;
                assert(!bit(w, j)) by (bit_vector) requires x == !w, (x >> j) & 1u16 == 1u16;
                let y = w | (1u16 << j);
                assert(bit(y, j) && forall|k: u16| k < 16u16 && k != j ==> bit(y, k) == bit(w, k))
                    by (bit_vector) requires y == w | (1u16 << j), j < 16u16;
                let a = self.pages[s] * 4096 + 256 * (j as u64);
                self.used.set(s, y);
                proof {
                    self.objs@ = self.objs@.insert(a as nat);
                    lemma_set_slot(*old(self), *self, s as int, j, y);
                }
                return Some(a);
            }
        }
        proof { lemma_full(*self); }
        None
    }

    /* SKELETON · free
      1. Validate a. If it is not 256-aligned (a % 256 != 0), return Err(()). Its slot is
         j = ((a % 4096) / 256) as u16, below 16, and its frame is a / 4096.                    R11
      2. find_page(a / 4096). None: a lies in no slab page, return Err(()).                     R7
      3. Some(s): read w = self.used[s] and test bit j spelled as bit's body:
         (w >> j) & 1 != 1 means slot j is free, so this is a double free: return Err(()).
         None of the three Err returns needs a proof. wf() at entry says every object is
         addr(pages[t], k) for a set bit k of used[t], pages has no duplicates, and the solver
         splits p * 4096 + 256 * k back into p and k by itself (R11).
      4. Otherwise y = w & !(1u16 << j) and the clear-bit assert, then self.used.set(s, y). In
         a proof block, remove a from objs and call lemma_clear_slot on the states before and
         after, as alloc calls lemma_set_slot. Return Ok(()).                                  R4
      Checkpoints. Without step 1's alignment test: "precondition not satisfied" at the
      lemma_clear_slot call, on `d.objs@ == c.objs@.remove(addr(c.pages[s], j))` (a misaligned
      a is not addr(p, j)), plus "postcondition not satisfied" on the `match r` clause. Testing
      the bit as `w & (1u16 << j) == 0` instead: "postcondition not satisfied" on the `match r`
      clause, ✘ on the Err arm's `!old(self).objs@.contains(a as nat)`, plus "precondition not
      satisfied" at the lemma_clear_slot call. Without the clear-bit assert: "precondition not
      satisfied" at the lemma_clear_slot call, on `!bit(w, j)`; the tree also marks the next
      requires, `bit(w, k) == bit(c.used[s], k)`, with ✘. Without the ghost remove: the
      same error, on `d.objs@ == c.objs@.remove(addr(c.pages[s], j))`. Without the
      lemma_clear_slot call: "postcondition not satisfied" on `final(self).wf()` and on the
      `match r` clause.
    */
// BEGIN SPEC
    fn free(&mut self, a: u64) -> (r: Result<(), ()>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).pages@ == old(self).pages@,
            match r {
                Ok(_) => {
                    &&& old(self).objs@.contains(a as nat)
                    &&& final(self).objs@ == old(self).objs@.remove(a as nat)
                },
                Err(_) => !old(self).objs@.contains(a as nat) && *final(self) == *old(self),
            },
// END SPEC
    {
        if a % 256 != 0 {
            return Err(());
        }
        let j = ((a % 4096) / 256) as u16;
        match self.find_page(a / 4096) {
            None => Err(()),
            Some(s) => {
                let w = self.used[s];
                // WHY: bit's own body, so the double-free Err follows from wf() with no proof.
                if (w >> j) & 1 != 1 {
                    return Err(());
                }
                let y = w & !(1u16 << j);
                assert(!bit(y, j) && forall|k: u16| k < 16u16 && k != j ==> bit(y, k) == bit(w, k))
                    by (bit_vector) requires y == w & !(1u16 << j);
                self.used.set(s, y);
                proof {
                    self.objs@ = self.objs@.remove(a as nat);
                    lemma_clear_slot(*old(self), *self, s as int, j, y);
                }
                Ok(())
            }
        }
    }

    /* SKELETON · grow
      1. Push f onto pages and 0 onto used. objs does not change, so no ghost update.
      2. A zero bitmap has no bit set: one bit_vector assert, for every k < 16u16,
         !bit(0u16, k). It is the all-ones assert's counterpart.                               R5
      3. wf()'s set-builder clause for the new state: one assert forall over o (R10), as in
         lemma_clear_slot, but the old witness is chosen in old(self) (R9, R8): the push left
         every old entry alone. The other direction needs nothing beyond step 2: a witness on
         the new page would need a set bit of 0u16.
         The other clauses of wf() (length, no duplicates, bound) follow from the requires.
      Checkpoints. Without step 2: "assertion failed" on the assert forall, ✘ on
      `self.objs@.contains(o)`. Without the named witness: "assertion failed" on the assert
      forall. Without the assert forall: "postcondition not satisfied" on `final(self).wf()`.
    */
// BEGIN SPEC
    fn grow(&mut self, f: u64)
        requires
            old(self).wf(),
            old(self).pages.len() < 4,
            f < 0x100_0000_0000,
            !old(self).pages@.contains(f),
        ensures
            final(self).wf(),
            final(self).pages@ == old(self).pages@.push(f),
            final(self).objs@ == old(self).objs@,
// END SPEC
    {
        self.pages.push(f);
        self.used.push(0);
        assert(forall|k: u16| k < 16u16 ==> !bit(0u16, k)) by (bit_vector);
        assert forall|o: nat| self.objs@.contains(o) <==>
            exists|t: int, k: u16| 0 <= t < self.pages.len() && k < 16
                && #[trigger] bit(self.used[t], k) && o == addr(self.pages[t], k) by {
            if self.objs@.contains(o) {
                let (t, k) = choose|t: int, k: u16| 0 <= t < old(self).pages.len() && k < 16
                    && #[trigger] bit(old(self).used[t], k) && o == addr(old(self).pages[t], k);
                assert(bit(self.used[t], k));
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alloc is a scan over the pages' 16-bit bitmaps for one that is not 0xFFFF (R5, R6), and in
    it the lowest 0 bit (R1, R2), which you set (R3); W1 is that part on one word. The address
    is pages[s] * 4096 + 256 * j. free validates a with / and % (R11), finds its page (R7) and
    clears the bit (R4). Every change of the bitmaps must re-prove wf()'s set-builder clause:
    that is what the milestones are for (R8, R9, R10; W2 is the one-index version).
H2. alloc's invariant: *self == *old(self), self.wf(), and every bitmap before s is 0xFFFFu16.
    Body, when w != 0xFFFF: the nonzero assert on !w, j = (!w).trailing_zeros() as u16,
    !bit(w, j), the set-bit assert on y = w | (1u16 << j), the address, set, insert,
    lemma_set_slot. After the loop: lemma_full. free returns Err(()) unless a % 256 == 0,
    find_page(a / 4096) is Some(s) and (w >> j) & 1 == 1; then the clear-bit assert, set,
    remove, lemma_clear_slot. In each lemma (and in grow) only the direction "o in the new objs
    ==> a witness in the new state" needs a proof.
H3. lemma_set_slot:
      assert forall|o: nat| d.objs@.contains(o) <==> exists|t: int, k: u16| 0 <= t < d.pages.len()
          && k < 16 && #[trigger] bit(d.used[t], k) && o == addr(d.pages[t], k) by {
          if d.objs@.contains(o) {
              if o == addr(c.pages[s], j) { assert(bit(d.used[s], j)); }
              else { let (t, k) = choose|t: int, k: u16| 0 <= t < c.pages.len() && k < 16
                         && #[trigger] bit(c.used[t], k) && o == addr(c.pages[t], k);
                     assert(bit(d.used[t], k)); }
          }
      }
    lemma_clear_slot and grow: the same without the new-address case (grow chooses in
    old(self), after assert(forall|k: u16| k < 16u16 ==> !bit(0u16, k)) by (bit_vector);).
    lemma_full: assert(forall|k: u16| k < 16u16 ==> bit(0xFFFFu16, k)) by (bit_vector); then
      assert forall|s: int, j: u16| 0 <= s < c.pages.len() && j < 16
          implies c.objs@.contains(#[trigger] addr(c.pages[s], j)) by { assert(bit(c.used[s], j)); }
*/
