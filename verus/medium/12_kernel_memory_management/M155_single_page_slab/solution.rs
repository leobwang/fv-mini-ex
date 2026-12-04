// M155 | Slab on one page | 20 min | slab allocator wf() with a ghost Set and a Vec free list, Seq::contains after pop and push, vstd div_mod lemmas, nonlinear_arith with division in requires, assert forall with lemma calls
// GOAL
//   A slab allocator (Linux SLUB) cuts one 4096-byte page into objects of size bytes each,
//   16 <= size <= 4096. Slot t (t = 0, 1, 2, ...) is the object at byte offset t * size, and
//   nslots() = 4096 / size (rounded down) slots fit in the page. freelist holds the numbers of the
//   free slots as u16 values, each < nslots() and none twice (no_duplicates). The ghost set used
//   (proof-only state) holds the offsets handed out. wf() says used is exactly
//   { t * size : t < nslots(), t not on freelist }, written without an exists: an offset o is in
//   used iff o % size == 0, its slot o / size is < nslots(), and that slot is not on freelist.
//   size is a runtime value and need not be a power of two (96 is allowed), so every fact about
//   t * size, o / size and o % size is nonlinear arithmetic.
//   new(size) returns a slab with every slot free (used empty). alloc returns Some(off): off is a
//   multiple of size, the object [off, off + size) fits in the page, off was not in used, the
//   object overlaps no object in used, and used grows by exactly off. It returns None only when
//   every slot t < nslots() has t * size in used, and then changes nothing. free(off), for an off
//   in used, shrinks used by exactly off (a double free breaks this precondition). All three keep
//   wf() and size.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_div_by_multiple, lemma_mod_multiples_basic};
use vstd::seq_lib::lemma_seq_contains_after_push;

verus! {

// BEGIN SPEC
struct Slab {
    freelist: Vec<u16>,
    size: u64,
    used: Ghost<Set<nat>>,
}

impl Slab {
    spec fn nslots(&self) -> nat {
        4096nat / (self.size as nat)
    }

    spec fn wf(&self) -> bool {
        &&& 16 <= self.size <= 4096
        &&& self.freelist@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.freelist.len() ==> (#[trigger] self.freelist@[i] as nat) < self.nslots()
        &&& forall|o: nat| #[trigger] self.used@.contains(o) <==>
                o % (self.size as nat) == 0 && o / (self.size as nat) < self.nslots()
                    && !self.freelist@.contains((o / (self.size as nat)) as u16)
    }
}
// END SPEC

impl Slab {
    /* SKELETON · new
      1. n = 4096 / size. Exec `/` by a variable is exact, so the verifier knows n is
         nslots() for this size.
      2. Build freelist = [0, 1, ..., n - 1] with `for i in 0..n`, pushing i as u16. The loop
         does not see the `requires`, so restate what the cast needs. Invariants:
           size bounds and n == 4096 / size   restated: they keep i < 4096, so i as u16 == i
           freelist.len() == i                where the next push lands
           entry k is k for every k < i       the free list built so far
      3. Build the Slab with used = Ghost(Set::empty()). wf()'s set clause now asks that every
         slot k < nslots() is on freelist. Seq::contains is an exists, so prove it with an
         assert forall over k whose body names the index: entry k is k.                      R1
      Checkpoints. Without the restated size bounds, or without n == 4096 / size: "invariant
      not satisfied at end of loop body" on `forall|k: int| 0 <= k < i ==> freelist@[k] == k`.
      Without step 3: "postcondition not satisfied" on `s.wf()`.
    */
// BEGIN SPEC
    fn new(size: u64) -> (s: Slab)
        requires
            16 <= size <= 4096,
        ensures
            s.wf(),
            s.size == size,
            s.used@ == Set::<nat>::empty(),
// END SPEC
    {
        let n = 4096 / size;
        let mut freelist: Vec<u16> = Vec::new();
        for i in 0..n
            invariant
                16 <= size <= 4096,
                n == 4096nat / (size as nat),
                freelist.len() == i,
                forall|k: int| 0 <= k < i ==> freelist@[k] == k,
        {
            freelist.push(i as u16);
        }
        let s = Slab { freelist, size, used: Ghost(Set::empty()) };
        // WHY: contains(x) is "exists an index holding x"; the assert names the index.
        assert forall|k: nat| k < s.nslots() implies #[trigger] s.freelist@.contains(k as u16) by {
            assert(s.freelist@[k as int] == k as u16);
        }
        s
    }

    /* SKELETON · alloc
      Name the numbers first, in ghost lets: z = size as nat, n = nslots(), and after the pop
      k = the popped slot as nat. Facts stated about z and k are then short to write.
      1. Empty freelist: return None. The None clause asks for t * size in used for every
         t < nslots(): an assert forall over t whose body calls the two div_mod lemmas on
         (t, z): t * z is a multiple of z with quotient t. wf() at entry does the rest.   R2 R5
      2. Otherwise pop the last free slot s (pop().unwrap()).
      3. off = s as u64 * self.size multiplies two variables, so bound the product first: one
         nonlinear_arith assert that k * z + z <= 4096, from k < n and n == 4096 / z. It also
         gives the `off + size <= 4096` clause.                                              R3
      4. Call the two lemmas on (k, z): off % size == 0 and off / size == k. With them,
         freshness (!used.contains(off)) follows from wf(): slot k was on freelist.          R2
      5. No overlap: an assert forall over o in old used, proved by one nonlinear_arith whose
         requires say o is a multiple of z with a quotient other than k.                     R4
      6. Restate the pop as a push: old freelist == new freelist with s pushed. Then
         "x is on the old list" is "x == s or x is on the new list", and no_duplicates says s
         is not on the new list.                                                             R6
      7. Insert off into used in a proof block, then re-prove wf()'s set clause for the new
         state with an assert forall over o. The one case the verifier cannot settle alone: o
         is a multiple of z below the page whose slot casts to s. Then o == off, by
         nonlinear_arith from o % z == 0, o / z == k and off == k * z.                    R7 W1
      Steps 4 and 5 use off, so they follow step 3's product; their order is free, and step 6
      may come anywhere before step 7's assert forall.
      Checkpoints. Without step 1's assert forall: "postcondition not satisfied" on
      `match r`. Without step 3: "possible arithmetic underflow/overflow" on
      `s as u64 * self.size`, and "postcondition not satisfied" on `match r`. Without step 4's
      lemma_mod_multiples_basic: "postcondition not satisfied" on `match r`, and "assertion
      failed" on step 7's assert forall; without its lemma_div_by_multiple, only that
      "assertion failed". Without step 5's nonlinear_arith: "assertion failed" on
      `assert forall|o: nat| old(self).used@.contains(o) implies …`. Without step 6, or without
      step 7's `o == off`: "assertion failed" on step 7's assert forall.
    */
// BEGIN SPEC
    fn alloc(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).size == old(self).size,
            match r {
                Some(off) => {
                    &&& off % old(self).size == 0
                    &&& off + old(self).size <= 4096
                    &&& !old(self).used@.contains(off as nat)
                    &&& forall|o: nat| old(self).used@.contains(o) ==>
                            o + old(self).size <= off || off + old(self).size <= o
                    &&& final(self).used@ == old(self).used@.insert(off as nat)
                },
                None => {
                    &&& forall|t: nat| t < old(self).nslots() ==>
                            #[trigger] old(self).used@.contains(t * (old(self).size as nat))
                    &&& *final(self) == *old(self)
                },
            },
// END SPEC
    {
        let ghost z = self.size as nat;
        let ghost n = self.nslots();
        if self.freelist.len() == 0 {
            assert forall|t: nat| t < n implies #[trigger] self.used@.contains(t * z) by {
                lemma_mod_multiples_basic(t as int, z as int);
                lemma_div_by_multiple(t as int, z as int);
            }
            return None;
        }
        let s = self.freelist.pop().unwrap();
        let ghost k = s as nat;
        // WHY: exec s * size multiplies two variables; the overflow goal needs a product bound.
        assert(k * z + z <= 4096) by (nonlinear_arith) requires k < n, n == 4096nat / z, z > 0;
        let off = s as u64 * self.size;
        proof {
            lemma_mod_multiples_basic(k as int, z as int);
            lemma_div_by_multiple(k as int, z as int);
        }
        assert forall|o: nat| old(self).used@.contains(o) implies o + z <= off || off + z <= o by {
            assert(o + z <= k * z || k * z + z <= o) by (nonlinear_arith)
                requires o % z == 0, o / z != k, z > 0;
        }
        assert(old(self).freelist@ =~= self.freelist@.push(s));
        proof { self.used@ = self.used@.insert(off as nat); }
        assert forall|o: nat| #[trigger] self.used@.contains(o) <==>
            o % z == 0 && o / z < n && !self.freelist@.contains((o / z) as u16) by {
            if o % z == 0 && o / z < n && (o / z) as u16 == s {
                // WHY: the context's product facts block this step; nonlinear_arith starts clean.
                assert(o == off) by (nonlinear_arith) requires o % z == 0, o / z == k, off == k * z, z > 0;
            }
        }
        Some(off)
    }

    /* SKELETON · free
      1. The slot is s = off / self.size (exec `/` is exact). wf() and the requires give
         off % size == 0, s < nslots() and s not on freelist.
      2. Push s as u16 onto freelist, and remove off from used in a proof block. The push
         keeps no_duplicates, since s was not on the list.
      3. Make the push's effect on contains known: x is on the new list iff x is on the old
         list or x == s.                                                                     R8
      4. Re-prove wf()'s set clause with an assert forall over o, as in alloc's step 7. The
         case left: o is a multiple of z below the page whose slot casts to s. Then o == off,
         by nonlinear_arith from o % z == 0, off % z == 0 and o / z == off / z.           R7 W1
      The push and the ghost remove may come in either order; step 3's line must come before
      step 4's assert forall (a broadcast use holds from its line on).
      Checkpoints. Without step 3, or without step 4's `o == off`: "assertion failed" on
      `assert forall|o: nat| #[trigger] self.used@.contains(o) <==> …`.
    */
// BEGIN SPEC
    fn free(&mut self, off: u64)
        requires
            old(self).wf(),
            old(self).used@.contains(off as nat),
        ensures
            final(self).wf(),
            final(self).size == old(self).size,
            final(self).used@ == old(self).used@.remove(off as nat),
// END SPEC
    {
        let s = off / self.size;
        let ghost z = self.size as nat;
        let ghost n = self.nslots();
        self.freelist.push(s as u16);
        proof { self.used@ = self.used@.remove(off as nat); }
        broadcast use lemma_seq_contains_after_push;
        assert forall|o: nat| #[trigger] self.used@.contains(o) <==>
            o % z == 0 && o / z < n && !self.freelist@.contains((o / z) as u16) by {
            if o % z == 0 && o / z < n && (o / z) as u16 == s as u16 {
                assert(o == off) by (nonlinear_arith)
                    requires o % z == 0, (off as nat) % z == 0, o / z == (off as nat) / z, z > 0;
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alloc and free end by re-proving wf()'s set clause for the new state with an assert forall
    over the offset o (W1, R7); they need what pop and push do to contains (R6, R8) and the
    div/mod facts about t * size (R2). new ends with an assert forall over slots k: every slot is
    on the list (R1). alloc's None arm is an assert forall over t with lemma calls inside (R5).
H2. new: a push loop with entry k == k, then R1's witness assert. alloc: return None on an empty
    list after an assert forall calling R2's two lemmas on (t, z); else pop s, bound the product
    (R3), call R2's lemmas on (k, z), prove no overlap (R4), restate the pop (R6), insert, and
    re-prove the set clause. free: s = off / size, push, remove, R8, re-prove the set clause.
    In both set-clause proofs the only hard case is an o whose slot is s: show o == off (R7).
H3. alloc, after the pop:
      assert(k * z + z <= 4096) by (nonlinear_arith) requires k < n, n == 4096nat / z, z > 0;
      assert(old(self).freelist@ =~= self.freelist@.push(s));
    and in both set-clause proofs:
      if o % z == 0 && o / z < n && (o / z) as u16 == s { assert(o == off) by (nonlinear_arith) requires …; }
    new's last step:
      assert forall|k: nat| k < s.nslots() implies #[trigger] s.freelist@.contains(k as u16) by { … }
*/
