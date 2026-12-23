// M210 | Store buffer forwarding | 15-20 min | recursive spec over a Seq of tuples, induction lemma, reveal_with_fuel, Seq::take, backward scan with early return, &mut self view refinement, Vec::remove [R35]
// GOAL
//   One core's store buffer keeps its stores that have not reached memory yet, oldest first, as
//   stores: Vec<(u64, u64)> of (word address, value) pairs in front of mem: Vec<u64> (word a of
//   memory is mem[a]). well_formed: every buffered address is < mem.len(). apply(m, s) is memory
//   m after the stores of s are written into it oldest first: it peels off the OLDEST store, s[0].
//   The core sees view() = apply(mem@, stores@). Single core only: no other cores, no TSO.
//   Seq notation: s.push(x) is s with x appended (the youngest), s.drop_first() is s without
//   s[0], s.take(i) is the first i entries, m.update(i, v) is m with entry i replaced by v.
//   lemma_apply_len (apply keeps the length) is given, already proved.
//   1. lemma_apply_push: a younger store appended to s updates apply's result at its address.
//   2. load(a): scan from the youngest store to the oldest, return the value of the first one to
//      address a (store-to-load forwarding), else mem[a]. Prove both: r is that value (the first
//      ensures: some stores[i] is (a, r) and no later store goes to a, or no store goes to a and
//      r is mem[a]), and r equals view()[a].
//   3. store(a, v): append (a, v), leaving mem alone. The view becomes view().update(a, v).
//   4. drain_one: write the oldest store into mem (mem becomes mem.update(a, v) for the oldest
//      (a, v)) and remove it from stores. The view does not change.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn apply(m: Seq<u64>, s: Seq<(u64, u64)>) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        m
    } else {
        apply(m.update(s[0].0 as int, s[0].1), s.drop_first())
    }
}

pub struct StoreBuffer {
    pub mem: Vec<u64>,
    pub stores: Vec<(u64, u64)>,
}

impl StoreBuffer {
    pub open spec fn well_formed(&self) -> bool {
        forall|i: int| 0 <= i < self.stores.len() ==> (#[trigger] self.stores[i]).0 < self.mem.len()
    }

    pub open spec fn view(&self) -> Seq<u64> {
        apply(self.mem@, self.stores@)
    }
}

// Given, already proved: apply keeps the length of memory.
proof fn lemma_apply_len(m: Seq<u64>, s: Seq<(u64, u64)>)
    ensures
        apply(m, s).len() == m.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_apply_len(m.update(s[0].0 as int, s[0].1), s.drop_first());
    }
}
// END SPEC

/* SKELETON · lemma_apply_push
  By induction on s.len() (`decreases` is given). Split on s.len() == 0.
  1. s empty: s.push(x) is the one-store sequence [x], and apply must unfold TWICE on it (once
     for x, once for the empty rest). Give apply fuel 2.                                     R3
  2. s not empty: the induction hypothesis is a recursive call on what apply recurses on:
     memory m with s[0] written, the rest s.drop_first(), the same x.                        R1
  3. s not empty: apply(m, s.push(x)) recurses on s.push(x).drop_first(), the hypothesis talks
     about s.drop_first().push(x). Assert that these two are equal (=~=).                    R2
  Checkpoints (try them on a copy with tools/check-file <copy>). Without step 1, 2 or 3:
  "postcondition not satisfied", each time on the one ensures clause.
*/
// BEGIN SPEC
proof fn lemma_apply_push(m: Seq<u64>, s: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        apply(m, s.push(x)) == apply(m, s).update(x.0 as int, x.1),
    decreases s.len(),
// END SPEC
{
    if s.len() == 0 {
        // WHY: apply(m, [x]) unfolds to apply(m.update(..), []), which needs a second unfolding.
        reveal_with_fuel(apply, 2);
    } else {
        lemma_apply_push(m.update(s[0].0 as int, s[0].1), s.drop_first(), x);
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));
    }
}

impl StoreBuffer {
    /* SKELETON · load
      Write s = self.stores@, m = self.mem@. The stores from i on are the younger ones, already
      scanned and none of them to a; take(i) is the older part, still to scan.
      1. let mut i = self.stores.len(); then assert s.take(i) =~= s, so the invariant below
         holds before the loop.                                                              R4
      2. while i > 0, with `decreases i`, and these invariants:                              R5
           i <= self.stores.len()                    where the next read, stores[i - 1], lands
           a < self.mem.len()                        restated from `requires` (loop isolation)
           forall|j| i <= j < … ==> …                no store from i on goes to a: this gives the
                                                     first ensures (trigger: self.stores[j])
           self.view()[a as int] == apply(m, s.take(i as int))[a as int]
                                                     the younger stores do not change word a
      3. In the body read e = self.stores[i - 1] and, in a proof block, with
         let t = s.take(i - 1):
           assert s.take(i as int) =~= t.push(e)     take(i) is take(i - 1) plus one store    R4
           lemma_apply_push(m, t, e)                 apply on that pushed sequence             W1
           lemma_apply_len(m, t)                     the length, so the update facts at a hold R6
      4. if e.0 == a, return e.1 (the invariant and step 3 give view()[a] == e.1); else i = i - 1.
      5. After the loop i == 0: s.take(0) is empty and apply(m, empty) is m, with no step. Return
         self.mem[a as usize] (a < mem.len(), so the cast is exact).
      The `exists` in the first ensures needs no step: at return e.1 the verifier finds the index
      i - 1 itself, from the read self.stores[i - 1].
      Checkpoints (try them on a copy with tools/check-file <copy>). The stub's 0: "postcondition
      not satisfied" twice, once per ensures clause. Without step 1: "invariant not satisfied
      before loop". Without the take assert of step 3, or without the lemma_apply_push call:
      "invariant not satisfied at end of loop body" and "postcondition not satisfied" on the view
      clause (at return e.1). Without the lemma_apply_len call, or without the restated
      `a < self.mem.len()`: only that postcondition error. Without the forall invariant:
      "postcondition not satisfied" twice, both on the first ensures (at return e.1 and at the
      end). Without the view invariant: the same two places, both on the view clause. Without
      `i <= self.stores.len()`: "precondition not satisfied" at stores[i - 1], and "assertion
      failed" on the take assert.
    */
// BEGIN SPEC
    fn load(&self, a: u64) -> (r: u64)
        requires
            a < self.mem.len(),
        ensures
            // r comes from the youngest buffered store to a, or from memory when there is none.
            (exists|i: int| 0 <= i < self.stores.len() && #[trigger] self.stores[i] == (a, r)
                && forall|j: int| i < j < self.stores.len() ==> (#[trigger] self.stores[j]).0 != a)
            || ((forall|i: int| 0 <= i < self.stores.len() ==> (#[trigger] self.stores[i]).0 != a)
                && r == self.mem[a as int]),
            r == self.view()[a as int],
// END SPEC
    {
        let mut i = self.stores.len();
        assert(self.stores@.take(i as int) =~= self.stores@);
        while i > 0
            invariant
                i <= self.stores.len(),
                a < self.mem.len(),
                forall|j: int| i <= j < self.stores.len() ==> (#[trigger] self.stores[j]).0 != a,
                self.view()[a as int] == apply(self.mem@, self.stores@.take(i as int))[a as int],
            decreases i,
        {
            let e = self.stores[i - 1];
            proof {
                let t = self.stores@.take(i - 1);
                assert(self.stores@.take(i as int) =~= t.push(e));
                lemma_apply_push(self.mem@, t, e);
                // WHY: m.update(k, v)[k] == v is known only for 0 <= k < m.len().
                lemma_apply_len(self.mem@, t);
            }
            if e.0 == a {
                return e.1;
            }
            i = i - 1;
        }
        self.mem[a as usize]
    }

    /* SKELETON · store
      1. self.stores.push((a, v)); mem is not touched.
      2. In a proof block: lemma_apply_push on the OLD buffer, old(self).stores@, and (a, v).
         After the push, self.stores@ == old(self).stores@.push((a, v)) is known, so the lemma
         gives the view clause; well_formed of the new buffer needs nothing.                  R7
      Checkpoints (try them on a copy with tools/check-file <copy>). Without step 2:
      "postcondition not satisfied" on the view clause.
    */
// BEGIN SPEC
    fn store(&mut self, a: u64, v: u64)
        requires
            old(self).well_formed(),
            a < old(self).mem.len(),
        ensures
            final(self).well_formed(),
            final(self).mem@ == old(self).mem@,
            final(self).stores@ == old(self).stores@.push((a, v)),
            final(self).view() == old(self).view().update(a as int, v),
// END SPEC
    {
        self.stores.push((a, v));
        proof {
            lemma_apply_push(self.mem@, old(self).stores@, (a, v));
        }
    }

    /* SKELETON · drain_one
      1. let (a, v) = self.stores.remove(0); it returns the oldest store and shifts the rest
         down, so self.stores@ == old(self).stores@.remove(0).                               R8
      2. self.mem.set(a as usize, v); this is the mem clause. Its index precondition comes from
         well_formed at index 0 (the removed store is old(self).stores[0]).                  R8
      No proof is needed: apply peels off the oldest store, so apply(m, s) is by definition
      apply(m.update(s[0].0, s[0].1), s.drop_first()), which is the new view.
      Checkpoints (try them on a copy with tools/check-file <copy>). Without step 2:
      "postcondition not satisfied" on the mem clause and on the view clause. With
      self.stores.pop().unwrap() in place of remove(0): "postcondition not satisfied" on the mem
      clause and on the stores clause.
    */
// BEGIN SPEC
    fn drain_one(&mut self)
        requires
            old(self).well_formed(),
            old(self).stores.len() > 0,
        ensures
            final(self).well_formed(),
            final(self).mem@ == old(self).mem@.update(old(self).stores[0].0 as int, old(self).stores[0].1),
            final(self).stores@ == old(self).stores@.drop_first(),
            final(self).view() == old(self).view(),
// END SPEC
    {
        let (a, v) = self.stores.remove(0);
        self.mem.set(a as usize, v);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_apply_push is an induction on s that follows apply's own recursion: a recursive call
    (R1), one =~= to line up the two sequences (R2), and fuel for the base case (R3); W1 is the
    same lemma for a different fold. load is W2 with Vec reads, plus the length lemma (R6) and
    R5's invariant that no scanned store goes to a. store is one lemma call (R7); drain_one is
    code only (R8).
H2. load needs two invariants. One is about the scanned, younger part: no store from i on goes to
    a (R5). The other ties the view to the unscanned, older part of the buffer:
    view()[a] == apply(mem@, stores@.take(i))[a]. Each pass splits take(i) into take(i - 1) plus
    stores[i - 1] (R4) and applies lemma_apply_push to it; lemma_apply_len makes the update
    facts at a available (R6). Restate a < mem.len() in the invariant (R5).
H3. lemma_apply_push: if s.len() == 0 { reveal_with_fuel(apply, 2); } else {
        lemma_apply_push(m.update(s[0].0 as int, s[0].1), s.drop_first(), x);
        assert(s.push(x).drop_first() =~= s.drop_first().push(x)); }
    load's younger part: forall|j: int| i <= j < self.stores.len() ==> (#[trigger] self.stores[j]).0 != a
    load body: let e = self.stores[i - 1];
        proof { let t = self.stores@.take(i - 1); assert(self.stores@.take(i as int) =~= t.push(e));
                lemma_apply_push(self.mem@, t, e); lemma_apply_len(self.mem@, t); }
    store: self.stores.push((a, v)); proof { lemma_apply_push(self.mem@, old(self).stores@, (a, v)); }
    drain_one: let (a, v) = self.stores.remove(0); self.mem.set(a as usize, v);
*/
