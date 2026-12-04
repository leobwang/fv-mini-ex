// H041 | Open-addressing hash map insert | 1-2 h | open addressing, linear probing, Ghost<Map> field, no_gaps invariant, % wrap-around, div_mod lemmas, exists witnesses, choose, frame assert, &mut self, milestones
// GOAL
//   OaMap is a hash map from u64 keys to u64 values kept by open addressing with linear probing.
//   slots is a Vec of cap = slots.len() slots; a slot is None (empty) or Some((k, v)), a key and
//   its value. Key k first tries its home slot k % cap, then the next slots round the table:
//   probe(k, d, cap) = (k % cap + d) % cap is the slot k tries on its step d (d = 0, 1, ...),
//   wrapping from cap - 1 back to 0. For a slot sequence t, has_key(t, j, k) says slot j holds
//   key k, and present(t, k) says some slot holds k. no_gaps(t) is linear probing's invariant:
//   every stored key k sits at some probe distance dk < cap (probe(k, dk, cap) is its slot), and
//   every slot it tried before (probe(k, d, cap) for d < dk) is occupied. That is why a search
//   for k may stop at the first empty slot on k's probe sequence. m is a ghost Map<u64, u64>
//   (spec-only state, read as m@): m@.dom().contains(k) says k is a key of the map, m@[k] is its
//   value, m@.insert(k, v) is the map with k mapped to v. The frozen well_formed says that
//   0 < cap < usize::MAX / 2 (so an exec h + d with h, d < cap cannot overflow), no_gaps holds,
//   no key sits in two slots, and m agrees with the slots: k is a key of m@ exactly when present,
//   and a slot holding k holds the value m@[k]. old(self) and final(self) are self on entry and
//   on return.
//   Implement get(k): Some(m@[k]) when k is a key of m@, None otherwise. Implement insert(k, v),
//   given that some slot is empty: overwrite k's slot if k is present, else fill the first empty
//   slot on k's probe sequence; keep well_formed and cap, and make m@ become old m@.insert(k, v).
//   No resizing, no deletion, no tombstones. Three milestones split the work: find_slot (the
//   probe loop that both methods share), lemma_probe_covers (every slot lies on every key's
//   probe sequence) and lemma_set_present (which keys are present after one slot is written).
//
// GUIDE
//   Entries R1–R8, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used, milestones
//   included. Checkpoint experiments edit this file in place (save, then undo): tools/check-file
//   rejects a copy as "not a problem file". `./check -v verus H041` prints the whole output.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_mod_add_multiples_vanish, lemma_small_mod};

verus! {

/* SKELETON · get
  Given (frozen, nothing to write): probe, has_key, present, no_gaps, the struct and
  well_formed. Work bottom-up: the milestones lemma_probe_covers and find_slot first, get last.
  1. lemma_probe_covers (milestone): every slot j is probe(k, d, cap) for some d < cap. Let
     h = k % cap; 0 <= h < cap the verifier knows by itself. Split on j >= h, and in each
     branch work out the distance d from h to j (yours to derive).
       j >= h: no wrap. probe at your d is j % cap, which is j by lemma_small_mod.          R1, W1
       j < h: one wrap round the table. probe at your d is (cap + j) % cap;
       lemma_mod_add_multiples_vanish takes it to j % cap, and R1 again to j.                R2
     In each branch, assert that probe at your d is j: the exists goal needs that term as
     its witness.                                                                             R3
  2. find_slot (milestone): h = (k % (cap as u64)) as usize, then a probe loop
     `while d < cap` with j = (h + d) % cap. Invariants: what the loop needs from `requires`
     (well_formed, cap == slots.len()), what h is, d <= cap, and the scanned part: every probe
     before d is occupied and does not hold k (a forall over e with 0 <= e < d).             R5
     In the body, before reading slots[j], assert that j is probe(k, d, cap): the invariant
     and no_gaps are about probe(…) terms, and the exec value j is not one.                  R4
     Then: Some with key k, return (j, true); None, return (j, false). That k is absent, and
     that j is reached over occupied probes, the verifier proves by itself from the invariant,
     the R4 assert and no_gaps (M085's argument: a stored k at distance dk < d contradicts the
     invariant, dk > d contradicts no_gaps at the empty slot).
  3. After the loop every probe held another key: return (cap, false). The last ensures
     (every slot is occupied) is an `assert forall` over the slot j whose body is just the
     call lemma_probe_covers(k, j, cap): j is some probe, and the invariant covers that probe.
  4. get: call find_slot. If found, match self.slots[j] and return Some of its value;
     otherwise None. well_formed's agreement clauses turn has_key and !present into the map
     facts by themselves.
  Checkpoints (measured on the solution). In find_slot, without the R4 assert: "postcondition
  not satisfied" on `!res.1 ==> !present(self.slots@, k)` and on the clause after it, both at
  `return (j, false)`. Without the scanned-part invariant: "postcondition not satisfied" on
  `!res.1 ==> !present(self.slots@, k)` at both returns of (_, false), and on the reach clause,
  plus "assertion failed" on the `assert forall` after the loop. Without the lemma_probe_covers
  call: only that "assertion failed". In
  lemma_probe_covers, without lemma_small_mod: "assertion failed" on both witness asserts;
  without lemma_mod_add_multiples_vanish: "assertion failed" on the second; without a witness
  assert: "postcondition not satisfied" on the exists.
*/
// BEGIN SPEC
spec fn probe(k: u64, d: int, cap: int) -> int {
    (k as int % cap + d) % cap
}

spec fn has_key(t: Seq<Option<(u64, u64)>>, j: int, k: u64) -> bool {
    t[j] is Some && t[j].unwrap().0 == k
}

spec fn present(t: Seq<Option<(u64, u64)>>, k: u64) -> bool {
    exists|j: int| 0 <= j < t.len() && #[trigger] has_key(t, j, k)
}

spec fn no_gaps(t: Seq<Option<(u64, u64)>>) -> bool {
    forall|j: int, k: u64|
        0 <= j < t.len() && #[trigger] has_key(t, j, k) ==> exists|dk: int|
            0 <= dk < t.len() && #[trigger] probe(k, dk, t.len() as int) == j && forall|d: int|
                0 <= d < dk ==> (#[trigger] t[probe(k, d, t.len() as int)]) is Some
}

struct OaMap {
    slots: Vec<Option<(u64, u64)>>,
    m: Ghost<Map<u64, u64>>,
}

impl OaMap {
    spec fn well_formed(&self) -> bool {
        &&& 0 < self.slots.len() < usize::MAX / 2
        &&& no_gaps(self.slots@)
        &&& forall|j1: int, j2: int, k: u64|
            0 <= j1 < self.slots.len() && 0 <= j2 < self.slots.len()
                && #[trigger] has_key(self.slots@, j1, k) && #[trigger] has_key(self.slots@, j2, k)
                ==> j1 == j2
        &&& forall|k: u64|
            #![trigger self.m@.dom().contains(k)]
            #![trigger present(self.slots@, k)]
            self.m@.dom().contains(k) <==> present(self.slots@, k)
        &&& forall|j: int, k: u64|
            0 <= j < self.slots.len() && #[trigger] has_key(self.slots@, j, k)
                ==> self.m@[k] == self.slots@[j].unwrap().1
    }

    fn get(&self, k: u64) -> (r: Option<u64>)
        requires
            self.well_formed(),
        ensures
            r == (if self.m@.dom().contains(k) { Some(self.m@[k]) } else { None }),
// END SPEC
    {
        let (j, found) = self.find_slot(k);
        if found {
            match self.slots[j] {
                Some((_, val)) => Some(val),
                None => None,
            }
        } else {
            None
        }
    }

    /* SKELETON · insert
      1. lemma_set_present (milestone), with t2 = t.update(j, Some((k, v))): one
         `assert forall` over k2 of the ensures, proved in both directions with choose (R8):
           present(t2, k2): choose a slot jj that holds k2 in t2. If jj is not j, the same
           slot holds k2 in t: assert it. (If jj is j, then k2 is k.)
           k2 == k: assert the witness, slot j of t2.
           otherwise, present(t, k2): choose its slot in t and assert that t2 holds k2
           there too (it is not j, since slot j of t is empty or holds k).                   R8
      2. insert: save the old slots in a ghost variable t, then call find_slot(k). That its
         index is below cap the verifier sees by itself: the requires' empty slot rules out
         find_slot's last ensures.
      3. One write serves both cases (overwrite and fill): set slot j to Some((k, v)), then
         update the ghost map to self.m@.insert(k, v).                                        R6, W2
      4. The proof, after the writes, in one `proof { }` block (insert is exec; only ghost
         code may call a proof fn or write `j as int`). A frame assert: at every slot other
         than j, has_key is the same in self.slots@ as in t (a forall over the slot and the
         key, with has_key on self.slots@ as its trigger; the formula is yours to write). Every clause
         of well_formed is built from has_key, so with it the verifier re-checks no_gaps, the
         one-slot-per-key clause and the values by itself; for a filled slot, find_slot's
         reach clause is the new key's own no_gaps witness. Then, in the same block, call
         lemma_set_present(t, j as int, k, v) for the key-set clause.                        R7, W2
      Checkpoints (measured on the solution). Without the frame assert: "postcondition not
      satisfied" on `final(self).well_formed()`, with ✘ on no_gaps, on `j1 == j2` and on the
      values clause. Without the lemma_set_present call: the same postcondition, with ✘ on
      the present clause. Without the ghost-map update: the same postcondition, and
      "postcondition not satisfied" on `final(self).m@ == old(self).m@.insert(k, v)`. In
      lemma_set_present, without any one of its three witness asserts: "assertion failed" on
      the `assert forall`.
    */
// BEGIN SPEC
    fn insert(&mut self, k: u64, v: u64)
        requires
            old(self).well_formed(),
            exists|j: int| 0 <= j < old(self).slots.len() && (#[trigger] old(self).slots@[j]) is None,
        ensures
            final(self).well_formed(),
            final(self).slots.len() == old(self).slots.len(),
            final(self).m@ == old(self).m@.insert(k, v),
// END SPEC
    {
        let ghost t = self.slots@;
        let (j, found) = self.find_slot(k);
        self.slots.set(j, Some((k, v)));
        self.m = Ghost(self.m@.insert(k, v));
        proof {
            // WHY: every clause of well_formed is built from has_key. Saying that has_key is
            // unchanged at every other slot lets the verifier re-check those clauses by itself.
            assert(forall|j2: int, k2: u64| 0 <= j2 < t.len() && j2 != j
                ==> #[trigger] has_key(self.slots@, j2, k2) == has_key(t, j2, k2));
            lemma_set_present(t, j as int, k, v);
        }
    }

    // MILESTONE (optional: change or delete)
    // The probe loop: either k's slot (found), or k is absent and res.0 is the first empty slot
    // on k's probe sequence, reached over occupied probes (the "reach clause", the fourth
    // ensures), or res.0 == cap and no slot is empty.
    fn find_slot(&self, k: u64) -> (res: (usize, bool))
        requires
            self.well_formed(),
        ensures
            res.0 <= self.slots.len(),
            res.1 ==> res.0 < self.slots.len() && has_key(self.slots@, res.0 as int, k),
            !res.1 ==> !present(self.slots@, k),
            // the reach clause
            !res.1 && res.0 < self.slots.len() ==> self.slots@[res.0 as int] is None
                && exists|d: int|
                0 <= d < self.slots.len() && #[trigger] probe(k, d, self.slots.len() as int) == res.0
                    && forall|e: int|
                    0 <= e < d ==> (#[trigger] self.slots@[probe(k, e, self.slots.len() as int)]) is Some,
            res.0 == self.slots.len() ==> forall|j: int|
                0 <= j < self.slots.len() ==> (#[trigger] self.slots@[j]) is Some,
    {
        let cap = self.slots.len();
        let h = (k % (cap as u64)) as usize;
        let mut d: usize = 0;
        while d < cap
            invariant
                self.well_formed(),
                cap == self.slots.len(),
                h == k as int % cap as int,
                d <= cap,
                forall|e: int| 0 <= e < d ==>
                    (#[trigger] self.slots@[probe(k, e, cap as int)]) is Some
                    && !has_key(self.slots@, probe(k, e, cap as int), k),
            decreases cap - d,
        {
            let j = (h + d) % cap;
            // WHY: the invariant and no_gaps fire only at probe(..) terms; j is just a number.
            assert(j == probe(k, d as int, cap as int));
            match self.slots[j] {
                None => {
                    return (j, false);
                },
                Some((kk, _)) => {
                    if kk == k {
                        return (j, true);
                    }
                },
            }
            d = d + 1;
        }
        proof {
            assert forall|j: int| 0 <= j < cap implies (#[trigger] self.slots@[j]) is Some by {
                lemma_probe_covers(k, j, cap as int);
            }
        }
        (cap, false)
    }
}

// MILESTONE (optional: change or delete)
// Every slot j lies on the probe sequence of every key k.
proof fn lemma_probe_covers(k: u64, j: int, cap: int)
    requires
        0 <= j < cap,
    ensures
        exists|d: int| 0 <= d < cap && #[trigger] probe(k, d, cap) == j,
{
    let h = k as int % cap;
    lemma_small_mod(j as nat, cap as nat);
    if j >= h {
        assert(probe(k, j - h, cap) == j);
    } else {
        // WHY: probe at this d is (cap + j) % cap; the solver does not drop the cap by itself.
        lemma_mod_add_multiples_vanish(j, cap);
        assert(probe(k, j + cap - h, cap) == j);
    }
}

// MILESTONE (optional: change or delete)
// Writing key k into slot j (empty, or already holding k) makes exactly k present in addition.
proof fn lemma_set_present(t: Seq<Option<(u64, u64)>>, j: int, k: u64, v: u64)
    requires
        0 <= j < t.len(),
        t[j] is None || has_key(t, j, k),
    ensures
        forall|k2: u64|
            #[trigger] present(t.update(j, Some((k, v))), k2) <==> (k2 == k || present(t, k2)),
{
    let t2 = t.update(j, Some((k, v)));
    assert forall|k2: u64| #[trigger] present(t2, k2) <==> (k2 == k || present(t, k2)) by {
        if present(t2, k2) {
            let jj = choose|jj: int| 0 <= jj < t2.len() && has_key(t2, jj, k2);
            if jj != j {
                assert(has_key(t, jj, k2));
            }
        }
        if k2 == k {
            assert(has_key(t2, j, k));
        } else if present(t, k2) {
            let jj = choose|jj: int| 0 <= jj < t.len() && has_key(t, jj, k2);
            assert(has_key(t2, jj, k2));
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. lemma_probe_covers is W1 for slots at or after the home slot, plus R2 for the
    slots before it. find_slot is M085's lookup loop that also reports where k would go: R5's
    scanned-part invariant and R4's naming assert. lemma_set_present is R8 in both directions.
    Then get and insert are a few lines each, and insert writes once for both cases (R6).
H2. find_slot's invariant: every probe e < d is occupied and does not hold k; before reading
    slot j, assert that j is probe(k, d, cap). After the loop, an `assert forall` over the slots
    whose body calls lemma_probe_covers. In insert, after the two writes, a frame assert (R7):
    has_key is unchanged at every other slot. no_gaps, uniqueness and the values then follow by
    themselves; lemma_set_present gives the key-set clause. lemma_probe_covers's witnesses, with
    h = k % cap: d = j - h when j >= h, and d = j + cap - h (one wrap) when j < h.
H3. find_slot:  invariant forall|e: int| 0 <= e < d ==>
                    (#[trigger] self.slots@[probe(k, e, cap as int)]) is Some
                    && !has_key(self.slots@, probe(k, e, cap as int), k),
                body:      assert(j == probe(k, d as int, cap as int));
    insert:     assert(forall|j2: int, k2: u64| 0 <= j2 < t.len() && j2 != j
                    ==> #[trigger] has_key(self.slots@, j2, k2) == has_key(t, j2, k2));
    lemma_probe_covers: let h = k as int % cap; lemma_small_mod(j as nat, cap as nat); then
        if j >= h { assert(probe(k, j - h, cap) == j); }
        else { lemma_mod_add_multiples_vanish(j, cap); assert(probe(k, j + cap - h, cap) == j); }
*/
