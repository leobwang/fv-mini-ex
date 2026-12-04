// H024 | Sorted-Vec map: insert and remove | 45-90 min | Map view, Vec::insert, Vec::remove, Seq insert/remove index shifting, to_set witnesses, assert forall, choose uniqueness, well_formed, &mut self, milestones
// GOAL
//   SortedMap stores a finite map from u64 keys to u64 values in two Vecs, as in M055: vals[i] is
//   the value of keys[i]. The given well_formed (Style W: a spec fn that every method requires and
//   gives back) says that the two Vecs have the same length and that strict(keys@) holds:
//   strict(ks) says the keys strictly increase (ks[i] < ks[j] whenever i < j). The view self@ is
//   map_of(keys@, vals@), where map_of(ks, vs) is a vstd Map<u64, u64> (a finite map) built by
//   Map::new(D, f): its key set D is ks.to_set(), the set of entries of ks, and each key k maps to
//   f(k) = vs[idx_of(ks, k)], where idx_of(ks, k) is an index i with ks[i] == k picked by choose.
//   For a Map mp, mp.contains_key(k) says k is a key of mp and mp[k] is its value; mp.insert(k, v)
//   is mp with k mapped to v (added, or overwritten) and mp.remove(k) is mp without the key k.
//   old(self) and final(self) are self on entry and on return.
//   Implement insert(k, v): the view becomes old view.insert(k, v). Implement remove(k): the view
//   becomes old view.remove(k), and the result is Some(old view[k]) when k was a key and None
//   otherwise. Both keep well_formed. On a Vec v, v.insert(i, x) puts x at index i and moves the
//   entries from i on up by one; v.remove(i) takes out (and returns) the entry at i and moves the
//   later ones down by one. Seq has the same two operations in spec code. insert needs no bound
//   such as keys.len() < usize::MAX: Vec::insert has no such requires at this Verus (cheatsheet
//   R6). Three milestones split the work: find (where k is, or where it would go) and one view
//   lemma per operation.
//
// GUIDE
//   Entries R1–R7, W1–W3: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used, milestones
//   included. Checkpoint experiments edit this file in place (save, then undo): tools/check-file
//   rejects a copy as "not a problem file".

use vstd::prelude::*;

verus! {

/* SKELETON · insert
  Given (frozen, nothing to write): the struct, idx_of, strict, map_of, well_formed and the view.
  Work bottom-up: the milestones find and lemma_view_insert first, insert itself last.
  1. find (milestone): M055's scan `while i < len && keys[i] < k`, with the invariants
     i <= len and "every key before i is below k", and `decreases len - i`. Return the pair
     (i, i < len && keys[i] == k). The clause "every key from p on is >= k" needs no invariant
     of its own: the stop and strictness give it.                                             R1
  2. lemma_view_insert (milestone), with t = ks.insert(p, k). strict(t) the verifier proves by
     itself from the two bounds on k (R2). The map equality is compared key by key, and the
     values need nothing: strictness makes the chosen index of each key in t its shifted
     index (W1). What needs you is the key set:
       k is in t: a witness assert at index p                                                 R3
       every old key ks[j] is in t: an `assert forall` over the index j, with ks[j] as the
       trigger; inside, split at p: j < p stayed at j, j >= p moved up to j + 1, and give
       one witness assert in each branch                                                      R4, W1
       then state the key sets' equality: t.to_set() =~= ks.to_set().insert(k)               (R5)
  3. insert: call find. If found, overwrite in place with self.vals.set(p, v); the verifier
     sees the new view by itself. Otherwise call lemma_view_insert on self.keys@ and
     self.vals@ BEFORE changing them (W2), then insert k into keys and v into vals at p (R6).
     find's ensures give the lemma's two bounds (keys[p] is not k, so it is above k).         R6, W2
  Checkpoints (measured on the solution). Without the lemma call, or without the set in the
  found branch: "postcondition not satisfied" on `final(self)@ == old(self)@.insert(k, v)`.
  The lemma call moved after the two inserts: the same, plus "precondition not satisfied" on
  the call, ✘ on `k < tmp%.index(j)` (the new keys hold k itself at p). Without
  `self.vals.insert(p, v)`: "postcondition not satisfied" on `final(self).well_formed()` (✘ on
  the two lengths) and on the view. In find, with the loop condition in the other order:
  "precondition not satisfied" on `self.keys[i]`; without the "below k" invariant:
  "postcondition not satisfied" on `forall|j: int| 0 <= j < res.0 ==> self.keys[j] < k`. In
  lemma_view_insert: without the witness for k, "assertion failed" on the set =~=; without
  either branch's witness, "assertion failed" on the `assert forall`. Without the set =~= this
  lemma still verifies; remove's lemma is the one that needs it.
*/
// BEGIN SPEC
struct SortedMap {
    keys: Vec<u64>,
    vals: Vec<u64>,
}

spec fn idx_of(ks: Seq<u64>, k: u64) -> int {
    choose|i: int| 0 <= i < ks.len() && ks[i] == k
}

spec fn strict(ks: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ks.len() ==> ks[i] < ks[j]
}

spec fn map_of(ks: Seq<u64>, vs: Seq<u64>) -> Map<u64, u64> {
    Map::new(ks.to_set(), |k: u64| vs[idx_of(ks, k)])
}

impl SortedMap {
    spec fn well_formed(&self) -> bool {
        &&& self.keys.len() == self.vals.len()
        &&& strict(self.keys@)
    }
}

impl View for SortedMap {
    type V = Map<u64, u64>;

    closed spec fn view(&self) -> Map<u64, u64> {
        map_of(self.keys@, self.vals@)
    }
}

impl SortedMap {
    fn insert(&mut self, k: u64, v: u64)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self)@ == old(self)@.insert(k, v),
// END SPEC
    {
        let (p, found) = self.find(k);
        if found {
            self.vals.set(p, v);
        } else {
            // WHY: the lemma talks about the sequences it is given, so call it on the Vecs as
            // they are now; after the two inserts its ensures is exactly the new view.
            proof {
                lemma_view_insert(self.keys@, self.vals@, p as int, k, v);
            }
            self.keys.insert(p, k);
            self.vals.insert(p, v);
        }
    }

    /* SKELETON · remove
      1. lemma_view_remove (milestone), with t = ks.remove(p). strict(t) is automatic (R2), and
         so are the values (W3). Of the key sets only one direction needs you: every old key
         ks[j] other than ks[p] is still in t. One `assert forall` over j, with j != p in its
         condition; inside, split at p: j < p stayed, j > p moved down to j - 1; one witness
         assert in each branch. Then state t.to_set() =~= ks.to_set().remove(ks[p]).        R3, R4, W3
      2. remove: call find. If found, call lemma_view_remove on the current sequences BEFORE
         changing them (W2), remove index p from keys, remove it from vals keeping the
         returned value (R7), and return Some of it. That it is old view[k] the verifier sees
         by itself: k == keys[p], and strictness makes idx_of(keys@, k) equal to p.          R7, W2
      3. Not found: return None and change nothing. find's ensures and strictness say that no
         index holds k (M055), and removing a key that is not there leaves the map as it is. R5
      Checkpoints (measured on the solution). Without the lemma call: "postcondition not
      satisfied" on `final(self)@ == old(self)@.remove(k)`. The lemma call moved after the two
      removes: the same, plus "precondition not satisfied" on the call, with the ✘ on
      `tmp%% < tmp%%` (the `p < ks.len()` part of `0 <= p < ks.len()`, printed with temporaries:
      the keys are one shorter now). Without `self.keys.remove(p)`: "postcondition not satisfied"
      on `final(self).well_formed()` and on the view. Returning None in the found branch:
      "postcondition not satisfied" on `old(self)@.contains_key(k) ==> r == Some(old(self)@[k])`.
      In lemma_view_remove, without either branch's witness: "assertion failed" on the
      `assert forall`. Without the set =~= it still verifies, with less headroom: it needs
      --rlimit 2 (fails at 1) where the full proof passes at 0.5, against the 10 that
      tools/check-file gives; one run under heavy machine load measured "Resource limit (rlimit)
      exceeded" on it. Keep the =~=.
    */
    // BEGIN SPEC
    fn remove(&mut self, k: u64) -> (r: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self)@ == old(self)@.remove(k),
            old(self)@.contains_key(k) ==> r == Some(old(self)@[k]),
            !old(self)@.contains_key(k) ==> r is None,
    // END SPEC
    {
        let (p, found) = self.find(k);
        if found {
            proof {
                lemma_view_remove(self.keys@, self.vals@, p as int);
            }
            self.keys.remove(p);
            let x = self.vals.remove(p);
            Some(x)
        } else {
            None
        }
    }

    // MILESTONE (optional: change or delete)
    // Where k is, or where it would go: every key before p is below k, every key from p on is at
    // least k, and found says whether keys[p] is k.
    fn find(&self, k: u64) -> (res: (usize, bool))
        requires
            self.well_formed(),
        ensures
            res.0 <= self.keys.len(),
            forall|j: int| 0 <= j < res.0 ==> self.keys[j] < k,
            forall|j: int| res.0 <= j < self.keys.len() ==> k <= self.keys[j],
            res.1 <==> (res.0 < self.keys.len() && self.keys[res.0 as int] == k),
    {
        let mut i: usize = 0;
        while i < self.keys.len() && self.keys[i] < k
            invariant
                i <= self.keys.len(),
                forall|j: int| 0 <= j < i ==> self.keys[j] < k,
            decreases self.keys.len() - i,
        {
            i = i + 1;
        }
        (i, i < self.keys.len() && self.keys[i] == k)
    }
}

// MILESTONE (optional: change or delete)
// Inserting k at its place p in the keys, and v at p in the values, maps k to v.
proof fn lemma_view_insert(ks: Seq<u64>, vs: Seq<u64>, p: int, k: u64, v: u64)
    requires
        ks.len() == vs.len(),
        strict(ks),
        0 <= p <= ks.len(),
        forall|j: int| 0 <= j < p ==> ks[j] < k,
        forall|j: int| p <= j < ks.len() ==> k < ks[j],
    ensures
        strict(ks.insert(p, k)),
        map_of(ks.insert(p, k), vs.insert(p, v)) == map_of(ks, vs).insert(k, v),
{
    let t = ks.insert(p, k);
    assert(t[p] == k);
    assert forall|j: int| 0 <= j < ks.len() implies t.to_set().contains(#[trigger] ks[j]) by {
        if j < p {
            assert(t[j] == ks[j]);
        } else {
            assert(t[j + 1] == ks[j]);
        }
    }
    assert(t.to_set() =~= ks.to_set().insert(k));
}

// MILESTONE (optional: change or delete)
// Removing index p from both sequences removes the key ks[p] from the map.
proof fn lemma_view_remove(ks: Seq<u64>, vs: Seq<u64>, p: int)
    requires
        ks.len() == vs.len(),
        strict(ks),
        0 <= p < ks.len(),
    ensures
        strict(ks.remove(p)),
        map_of(ks.remove(p), vs.remove(p)) == map_of(ks, vs).remove(ks[p]),
{
    let t = ks.remove(p);
    assert forall|j: int| 0 <= j < ks.len() && j != p implies t.to_set().contains(#[trigger] ks[j]) by {
        if j < p {
            assert(t[j] == ks[j]);
        } else {
            assert(t[j - 1] == ks[j]);
        }
    }
    // WHY: without this =~= the map comparison has to rebuild the key sets itself, which takes
    // several times the solver resources (--rlimit 2 against 0.5); with it, only the values
    // are left, and they are automatic.
    assert(t.to_set() =~= ks.to_set().remove(ks[p]));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bottom-up. find is M055's scan returning a pair (R1). insert and remove are short once the
    two lemmas hold: find, then Vec::set, or Vec::insert/remove on both Vecs (R6, R7), with the
    lemma called on the Vecs before they change (W2). Each lemma is W1 or W3 at a general
    position p.
H2. In both lemmas the values and the strictness of the new sequence come by themselves; what
    fails is the key set. Its hard direction is "every old key is still there": an
    `assert forall` over the index j with ks[j] as the trigger (R4), split at p into the keys
    that stayed and the keys that moved, with a witness in each branch (R3) naming the index
    of ks[j] in the new sequence t: t[j] == ks[j] for j < p; t[j + 1] == ks[j] for j >= p after
    insert, and t[j - 1] == ks[j] for j > p after remove. The insert lemma also needs the witness for k
    itself.
H3. let t = ks.insert(p, k); assert(t[p] == k);
    assert forall|j: int| 0 <= j < ks.len() implies t.to_set().contains(#[trigger] ks[j]) by {
        if j < p { assert(t[j] == ks[j]); } else { assert(t[j + 1] == ks[j]); }
    }
    remove: the same with t = ks.remove(p), the condition `0 <= j < ks.len() && j != p`, and
    t[j - 1] in the else branch.
*/
