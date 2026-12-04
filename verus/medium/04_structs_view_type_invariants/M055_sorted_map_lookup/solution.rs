// M055 | Sorted-Vec map: lookup | 5-10 min | impl View, Map view via Map::new, to_set, choose, well_formed, Option result, unique_seq_to_set
// GOAL
//   SortedMap stores a finite map from u64 keys to u64 values in two Vecs: vals[i] is the value of
//   keys[i]. The given well_formed (Style W: a spec fn that every method requires) says that the two
//   Vecs have the same length and that the keys are strictly increasing (keys[i] < keys[j] whenever
//   i < j). For a SortedMap m, the view m@ (self@ inside the methods) is a vstd Map<u64, u64>
//   (a finite map) built by Map::new(D, f): its keys are the set D = keys@.to_set() of entries of
//   keys, and each key k maps to f(k) = vals[idx_of(keys@, k)], where idx_of(ks, k) = choose|i| …
//   is an index i with ks[i] == k (choose picks some such i and promises nothing else about it).
//   Implement get(k) by a linear scan that stops at the first key >= k: None when k is not a key
//   of m@ (!m@.contains_key(k)), Some(v) when it is, with v == m@[k]. Implement len(), the number
//   of keys of m@ (m@.len()).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · get
  Given (frozen, nothing to write): the struct, idx_of, well_formed and the view.
  1. A position i: usize starting at 0, and a while loop that moves past every key below k. Its
     condition tests the length first, then the key: i < len && keys[i] < k (R1). The loop needs
     `decreases keys.len() - i`.                                                              R1
  2. One invariant: every key scanned so far is below k, of the shape
     forall|j: int| 0 <= j < i ==> …. Nothing else: i <= len is not known after the loop
     without it, but the code after the loop tests i < len before it reads keys[i].           R1
  3. After the loop, test whether the scan stopped ON k: i < len && keys[i] == k. Then return
     Some(vals[i]). The verifier proves m@[k] == vals[i] by itself: keys[i] == k puts k in the
     set (R2), and choose's index holds k too, so strictness makes it i (R3).          R2, R3, W2
  4. Otherwise return None. Either the scan ran off the end, or it stopped at a key above k;
     then strictness puts every later key above k too, so no index holds k (R4).           R4, W1
  Checkpoints (measured on the solution). Without step 2's invariant: "postcondition not
  satisfied" on `r is None ==> !self@.contains_key(k)`, with ✘ on
  `!(old(self).view().dom().to_iset().contains(old(k)))` (the tree's spelling of contains_key).
  With the condition in the other order, keys[i] < k && i < len: "precondition not satisfied" on
  `self.keys[i]`. Returning Some whenever i < len (step 3 without `keys[i] == k`): "postcondition
  not satisfied" on the `r matches Some(v)` clause, with ✘ on the contains part. Without the
  decreases: "loop must have a decreases clause" (Verus stops before verifying).
*/
// BEGIN SPEC
struct SortedMap {
    keys: Vec<u64>,
    vals: Vec<u64>,
}

spec fn idx_of(ks: Seq<u64>, k: u64) -> int {
    choose|i: int| 0 <= i < ks.len() && ks[i] == k
}

impl SortedMap {
    spec fn well_formed(&self) -> bool {
        &&& self.keys.len() == self.vals.len()
        &&& forall|i: int, j: int| 0 <= i < j < self.keys.len() ==> self.keys[i] < self.keys[j]
    }
}

impl View for SortedMap {
    type V = Map<u64, u64>;

    closed spec fn view(&self) -> Map<u64, u64> {
        Map::new(self.keys@.to_set(), |k: u64| self.vals@[idx_of(self.keys@, k)])
    }
}

impl SortedMap {
    fn get(&self, k: u64) -> (r: Option<u64>)
        requires self.well_formed(),
        ensures
            r is None ==> !self@.contains_key(k),
            r matches Some(v) ==> self@.contains_key(k) && self@[k] == v,
// END SPEC
    {
        let mut i: usize = 0;
        while i < self.keys.len() && self.keys[i] < k
            invariant
                forall|j: int| 0 <= j < i ==> self.keys[j] < k,
            decreases self.keys.len() - i,
        {
            i = i + 1;
        }
        // WHY: no assert needed here. keys[i] == k makes i a witness for choose, and strictness
        // forces idx_of(keys@, k) == i, so the verifier sees self@[k] == vals[i] by itself.
        if i < self.keys.len() && self.keys[i] == k {
            Some(self.vals[i])
        } else {
            None
        }
    }

    /* SKELETON · len
      1. m@.len() is the size of m@'s key set, keys@.to_set(). A sequence without duplicates has
         exactly as many distinct entries as its length, but the verifier never compares set
         sizes by itself: call the library lemma for it on keys@ in a proof block (R5). Its
         requires, keys@.no_duplicates(), follows from strictness without help.              R5
      2. Return the Vec's own length.
      Checkpoint (measured on the solution). Without step 1: "postcondition not satisfied" on
      `n == self@.len()`.
    */
    // BEGIN SPEC
    fn len(&self) -> (n: usize)
        requires self.well_formed(),
        ensures n == self@.len(),
    // END SPEC
    {
        proof {
            self.keys@.unique_seq_to_set();
        }
        self.keys.len()
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. get is a scan for the first key >= k, as in R1; what the scan leaves behind (every earlier key
    is below k) is all the loop must remember. The Map, choose and strictness facts (R2, R3, R4)
    the verifier supplies after the loop. len needs one lemma call (R5).
H2. get: while i < self.keys.len() && self.keys[i] < k, with the invariant "keys[0..i) are all
    below k" and decreases self.keys.len() - i; then Some(self.vals[i]) if the scan stopped on k,
    None otherwise (W1 is why None is right, W2 why Some(vals[i]) is).
    len: proof { self.keys@.unique_seq_to_set(); } then self.keys.len().
H3. invariant forall|j: int| 0 <= j < i ==> self.keys[j] < k,
    after the loop: if i < self.keys.len() && self.keys[i] == k { Some(self.vals[i]) } else { None }
*/
