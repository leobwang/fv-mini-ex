// M084 | Separate-chaining hash table | 15-20 min | Vec<Vec<_>>, IndexMut push/set, home-bucket invariant, exists witness, frame forall, loop isolation
// GOAL
//   A Chain maps u64 keys to u64 values with separate chaining: buckets is a Vec of nb =
//   buckets.len() buckets, and each bucket is a Vec of (key, value) pairs. Key k's home bucket
//   is k % nb. The given well_formed says: nb > 0; every pair in bucket b has key % nb == b (it
//   sits in its home bucket); and no two pairs of one bucket share a key. has(k, v) says the pair
//   (k, v) sits in some bucket b at some position i (an exists over two indices). In insert,
//   old(self) / final(self) are the table at entry / at exit.
//   get(k) scans k's home bucket only. r is None must mean k is in NO bucket (no v has
//   has(k, v)); Some(v) must mean has(k, v). insert(k, v) overwrites k's pair in place (Vec::set)
//   if its home bucket holds one, else pushes (k, v) onto that bucket. Afterwards k has the one
//   value v, every other key keeps its pairs, nb is unchanged and the table is still well formed.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 combines R3–R5 with `set`: it is insert's overwrite case.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Chain {
    buckets: Vec<Vec<(u64, u64)>>,
}

impl Chain {
    spec fn well_formed(&self) -> bool {
        &&& self.buckets.len() > 0
        &&& forall|b: int, i: int| 0 <= b < self.buckets.len() && 0 <= i < self.buckets[b].len()
                ==> (#[trigger] self.buckets[b][i]).0 % (self.buckets.len() as u64) == b
        &&& forall|b: int, i: int, j: int| 0 <= b < self.buckets.len() && 0 <= i < j < self.buckets[b].len()
                ==> (#[trigger] self.buckets[b][i]).0 != (#[trigger] self.buckets[b][j]).0
    }

    spec fn has(&self, k: u64, v: u64) -> bool {
        exists|b: int, i: int| 0 <= b < self.buckets.len() && 0 <= i < self.buckets[b].len()
            && #[trigger] self.buckets[b][i] == (k, v)
    }
}
// END SPEC

impl Chain {
    /* SKELETON · get
      Given (frozen, nothing to write): the struct, well_formed and has.
      1. The home bucket's index: let b = (k % (self.buckets.len() as u64)) as usize;
         well_formed gives nb > 0, so the % is defined and b < nb with no help.
      2. A position i: usize from 0, and a while loop that walks bucket b past every pair whose
         key is not k. Test the length first: i < len && self.buckets[b][i].0 != k (M055).
         The loop needs `decreases self.buckets[b as int].len() - i`.
      3. Invariants. Inside the loop neither the `requires` nor b's value is known (R1):
           self.well_formed()                         restated from `requires`              R1
           b's value from step 1                      restated: it bounds buckets[b]        R1
           every pair of bucket b scanned so far has a key other than k                    R2
             (shape: forall|j: int| 0 <= j < i ==> …; the formula is yours)
      4. After the loop, if i < len the scan stopped ON k: return Some of that pair's value. The
         witness for has comes by itself: reading self.buckets[b][i] puts the term there (R4).
         Otherwise return None. That bucket b lacks k means no bucket has it: well_formed puts
         every pair with key k in bucket k % nb, which is b. The verifier does that by itself
         (R2), from the invariant of step 3.
      Checkpoints (measured on the solution). Without the scan invariant: "postcondition not
      satisfied" on `r is None ==> forall|v: u64| !self.has(k, v)`. Without either restated
      fact: "precondition not satisfied" on the loop condition (the index self.buckets[b]).
    */
    // BEGIN SPEC
    fn get(&self, k: u64) -> (r: Option<u64>)
        requires self.well_formed(),
        ensures
            r is None ==> forall|v: u64| !self.has(k, v),
            r matches Some(v) ==> self.has(k, v),
    // END SPEC
    {
        let b = (k % (self.buckets.len() as u64)) as usize;
        let mut i: usize = 0;
        while i < self.buckets[b].len() && self.buckets[b][i].0 != k
            invariant
                self.well_formed(),
                b == k % (self.buckets.len() as u64),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.buckets[b as int][j]).0 != k,
            decreases self.buckets[b as int].len() - i,
        {
            i = i + 1;
        }
        if i < self.buckets[b].len() {
            Some(self.buckets[b][i].1)
        } else {
            // WHY: k is not in bucket b, and well_formed puts every pair with key k in bucket b.
            None
        }
    }

    /* SKELETON · insert
      1. Find k in its home bucket as get does (steps 1-3 there): the same b, the same loop and
         get's three invariants (old(self) and self are equal before any write), plus one extra
         invariant that step 3 needs: derive it there.                                   R1, R2
      2. If i < len (k found at i): self.buckets[b].set(i, (k, v)) writes the pair in place.
         Else (k is in no bucket): self.buckets[b].push((k, v)) appends it.                   R3
      3. After the if/else, one pair of asserts serves both branches, because in each the new
         pair sits at position i of bucket b. After push that holds only if i is the old length:
         the loop exit gives !(i < len), and the extra invariant must give the other half. The
         iff in `ensures` needs both asserts and cannot find them alone:
           a. a witness for has(k, v): entry i of bucket b is (k, v)                           R4
           b. a frame for every other key: each OLD pair, except the one at (b, i), is still at
              its position in self. Shape: forall|c: int, j: int| (c, j) inside old(self)'s
              buckets && !(c == b && j == i) ==> self.buckets[c][j] == ….  After push the
              exclusion leaves out no old pair.                                          R5, W1
      4. Nothing more. well_formed afterwards comes by itself. The new pair sits in its home
         bucket. Its key is new to bucket b: after push, the scan invariant covers the whole old
         bucket; after set, every other pair of bucket b is an old one, and the old well_formed's
         distinct-keys clause says none of them shares key k with the old pair at i. The iff's
         other half (a pair of the new table was in the old one, or is (k, v)) comes by itself too.
      Checkpoints (measured on the solution). Without either assert: "postcondition not
      satisfied" on the iff clause `forall|k2: u64, v2: u64| … <==> …`; its ✘ tree marks
      `has(k2, v2)` on both sides. Without the extra invariant: "assertion failed" on the
      witness (✘ on both halves of the pair) and "postcondition not satisfied" on the same iff.
      Without the scan invariant: "postcondition not satisfied" on `final(self).well_formed()`
      (✘ on the distinct-keys clause) and on the same iff. Without either restated fact:
      "precondition not satisfied" on the loop condition, as in get.
    */
    // BEGIN SPEC
    fn insert(&mut self, k: u64, v: u64)
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).buckets.len() == old(self).buckets.len(),
            forall|k2: u64, v2: u64| #[trigger] final(self).has(k2, v2)
                <==> (if k2 == k { v2 == v } else { old(self).has(k2, v2) }),
    // END SPEC
    {
        let b = (k % (self.buckets.len() as u64)) as usize;
        let mut i: usize = 0;
        while i < self.buckets[b].len() && self.buckets[b][i].0 != k
            invariant
                self.well_formed(),
                i <= self.buckets[b as int].len(),
                b == k % (self.buckets.len() as u64),
                forall|j: int| 0 <= j < i ==> (#[trigger] self.buckets[b as int][j]).0 != k,
            decreases self.buckets[b as int].len() - i,
        {
            i = i + 1;
        }
        if i < self.buckets[b].len() {
            self.buckets[b].set(i, (k, v));
        } else {
            self.buckets[b].push((k, v));
        }
        // WHY: has(k, v) is an exists; a write leaves no term self.buckets[b][i] to try. After
        // push the new pair is at i only because the loop left i == the old length.
        assert(self.buckets[b as int][i as int] == (k, v));
        // WHY: each old pair's witness (c, j) needs the new term self.buckets[c][j]; (b, i) is
        // left out because set changed it (after push it is not an old position).
        assert(forall|c: int, j: int| 0 <= c < old(self).buckets.len()
            && 0 <= j < old(self).buckets[c].len() && !(c == b && j == i)
            ==> self.buckets[c][j] == old(self).buckets[c][j]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both methods scan k's home bucket only (R1, R2): get returns what it finds. insert writes once,
    by set or by push (R3), and after the if/else asserts a witness for the new pair (R4) and a
    frame for the old ones (R5, W1), both at the scan's position i.
H2. Loop: while i < self.buckets[b].len() && self.buckets[b][i].0 != k, with invariants
    self.well_formed(), b == k % (self.buckets.len() as u64), and "no pair of bucket b before i
    has key k". insert's loop also keeps i within the bucket (i <= its length), so that after push
    the new pair is at i. After the if/else: assert entry (b, i) is (k, v), and a frame over
    old(self)'s pairs that leaves out (b, i), as in W1.
H3. invariant forall|j: int| 0 <= j < i ==> (#[trigger] self.buckets[b as int][j]).0 != k,
    in insert also  i <= self.buckets[b as int].len(),
    after the if/else:
        assert(self.buckets[b as int][i as int] == (k, v));
        assert(forall|c: int, j: int| 0 <= c < old(self).buckets.len()
            && 0 <= j < old(self).buckets[c].len() && !(c == b && j == i)
            ==> self.buckets[c][j] == old(self).buckets[c][j]);
*/
