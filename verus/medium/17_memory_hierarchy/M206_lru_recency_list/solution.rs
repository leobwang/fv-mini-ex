// M206 | LRU recency list in a Vec | 15-20 min | struct well_formed, &mut self and final(self), search loop, in-place shift loop with old(v), Vec::set, Seq::remove, no_duplicates
// GOAL
//   One cache set with cap ways (cap = 4 for a 4-way set) keeps the keys it holds (line numbers,
//   u64) in recency order in a Vec: keys[0] is the most recently used key (MRU) and the last entry
//   the least recently used one (LRU). well_formed: the keys are distinct (no_duplicates), there
//   are at most cap of them, and cap >= 1. view() is the list keys@. Notation: seq![k] + s is k
//   followed by s, s.remove(i) is s without its entry i, s.drop_last() is s without its last entry.
//   access(k) updates the list s (the view before the call) and returns the evicted key, if any:
//     hit, k == keys[i]          k moves to the front: seq![k] + s.remove(i); returns None
//     miss, fewer than cap keys  k goes in front: seq![k] + s; returns None
//     miss, cap keys (full)      the LRU key s.last() is evicted and returned (Some), and k goes
//                                in front: seq![k] + s.drop_last()
//   Implement find (a search loop), move_to_front (an in-place shift loop with Vec::set) and
//   access, which uses both. The BANNED Vec methods would do the shift in one call.
// BANNED: insert, append, split_off, extend_from_slice
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Lru {
    pub keys: Vec<u64>,
    pub cap: usize,
}

impl Lru {
    pub open spec fn well_formed(&self) -> bool {
        &&& self.keys@.no_duplicates()
        &&& self.keys.len() <= self.cap
        &&& self.cap >= 1
    }

    pub open spec fn view(&self) -> Seq<u64> {
        self.keys@
    }
}
// END SPEC

impl Lru {
    /* SKELETON · find
      1. An index i: usize from 0 and a loop while i < self.keys.len(), with a decreases
         measure that falls on every pass.                                                    R1
      2. One invariant, in words: k is not among the keys scanned so far (the indices below
         i). It is a forall over those indices.                                               R1
      3. Body: when the key at i is k, return Some(i) right there (that return proves the
         Some arm); otherwise step to the next index.                                         R1
      4. After the loop, None. The None arm, !contains(k), follows from the invariant and
         the exit condition i >= len: nothing more to add.                                    R1
      Checkpoints. Without the invariant: "postcondition not satisfied" on the match r { … }
      clause, with ✘ on the None arm.
    */
// BEGIN SPEC
    fn find(&self, k: u64) -> (r: Option<usize>)
        ensures
            match r {
                Some(i) => i < self.view().len() && self.view()[i as int] == k,
                None => !self.view().contains(k),
            },
// END SPEC
    {
        let mut i: usize = 0;
        while i < self.keys.len()
            invariant
                forall|j: int| 0 <= j < i ==> self.keys[j] != k,
            decreases self.keys.len() - i,
        {
            if self.keys[i] == k {
                return Some(i);
            }
            i = i + 1;
        }
        None
    }
}

/* SKELETON · move_to_front
  The entries 0..p-1 move up one place (overwriting v[p]), then k goes into v[0]. Move them from
  the top down, so each value is read before it is overwritten.
  1. An index j from p, and a loop while j > 0 with decreases j.                             R5
  2. Body: copy v[j - 1] into v[j] with v.set, then j = j - 1.                               R2
  3. Invariants, writing old(v) for v at the start of the function:
       j <= p < v.len()                              the indices stay in range                R5
       v.len() == old(v).len()                       set keeps the length; restate it         R2
       0 <= t <= j:      v[t] == old(v)[t]           not yet touched                          R3
       j < t <= p:       v[t] == old(v)'s entry one place lower    already moved up            R4
       p < t < v.len():  v[t] == old(v)[t]           never touched                            R3
     (each as forall|t: int| range ==> equation). W1 is the mirror image: a shift down,
     bottom up, with the same three ranges.                                                  W1
  4. After the loop, v.set(0, k). The ensures, an == between two Seqs, is checked entry by entry
     against the three ranges at j == 0: nothing more to add.                                 R4
  Checkpoints. Without the "already moved", the "never touched" or the length invariant:
  "postcondition not satisfied" (at the end of the function body). Without the "not yet
  touched" one: "invariant not satisfied at end of loop body" on the "already moved" one.
  Without j <= p < v.len(): "precondition not satisfied" at v[j - 1] and at v.set(j, x).
  Without the final v.set(0, k): "postcondition not satisfied".
*/
// BEGIN SPEC
fn move_to_front(v: &mut Vec<u64>, p: usize, k: u64)
    requires
        p < old(v).len(),
    ensures
        final(v)@ == seq![k] + old(v)@.remove(p as int),
// END SPEC
{
    let mut j = p;
    while j > 0
        invariant
            j <= p < v.len(),
            v.len() == old(v).len(),
            forall|t: int| 0 <= t <= j ==> v[t] == old(v)[t],
            forall|t: int| j < t <= p ==> v[t] == old(v)[t - 1],
            forall|t: int| p < t < v.len() ==> v[t] == old(v)[t],
        decreases j,
    {
        let x = v[j - 1];
        v.set(j, x);
        j = j - 1;
    }
    v.set(0, k);
}

impl Lru {
    /* SKELETON · access
      1. match self.find(k). In the Some(i) arm, i < len and keys[i] == k are known.          R7
      2. Hit, Some(i): move_to_front(&mut self.keys, i, k); return None. W2 is this call's
         shape on a run queue.                                                             R6 W2
      3. Miss, None, and self.keys.len() < self.cap: push k (a spare slot at the end), then
         move_to_front at the last index, which drops that spare copy: the list becomes
         seq![k] + the old list. Return None.                                            R6 R7
      4. Miss, None, full: with n = self.keys.len() - 1 (no underflow: len == cap >= 1), read
         the LRU key self.keys[n] into a local BEFORE the move, then move_to_front at n, which
         drops it. Return Some(that local).                                                  R6
      5. Nothing else: final(self).cap is unchanged (only keys was lent out), and
         well_formed's no_duplicates and the three == between Seqs are checked entry by entry
         from move_to_front's ensures and find's None fact.                                 R6 R7
      Checkpoints (try them on a copy with tools/check-file <copy>). Reading self.keys[n] after
      the move: "postcondition not satisfied" on the full-miss clause (✘ on ev == Some(…)).
      Without the push in step 3: "postcondition not satisfied" on the miss-with-space clause,
      and "possible arithmetic underflow/overflow" on self.keys.len() - 1.
    */
// BEGIN SPEC
    fn access(&mut self, k: u64) -> (ev: Option<u64>)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).cap == old(self).cap,
            forall|i: int| 0 <= i < old(self).view().len() && #[trigger] old(self).view()[i] == k ==>
                ev is None && final(self).view() == seq![k] + old(self).view().remove(i),
            !old(self).view().contains(k) && old(self).view().len() < old(self).cap ==>
                ev is None && final(self).view() == seq![k] + old(self).view(),
            !old(self).view().contains(k) && old(self).view().len() == old(self).cap ==>
                ev == Some(old(self).view().last())
                && final(self).view() == seq![k] + old(self).view().drop_last(),
// END SPEC
    {
        match self.find(k) {
            Some(i) => {
                move_to_front(&mut self.keys, i, k);
                None
            },
            None => {
                if self.keys.len() < self.cap {
                    // WHY: a spare slot at the end; move_to_front at the last index drops it.
                    self.keys.push(k);
                    let n = self.keys.len() - 1;
                    move_to_front(&mut self.keys, n, k);
                    None
                } else {
                    let n = self.keys.len() - 1;
                    // WHY: read the LRU key before move_to_front overwrites it.
                    let lru = self.keys[n];
                    move_to_front(&mut self.keys, n, k);
                    Some(lru)
                }
            },
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. find is a search loop whose invariant says "not found so far" (R1). move_to_front shifts a
    block up one place with Vec::set, from the top down (R2, R5); its invariant splits v into
    three ranges and compares each with old(v) (R3, R4). access is one match plus an if (R6, R7).
H2. move_to_front's ranges, at loop index j: [0, j] untouched, (j, p] holds old(v)[t - 1],
    (p, len) untouched; plus the length and j <= p < v.len(). access uses move_to_front for all
    three cases: at i for a hit, at the last index after a push for a miss with space, and at the
    last index for a full miss (the dropped entry is the evicted key, read beforehand).
H3. find: invariant forall|j: int| 0 <= j < i ==> self.keys[j] != k,
        decreases self.keys.len() - i;   body: if self.keys[i] == k { return Some(i); } i = i + 1;
    move_to_front: invariant j <= p < v.len(), v.len() == old(v).len(),
        forall|t: int| 0 <= t <= j ==> v[t] == old(v)[t],
        forall|t: int| j < t <= p ==> v[t] == old(v)[t - 1],
        forall|t: int| p < t < v.len() ==> v[t] == old(v)[t],
    body: let x = v[j - 1]; v.set(j, x); j = j - 1;   after the loop: v.set(0, k);
    access, miss with space: self.keys.push(k); let n = self.keys.len() - 1;
        move_to_front(&mut self.keys, n, k); None
*/
