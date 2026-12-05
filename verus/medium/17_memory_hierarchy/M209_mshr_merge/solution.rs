// M209 | MSHR file merges misses | 15-20 min | Map view of parallel Vecs, no_duplicates and choose, to_set witnesses, assert forall, Vec::push, Vec::remove index shifting, enum result, &mut self
// GOAL
//   A non-blocking cache keeps a miss-status holding register (MSHR) file: one entry per cache
//   line whose miss is outstanding at memory. A second miss to a line already outstanding merges
//   into its entry instead of sending another request; the fill from memory answers every merged
//   request at once. Lines are u64 line numbers (byte address / 64): no bit fields here. Frozen
//   geometry: at most 8 entries, at most 16 merged requests per entry.
//   MshrFile keeps the entries in two parallel Vecs: counts[i] requests wait on line lines[i].
//   well_formed: equal lengths, at most 8 entries, no line twice (lines@.no_duplicates()), and
//   1 <= counts[i] <= 16. The view is a vstd Map<u64, nat> (a finite map) built by Map::new(D, f):
//   its key set D = lines@.to_set() is the set of entries of lines, and each line l maps to
//   f(l) = counts[idx_of(lines@, l)], where idx_of(ls, l) is an index i with ls[i] == l picked
//   by choose. mp.contains_key(k) says k is a key of mp, mp[k] is its value, mp.insert(k, v) is
//   mp with k mapped to v, and mp.remove(k) is mp without k. old(self)/final(self) are self on
//   entry/on return; `r is Merged` tests the result's variant.
//   1. find(line): the index of line in lines, or lines.len() when line is not outstanding.
//   2. miss(line): Merged when line is outstanding with fewer than 16 requests (its count goes up
//      by one); Allocated when it is not outstanding and fewer than 8 entries exist (a new entry
//      with count 1); Stall otherwise, with the view unchanged (a full entry stalls even when
//      slots are free).
//   3. fill(line), for an outstanding line: return its count and drop its entry from the view.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum MissResult {
    Merged,
    Allocated,
    Stall,
}

pub struct MshrFile {
    pub lines: Vec<u64>,
    pub counts: Vec<u32>,
}

pub open spec fn idx_of(ls: Seq<u64>, l: u64) -> int {
    choose|i: int| 0 <= i < ls.len() && ls[i] == l
}
// END SPEC

impl MshrFile {
    // BEGIN SPEC
    pub open spec fn well_formed(&self) -> bool {
        &&& self.lines.len() == self.counts.len()
        &&& self.lines.len() <= 8
        &&& self.lines@.no_duplicates()
        &&& forall|i: int| 0 <= i < self.counts.len() ==> 1 <= #[trigger] self.counts[i] <= 16
    }

    pub open spec fn view(&self) -> Map<u64, nat> {
        Map::new(self.lines@.to_set(), |l: u64| self.counts@[idx_of(self.lines@, l)] as nat)
    }
    // END SPEC

    /* SKELETON · find
      Given (frozen, nothing to write): MissResult, MshrFile, idx_of, well_formed and the view.
      1. A position i: usize from 0 and a loop `while i < self.lines.len()` with
         `decreases self.lines.len() - i`. In the body, `return i;` at once when
         self.lines[i] == line; otherwise i = i + 1.                                          R1
      2. Two invariants: i <= self.lines.len() (the exit then gives i == len), and "no line
         before i is line", of the shape forall|j: int| 0 <= j < i ==> ….                     R1
      3. After the loop return i. That line is then not a key of the view needs no extra step:
         a key of lines@.to_set() needs an index holding it, and none does (R1's probe).      R1
      Checkpoints. Without the "no line before i" invariant: "postcondition not satisfied" on
      `p == self.lines.len() ==> !self.view().contains_key(line)`. Without
      i <= self.lines.len(): "postcondition not satisfied" on `p <= self.lines.len()`.
      Try them on a copy: tools/check-file <copy>.rs.
    */
    // BEGIN SPEC
    fn find(&self, line: u64) -> (p: usize)
        requires
            self.well_formed(),
        ensures
            p <= self.lines.len(),
            p < self.lines.len() ==> self.lines[p as int] == line,
            p == self.lines.len() ==> !self.view().contains_key(line),
    // END SPEC
    {
        let mut i: usize = 0;
        while i < self.lines.len()
            invariant
                i <= self.lines.len(),
                // WHY: after the loop this says no index holds line, so line is not in lines@.to_set().
                forall|j: int| 0 <= j < i ==> self.lines[j] != line,
            decreases self.lines.len() - i,
        {
            if self.lines[i] == line {
                return i;
            }
            i = i + 1;
        }
        i
    }

    /* SKELETON · miss
      1. let p = self.find(line); then three cases: p < self.lines.len() (outstanding), else
         self.lines.len() < 8 (a free slot), else Stall.
      2. Outstanding, with c = self.counts[p] below 16: self.counts.set(p, c + 1) and return
         Merged. No proof: c + 1 cannot overflow (well_formed bounds c by 16), the keys did not
         change, and distinctness makes idx_of(lines@, line) equal p (R2). With c == 16: Stall. R2
      3. Free slot: take a snapshot `let ghost ks = self.lines@;`, then push line onto lines
         and 1 onto counts. The new key set is ks.to_set().insert(line), in two parts:
           line is a key: one witness assert naming its index, ks.len()                       R3
           every old key ks[j] is still a key: an assert forall over the index j with ks[j]
           as the trigger, and one witness inside (ks[j] did not move)                        R4, W1
         Return Allocated. The values need nothing again (R2).
      4. Otherwise return Stall: nothing changed.
      Checkpoints. Without the witness for line: "postcondition not satisfied" on
      `r is Allocated ==> final(self).view() == old(self).view().insert(line, 1)`. Without the
      witness inside the assert forall: "assertion failed" on the assert forall. Without the
      counts.set: "postcondition not satisfied" on the `r is Merged ==>` view clause.
    */
    // BEGIN SPEC
    fn miss(&mut self, line: u64) -> (r: MissResult)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            r is Merged <==> old(self).view().contains_key(line) && old(self).view()[line] < 16,
            r is Allocated <==> !old(self).view().contains_key(line) && old(self).lines.len() < 8,
            r is Merged ==> final(self).view() == old(self).view().insert(line, (old(self).view()[line] + 1) as nat),
            r is Allocated ==> final(self).view() == old(self).view().insert(line, 1),
            r is Stall ==> final(self).view() == old(self).view(),
    // END SPEC
    {
        let p = self.find(line);
        if p < self.lines.len() {
            let c = self.counts[p];
            if c < 16 {
                self.counts.set(p, c + 1);
                MissResult::Merged
            } else {
                MissResult::Stall
            }
        } else if self.lines.len() < 8 {
            let ghost ks = self.lines@;
            self.lines.push(line);
            self.counts.push(1);
            // WHY: to_set membership needs an index term; nobody wrote self.lines[ks.len()].
            assert(self.lines[ks.len() as int] == line);
            assert forall|j: int| 0 <= j < ks.len() implies self.lines@.to_set().contains(#[trigger] ks[j]) by {
                assert(self.lines[j] == ks[j]);
            }
            MissResult::Allocated
        } else {
            MissResult::Stall
        }
    }

    /* SKELETON · fill
      1. let p = self.find(line); p < self.lines.len() follows from find's last ensures and the
         requires (line is a key).
      2. Snapshot `let ghost ks = self.lines@;`, then remove index p from lines, and from
         counts keeping the count it returns: let n = self.counts.remove(p);                  R5
      3. Every old key except line is still a key: an assert forall over j with j != p in its
         condition; split at p: j < p stayed at j, j > p moved down to j - 1; one witness
         assert per branch.                                                                   R5, W2
      4. Return n. n == old(self).view()[line] needs nothing: distinctness makes
         idx_of(ks, line) equal p (R2).                                                       R2
      Checkpoints. Without the j > p witness: "assertion failed" on the assert forall. Without
      the whole assert forall: "postcondition not satisfied" on
      `final(self).view() == old(self).view().remove(line)`.
    */
    // BEGIN SPEC
    fn fill(&mut self, line: u64) -> (n: u32)
        requires
            old(self).well_formed(),
            old(self).view().contains_key(line),
        ensures
            final(self).well_formed(),
            n == old(self).view()[line],
            final(self).view() == old(self).view().remove(line),
    // END SPEC
    {
        let p = self.find(line);
        let ghost ks = self.lines@;
        self.lines.remove(p);
        let n = self.counts.remove(p);
        // WHY: the entries after p moved down by one; the witness names the new index of ks[j].
        assert forall|j: int| 0 <= j < ks.len() && j != p implies self.lines@.to_set().contains(#[trigger] ks[j]) by {
            if j < p {
                assert(self.lines[j] == ks[j]);
            } else {
                assert(self.lines[j - 1] == ks[j]);
            }
        }
        n
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. find is a linear scan with an early return (R1). In miss only the Allocated case needs a
    proof, and in fill only the remove does: Merged, Stall and every value come by themselves
    (R2). Both proofs are about the key set self.lines@.to_set().
H2. Snapshot ks = self.lines@ before you change lines. After the push: a witness for line at
    index ks.len() (R3), and an assert forall that every ks[j] is still in self.lines@.to_set(),
    with the witness self.lines[j] == ks[j] (R4, W1). After the remove: the same assert forall
    with j != p in its condition, split at p (R5, W2).
H3. find (loop invariants):
      invariant
          i <= self.lines.len(),
          forall|j: int| 0 <= j < i ==> self.lines[j] != line,
    miss (free slot, after the push):
      assert(self.lines[ks.len() as int] == line);
      assert forall|j: int| 0 <= j < ks.len() implies self.lines@.to_set().contains(#[trigger] ks[j]) by {
          assert(self.lines[j] == ks[j]);
      }
    fill (after both removes):
      assert forall|j: int| 0 <= j < ks.len() && j != p implies
              self.lines@.to_set().contains(#[trigger] ks[j]) by {
          if j < p { assert(self.lines[j] == ks[j]); } else { assert(self.lines[j - 1] == ks[j]); }
      }
*/
