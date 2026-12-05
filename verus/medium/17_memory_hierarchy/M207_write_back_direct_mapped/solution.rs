// M207 | Write-back direct-mapped cache refines memory | 15-20 min | struct with view and well_formed, &mut self refinement ensures, loop_isolation(false), view and well_formed kept as loop invariants, progress invariant with #[trigger], u64-to-usize casts [R36]
// GOAL
//   A memory mem of 1024 u64 words (word addresses a < 1024) sits behind a direct-mapped,
//   write-back, write-allocate cache of 16 lines of 8 words. The address fields are
//   line_of(a) = a / 8 (the 8-word line holding a), off_of(a) = a % 8 (the word within that line),
//   set_of(a) = line_of(a) % 16 (the cache line it maps to) and tag_of(a) = line_of(a) / 16
//   (always < 8), so a == tag_of(a) * 128 + set_of(a) * 8 + off_of(a). Cache line s (s < 16) is
//   valid[s], dirty[s] (written since it was loaded), tags[s] and the 8 words
//   data[s * 8 .. s * 8 + 8]: data word i is a copy of address tags[i / 8] * 128 + i.
//   a hits when valid[set_of(a)] and tags[set_of(a)] == tag_of(a). view() is the memory the CPU
//   sees: data[set_of(a) * 8 + off_of(a)] on a hit, else mem[a]. well_formed() (given): the
//   lengths, every tag < 8, and a valid line that is not dirty holds exactly the words it copies.
//   Implement these four, each keeping well_formed and refining memory (stated on view):
//     write_back(s)  copy a valid dirty line back to mem and mark it clean; view unchanged
//     fill(a)        make a hit: write back the line in a's set, then load a's line; view unchanged
//     read(a)        allocate a's line and return view[a]; view unchanged
//     write(a, v)    allocate a's line, write v into it, mark it dirty; view becomes view.update(a, v)
//   write_back and fill come with #[verifier::loop_isolation(false)] above them (entry R2).
//
// GUIDE
//   Entries R1–R7 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn line_of(a: int) -> int {
    a / 8
}

pub open spec fn off_of(a: int) -> int {
    a % 8
}

pub open spec fn set_of(a: int) -> int {
    line_of(a) % 16
}

pub open spec fn tag_of(a: int) -> int {
    line_of(a) / 16
}

pub struct Cache {
    pub valid: Vec<bool>,
    pub dirty: Vec<bool>,
    pub tags: Vec<u64>,
    pub data: Vec<u64>,
    pub mem: Vec<u64>,
}

impl Cache {
    pub open spec fn hit(&self, a: int) -> bool {
        self.valid[set_of(a)] && self.tags[set_of(a)] == tag_of(a)
    }

    pub open spec fn view(&self) -> Seq<u64> {
        Seq::new(1024, |a: int| if self.hit(a) { self.data[set_of(a) * 8 + off_of(a)] } else { self.mem[a] })
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& self.valid.len() == 16
        &&& self.dirty.len() == 16
        &&& self.tags.len() == 16
        &&& self.data.len() == 128
        &&& self.mem.len() == 1024
        &&& forall|s: int| 0 <= s < 16 ==> self.tags[s] < 8
        &&& forall|i: int| 0 <= i < 128 && self.valid[i / 8] && !self.dirty[i / 8] ==>
                #[trigger] self.data[i] == self.mem[self.tags[i / 8] * 128 + i]
    }
}
// END SPEC

impl Cache {
    /* SKELETON · write_back
      Only a valid dirty line has anything to copy (test both); otherwise change nothing.
      1. The line's first address base = tags[s] * 128 + s * 8, as a usize. well_formed gives
         tags[s] < 8, so `self.tags[s] as usize` is exact and the sum stays below 1024.      R1
      2. for k in 0..8, copying data[s * 8 + k] to mem[base + k]. With the attribute above the
         fn, the requires and the fields the loop does not write stay known inside it (R2).
         Three invariants:
           self.view() == old(self).view()  the line is valid with its tag, so the view       R3
                                            reads data there, never the mem words you write
           self.well_formed()               true at every pass: the line is still dirty, so   R4
                                            the clean-line clause says nothing about it
           the words copied so far match:   forall j with s * 8 <= j < s * 8 + k,             R5
                                            data[j] == mem[tags[s] * 128 + j]
      3. After the loop, mark the line clean. The clean-line clause for line s is the
         progress invariant at k = 8.                                                       W1
      Checkpoints. Without the view invariant: "postcondition not satisfied" on
      final(self).view() == old(self).view(). Without the progress invariant: "postcondition
      not satisfied" on final(self).well_formed(), ✘ on its clean-line clause. Without the
      well_formed invariant: that postcondition again, and "precondition not satisfied" at the
      mem write. Without step 3: "postcondition not satisfied" on the second ensures clause.
      Without the attribute: "precondition not satisfied" and "possible arithmetic
      underflow/overflow" at the data read in the loop.
    */
    #[verifier::loop_isolation(false)]
// BEGIN SPEC
    fn write_back(&mut self, s: usize)
        requires
            old(self).well_formed(),
            s < 16,
        ensures
            final(self).well_formed(),
            !final(self).dirty[s as int] || !final(self).valid[s as int],
            final(self).valid == old(self).valid,
            final(self).tags == old(self).tags,
            final(self).data == old(self).data,
            final(self).view() == old(self).view(),
// END SPEC
    {
        if self.valid[s] && self.dirty[s] {
            let base = (self.tags[s] as usize) * 128 + s * 8;
            for k in 0..8
                invariant
                    // WHY: the line stays dirty until the loop ends, so the clean-line
                    // clause excuses it and well_formed holds after every pass.
                    self.well_formed(),
                    self.view() == old(self).view(),
                    forall|j: int| s * 8 <= j < s * 8 + k ==> #[trigger] self.data[j] == self.mem[self.tags[s as int] * 128 + j],
            {
                let d = self.data[s * 8 + k];
                self.mem.set(base + k, d);
            }
            self.dirty.set(s, false);
        }
    }

    /* SKELETON · fill
      1. s = set_of(a) as ((a / 8) % 16) as usize, and t = tag_of(a) as a / 128. Both values
         are small (a < 1024), so the casts are exact.                                      R1
      2. If a already hits (valid[s] && tags[s] == t), change nothing. Otherwise:
      3. self.write_back(s). Afterwards you know only its ensures: line s is clean or
         invalid; valid, tags and data are unchanged; so is the view.                       R6
      4. Invalidate line s. The view does not change, because a clean line equals mem.
         The order of steps 3 and 4 matters: a dirty line's words exist nowhere else.       R7
      5. for k in 0..8, copying mem[t * 128 + s * 8 + k] to data[s * 8 + k]. The same three
         invariants as in write_back, now true because line s is invalid:
         self.view() == old(self).view(), self.well_formed(), and the words loaded so far match:
         forall j with s * 8 <= j < s * 8 + k, data[j] == mem[t * 128 + j].            R3 R4 R5
      6. After the loop, set tags[s] = t, dirty[s] = false and valid[s] = true.
      Checkpoints. Without step 3, or with step 4 before it: "invariant not satisfied before
      loop" on the view invariant. With step 4 after the loop instead of before it: "invariant
      not satisfied at end of loop body" on the well_formed and view invariants. Without the
      progress invariant: "postcondition not satisfied" on final(self).well_formed() and on
      the view clause. Without the view invariant: "postcondition not satisfied" on
      final(self).view() == old(self).view(). Without the well_formed invariant: "postcondition
      not satisfied" on final(self).well_formed(), and "precondition not satisfied" at the data
      write. Without the attribute: "precondition not satisfied" and "possible arithmetic
      underflow/overflow" at the mem read in the loop.
    */
    #[verifier::loop_isolation(false)]
// BEGIN SPEC
    fn fill(&mut self, a: u64)
        requires
            old(self).well_formed(),
            a < 1024,
        ensures
            final(self).well_formed(),
            final(self).hit(a as int),
            final(self).view() == old(self).view(),
// END SPEC
    {
        let s = ((a / 8) % 16) as usize;
        let t = a / 128;
        if !(self.valid[s] && self.tags[s] == t) {
            self.write_back(s);
            // WHY: invalidate only after the write-back: a dirty line's words exist nowhere else.
            self.valid.set(s, false);
            let base = (t as usize) * 128 + s * 8;
            for k in 0..8
                invariant
                    self.well_formed(),
                    self.view() == old(self).view(),
                    forall|j: int| s * 8 <= j < s * 8 + k ==> #[trigger] self.data[j] == self.mem[t * 128 + j],
            {
                let w = self.mem[base + k];
                self.data.set(s * 8 + k, w);
            }
            self.tags.set(s, t);
            self.dirty.set(s, false);
            self.valid.set(s, true);
        }
    }

    /* SKELETON · read
      1. self.fill(a): afterwards a hits, and the view is still the old one.                R6
      2. Return data[s * 8 + off], with s as in fill and off = (a % 8) as usize.            R1
      Checkpoints. Without step 1: "postcondition not satisfied" on final(self).hit(a as int)
      and on r == old(self).view()[a as int].
    */
// BEGIN SPEC
    fn read(&mut self, a: u64) -> (r: u64)
        requires
            old(self).well_formed(),
            a < 1024,
        ensures
            final(self).well_formed(),
            final(self).hit(a as int),
            r == old(self).view()[a as int],
            final(self).view() == old(self).view(),
// END SPEC
    {
        self.fill(a);
        let s = ((a / 8) % 16) as usize;
        self.data[s * 8 + (a % 8) as usize]
    }

    /* SKELETON · write
      1. self.fill(a).                                                                      R6
      2. Write v into data[s * 8 + off] and mark line s dirty. A dirty line is excused from
         the clean-line clause, so well_formed survives the write (as `changed` in W1).     R1
      Checkpoints. Without marking the line dirty: "postcondition not satisfied" on
      final(self).well_formed() and on final(self).dirty[set_of(a as int)]. Without step 1:
      "postcondition not satisfied" on final(self).hit(a as int) and on the view clause.
    */
// BEGIN SPEC
    fn write(&mut self, a: u64, v: u64)
        requires
            old(self).well_formed(),
            a < 1024,
        ensures
            final(self).well_formed(),
            final(self).hit(a as int),
            final(self).dirty[set_of(a as int)],
            final(self).view() == old(self).view().update(a as int, v),
// END SPEC
    {
        self.fill(a);
        let s = ((a / 8) % 16) as usize;
        self.data.set(s * 8 + (a % 8) as usize, v);
        self.dirty.set(s, true);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. write_back and fill are each one loop over the 8 words of a line. The loop's invariant is
    the refinement itself: well_formed and "view unchanged" hold after every pass (R3, R4), plus
    how far the copy has got (R5). read and write are fill plus one Vec access (R6).
H2. The invariants hold mid-copy only because the line is excused: dirty while write_back
    copies it out, invalid while fill copies it in. So fill calls write_back first, then clears
    valid[s], then loads (R7). With loop_isolation(false) (R2), nothing else needs restating.
H3. write_back, inside if self.valid[s] && self.dirty[s]:
      let base = (self.tags[s] as usize) * 128 + s * 8;
      for k in 0..8
          invariant
              self.well_formed(),
              self.view() == old(self).view(),
              forall|j: int| s * 8 <= j < s * 8 + k ==> #[trigger] self.data[j] == self.mem[self.tags[s as int] * 128 + j],
      { let d = self.data[s * 8 + k]; self.mem.set(base + k, d); }
      self.dirty.set(s, false);
    fill: the same loop with self.mem[t * 128 + j] in the progress clause, after
      self.write_back(s); self.valid.set(s, false);
*/
