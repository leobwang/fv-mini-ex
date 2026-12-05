// H116 | Two-way write-back cache with flush | 1-2 h | learner-written well_formed, distinct-tags invariant, LRU victim choice, &mut self refinement ensures, Seq frames with =~=, assert forall after Vec::set, flush loop with prefix and frame invariants, milestones
// GOAL
//   A memory mem of 256 u64 words (word addresses a < 256) sits behind a 2-way set-associative,
//   write-back, write-allocate cache of 8 sets of one-word lines. set_of(a) = a % 8 is the set
//   a maps to and tag_of(a) = a / 8 (always < 32) tells apart the 32 addresses of a set, so
//   a == tag_of(a) * 8 + set_of(a). Way w (w < 2) of set s is slot slot(s, w) = 2 * s + w of
//   the 16-entry Vecs valid, dirty (written since it was loaded), tags and data. The line in
//   slot i is a copy of the word at its home address home(i) = tags[i] * 8 + i / 2 (given
//   below the spec). lru (8 entries) names each set's least recently used way: victim(s) is 1
//   when lru[s], else 0. hits(a, w): way w of a's set is valid and holds a's tag. view() is
//   the memory the CPU sees: way 0's data if way 0 hits, else way 1's data if way 1 hits, else
//   mem[a]. There are no bit fields: the geometry is / and % by the literals 8 and 2.
//   missed(a): neither way hits a. way(a): the way that hits a, or victim(set_of(a)) on a miss.
//   You write well_formed() (a hole outside the spec): new must establish it and every
//   operation keeps it. Implement these four, each refining memory (stated on view):
//     new(mem)     an empty cache (no line valid) whose mem is the given mem; view == mem
//     read(a)      return view[a]; view unchanged; line j (below) keeps its dirty bit on a
//                  hit and is clean on a miss
//     write(a, v)  view becomes view[a := v]; line j is dirty
//     flush_all()  copy every dirty line back: mem == old view, no line dirty, view, lines and
//                  LRU bits unchanged
//   read and write also ensure placed(old, a). With s = set_of(a), w = old way(a) and
//   j = slot(s, w): a now hits in way w; lru[s] names the other way; every other slot and
//   every other LRU bit is unchanged; and mem is written back, not through: it changes only
//   on a miss whose victim line j was valid and dirty, and then only by storing the old
//   data[j] at that line's address tags[j] * 8 + s. A write that hits leaves mem alone.
//
// GUIDE
//   Entries R1–R6, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   well_formed and each function below have a SKELETON: the order in which those entries are
//   used. The work is in well_formed and in the three milestones at the end of the file.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub open spec fn set_of(a: int) -> int {
    a % 8
}

pub open spec fn tag_of(a: int) -> int {
    a / 8
}

pub open spec fn slot(s: int, w: int) -> int {
    2 * s + w
}

pub struct Cache {
    pub valid: Vec<bool>,
    pub dirty: Vec<bool>,
    pub tags: Vec<u64>,
    pub data: Vec<u64>,
    pub lru: Vec<bool>,
    pub mem: Vec<u64>,
}

impl Cache {
    pub open spec fn hits(&self, a: int, w: int) -> bool {
        self.valid[slot(set_of(a), w)] && self.tags[slot(set_of(a), w)] == tag_of(a)
    }

    pub open spec fn view(&self) -> Seq<u64> {
        Seq::new(256, |a: int|
            if self.hits(a, 0) {
                self.data[slot(set_of(a), 0)]
            } else if self.hits(a, 1) {
                self.data[slot(set_of(a), 1)]
            } else {
                self.mem[a]
            })
    }

    pub open spec fn victim(&self, s: int) -> int {
        if self.lru[s] { 1 } else { 0 }
    }

    pub open spec fn missed(&self, a: int) -> bool {
        !self.hits(a, 0) && !self.hits(a, 1)
    }

    pub open spec fn way(&self, a: int) -> int {
        if self.hits(a, 0) { 0 } else if self.hits(a, 1) { 1 } else { self.victim(set_of(a)) }
    }

    pub open spec fn placed(&self, prev: &Cache, a: int) -> bool {
        let s = set_of(a);
        let w = prev.way(a);
        let j = slot(s, w);
        &&& self.hits(a, w)
        &&& self.victim(s) == 1 - w
        &&& self.valid@ == prev.valid@.update(j, self.valid@[j])
        &&& self.dirty@ == prev.dirty@.update(j, self.dirty@[j])
        &&& self.tags@ == prev.tags@.update(j, self.tags@[j])
        &&& self.data@ == prev.data@.update(j, self.data@[j])
        &&& self.lru@ == prev.lru@.update(s, self.lru@[s])
        &&& self.mem@ == (if prev.missed(a) && prev.valid[j] && prev.dirty[j] {
                prev.mem@.update(prev.tags[j] * 8 + s, prev.data[j])
            } else {
                prev.mem@
            })
    }
}
// END SPEC

impl Cache {
    /// The address whose word the line in slot i copies (given; change or delete).
    pub open spec fn home(&self, i: int) -> int {
        self.tags[i] * 8 + i / 2
    }

    /* SKELETON · well_formed
      You choose the invariant. It needs four kinds of conjunct. Their roles:
      1. Lengths: valid, dirty, tags and data have 16 entries, lru 8 and mem 256. Every Vec
         read or set in the operations needs one.                                          R1
      2. A range for every stored tag, small enough that home(i) is an index of mem:
         write_back copies data[i] to mem[home(i)].                                         R1
      3. The clean-line clause, as in M207: a valid line that is not dirty equals mem at its
         home. It lets allocate drop a clean line without changing the view, and it gives
         flush_all mem == view once no line is dirty. Put #[trigger] on the data[i] term.   R2
      4. The distinct-tags clause: the two ways of one set are never both valid with the
         same tag. The view looks at way 0 first; this clause makes that order harmless,
         because at most one way hits an address (milestone lemma_one_home). Quantify over
         the set s, write its slots as slot(s, 0) and slot(s, 1), and put #[trigger] on one
         tags term.                                                                         R3
      Checkpoints (try them on a copy with tools/check-file <copy>.rs, once the rest is done).
      Without 2: "possible arithmetic underflow/overflow" at the address computation in
      write_back and "precondition not satisfied" at its mem.set. Without 3: "assertion
      failed" on write_back's assert forall, and "postcondition not satisfied" on allocate's
      view clause and on flush_all's mem@ clause. Without 4: "assertion failed" at the assert
      in lemma_one_home, and "postcondition not satisfied" on allocate's view clause.
    */
    pub open spec fn well_formed(&self) -> bool {
        &&& self.valid.len() == 16
        &&& self.dirty.len() == 16
        &&& self.tags.len() == 16
        &&& self.data.len() == 16
        &&& self.lru.len() == 8
        &&& self.mem.len() == 256
        &&& forall|i: int| 0 <= i < 16 ==> #[trigger] self.tags[i] < 32
        // WHY: an edited (dirty) line is excused; its word exists nowhere else.
        &&& forall|i: int| 0 <= i < 16 && self.valid[i] && !self.dirty[i] ==>
                #[trigger] self.data[i] == self.mem[self.home(i)]
        &&& forall|s: int| 0 <= s < 8 && self.valid[slot(s, 0)] && self.valid[slot(s, 1)] ==>
                #[trigger] self.tags[slot(s, 0)] != self.tags[slot(s, 1)]
    }
}

impl Cache {
    /* SKELETON · new
      1. Return a struct literal: valid, dirty and lru all false, tags and data all 0, each
         built with vec![x; n] at the length well_formed asks for, and mem itself. No line is
         valid, so the view is mem, and clauses 3 and 4 of well_formed hold vacuously.     R1
      Checkpoints. With a wrong length (vec![false; 8] for valid): "postcondition not
      satisfied" on c.well_formed() and on the no-valid-line clause.
    */
// BEGIN SPEC
    fn new(mem: Vec<u64>) -> (c: Cache)
        requires
            mem.len() == 256,
        ensures
            c.well_formed(),
            c.mem@ == mem@,
            forall|i: int| 0 <= i < 16 ==> !#[trigger] c.valid[i],
            c.view() == mem@,
// END SPEC
    {
        Cache {
            valid: vec![false; 16],
            dirty: vec![false; 16],
            tags: vec![0u64; 16],
            data: vec![0u64; 16],
            lru: vec![false; 8],
            mem,
        }
    }

    /* SKELETON · read
      1. let w = self.allocate(a) (milestone). As in M207, afterwards you know only its
         ensures: a hits in way w, the view is the old one, only slot(s, w) changed (its
         dirty bit as read's ensures ask), and mem changed exactly as placed allows, where
         s = (a % 8) as usize.
      2. self.lru.set(s, w == 0): lru[s] now names the other way.
      3. Return self.data[2 * s + w]. That is view[a]: way w hits, and when w == 1 way 0
         does not (allocate's ensures say which way it chose and why).
      Checkpoints. Without step 2: "postcondition not satisfied" on
      final(self).placed(old(self), a as int).
    */
// BEGIN SPEC
    fn read(&mut self, a: u64) -> (r: u64)
        requires
            old(self).well_formed(),
            a < 256,
        ensures
            final(self).well_formed(),
            r == old(self).view()[a as int],
            final(self).view() == old(self).view(),
            final(self).placed(old(self), a as int),
            final(self).dirty[slot(set_of(a as int), old(self).way(a as int))]
                == (!old(self).missed(a as int)
                && old(self).dirty[slot(set_of(a as int), old(self).way(a as int))]),
// END SPEC
    {
        let w = self.allocate(a);
        let s = (a % 8) as usize;
        self.lru.set(s, w == 0);
        self.data[2 * s + w]
    }

    /* SKELETON · write
      1. let w = self.allocate(a); s as in read.
      2. Write v into data[2 * s + w], mark that slot dirty, and set lru[s] as in read. Do not
         touch mem: that is what write-back means, and placed checks it. A dirty line is
         excused from the clean-line clause, so well_formed survives the write.
      3. placed compares whole Seqs (self.data@ == prev.data@.update(j, ..)) inside a spec
         fn body, which Verus does not prove element by element. In a proof block, with
         j = slot(set_of(a as int), w as int): assert(self.data@ =~= old(self).data@.update(j,
         self.data@[j])), and the same for dirty.                                           R5
      Checkpoints. Without either =~= assert: "postcondition not satisfied" on
      final(self).placed(old(self), a as int); the ✘ line under it is the frame (dirty@ or
      data@) whose assert is missing. Without marking the slot dirty: "postcondition
      not satisfied" on final(self).well_formed() and on the dirty clause.
    */
// BEGIN SPEC
    fn write(&mut self, a: u64, v: u64)
        requires
            old(self).well_formed(),
            a < 256,
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view().update(a as int, v),
            final(self).placed(old(self), a as int),
            final(self).dirty[slot(set_of(a as int), old(self).way(a as int))],
// END SPEC
    {
        let w = self.allocate(a);
        let s = (a % 8) as usize;
        self.data.set(2 * s + w, v);
        self.dirty.set(2 * s + w, true);
        self.lru.set(s, w == 0);
        proof {
            let j = slot(set_of(a as int), w as int);
            // WHY: placed's Seq == sits inside a spec fn body, so it is not extensional by itself.
            assert(self.dirty@ =~= old(self).dirty@.update(j, self.dirty@[j]));
            assert(self.data@ =~= old(self).data@.update(j, self.data@[j]));
        }
    }

    /* SKELETON · flush_all
      1. for i in 0..16, calling self.write_back(i) (milestone). After each call only its
         ensures are known (R6). Invariants:
           self.well_formed()                  write_back's requires, and the ensures at the end
           self.view() == old(self).view()     write_back keeps the view
           self.valid == old(self).valid       the frame; the same for tags, data and lru   R6
           the slots below i are not dirty:    forall j with 0 <= j < i, !self.dirty[j]     R6
      2. Nothing after the loop: with no line dirty, the clean-line clause makes every valid
         line equal mem, so the view is mem, and mem@ == old(self).view() follows.
      Checkpoints. Without the prefix invariant: "postcondition not satisfied" on
      final(self).mem@ == old(self).view() and on the no-dirty clause. Without the view
      invariant: on the mem@ clause and on the view clause. Without the well_formed invariant:
      "precondition not satisfied" at the write_back call, and "postcondition not satisfied"
      on the well_formed and mem@ clauses. Without a frame invariant (valid): "postcondition
      not satisfied" on final(self).valid == old(self).valid.
    */
// BEGIN SPEC
    fn flush_all(&mut self)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).mem@ == old(self).view(),
            forall|i: int| 0 <= i < 16 ==> !#[trigger] final(self).dirty[i],
            final(self).view() == old(self).view(),
            final(self).valid == old(self).valid,
            final(self).tags == old(self).tags,
            final(self).data == old(self).data,
            final(self).lru == old(self).lru,
// END SPEC
    {
        for i in 0..16
            invariant
                self.well_formed(),
                self.view() == old(self).view(),
                self.valid == old(self).valid,
                self.tags == old(self).tags,
                self.data == old(self).data,
                self.lru == old(self).lru,
                forall|j: int| 0 <= j < i ==> !#[trigger] self.dirty[j],
        {
            self.write_back(i);
        }
    }
}

/* SKELETON · lemma_one_home
  home(i) == home(j) already gives i / 2 == j / 2 and tags[i] == tags[j] (/ and % by the
  literal 8 need nothing). If i != j, the two slots are slot(i / 2, 0) and slot(i / 2, 1). The
  distinct-tags clause is a forall whose trigger mentions slot(s, 0), and no term mentions
  slot(i / 2, 0) yet, so it is never used.
  1. if i != j, assert only the inequality of your distinct-tags clause at s = i / 2, with
     the same tags terms as the clause (its trigger among them):
     tags[slot(i / 2, 0)] != tags[slot(i / 2, 1)]. The two valid conditions come from the
     requires; asserting the whole implication also works.                                  R3
  Checkpoints. Without the assert: "postcondition not satisfied" on i == j.
*/
// MILESTONE (optional: change or delete)
proof fn lemma_one_home(c: &Cache, i: int, j: int)
    requires
        c.well_formed(),
        0 <= i < 16,
        0 <= j < 16,
        c.valid[i],
        c.valid[j],
        c.home(i) == c.home(j),
    ensures
        i == j,
{
    if i != j {
        assert(c.tags[slot(i / 2, 0)] != c.tags[slot(i / 2, 1)]);
    }
}

impl Cache {
    /* SKELETON · write_back
      1. If valid[i] && dirty[i]: addr = (tags[i] as usize) * 8 + i / 2, which is home(i) and
         is below 256 by the tag range, then mem.set(addr, data[i]). Vec::set's ensures give
         the mem@ clause directly; on the other path mem is untouched.                      R1
      2. In that branch, re-prove the clean-line clause for the new mem: an assert forall
         over j with your clause's condition, whose by-block calls
         lemma_one_home(old(self), i as int, j) when home(j) == addr. Only line i lives at
         addr; every other clean line reads a word that did not move. old(self) is the state
         before the set, where well_formed held.                                            R4
      3. dirty.set(i, false), on both paths. Line i now equals mem: copied in step 1, or clean
         already, or invalid. The view never changes: line i hits its home either way.
      Checkpoints. Without step 2: "postcondition not satisfied" on final(self).well_formed().
      With the assert forall but without the lemma call: "assertion failed" on it. Without
      step 3: "postcondition not satisfied" on the dirty@ clause.
    */
    // MILESTONE (optional: change or delete)
    fn write_back(&mut self, i: usize)
        requires
            old(self).well_formed(),
            i < 16,
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view(),
            final(self).dirty@ == old(self).dirty@.update(i as int, false),
            final(self).mem@ == (if old(self).valid[i as int] && old(self).dirty[i as int] {
                old(self).mem@.update(old(self).home(i as int), old(self).data[i as int])
            } else {
                old(self).mem@
            }),
            final(self).valid == old(self).valid,
            final(self).tags == old(self).tags,
            final(self).data == old(self).data,
            final(self).lru == old(self).lru,
    {
        if self.valid[i] && self.dirty[i] {
            let addr = (self.tags[i] as usize) * 8 + i / 2;
            let d = self.data[i];
            self.mem.set(addr, d);
            proof {
                assert forall|j: int| 0 <= j < 16 && self.valid[j] && !self.dirty[j] implies
                    #[trigger] self.data[j] == self.mem[self.home(j)] by {
                    if self.home(j) == addr {
                        lemma_one_home(old(self), i as int, j);
                    }
                }
            }
        }
        self.dirty.set(i, false);
    }

    /* SKELETON · allocate
      s = (a % 8) as usize and t = a / 8, both exact (a < 256).
      1. If way 0 hits (valid[2 * s] && tags[2 * s] == t), return 0; else if way 1 hits,
         return 1. Nothing changes, so every clause follows from the requires.
      2. On a miss: w = 1 if lru[s], else 0 (the victim), and i = 2 * s + w.
      3. self.write_back(i): the old line, if dirty, is now in mem, and line i is clean. Its
         mem@ clause is the one allocate ensures (home(i) with i = 2 * s + w).
      4. Load a into slot i: data = mem[a], tags = t, valid = true. dirty[i] needs no set:
         write_back already left it false. The view is unchanged: a missed, so view[a] was
         mem[a]; the evicted address showed a clean copy equal to mem (clause 3), and the
         other way cannot hold it (clause 4).
      Checkpoints. Without step 3: "postcondition not satisfied" on final(self).view() ==
      old(self).view() and on the dirty@ clause (on the mem@ clause instead, if step 4 also
      sets dirty[i] to false).
    */
    // MILESTONE (optional: change or delete)
    fn allocate(&mut self, a: u64) -> (w: usize)
        requires
            old(self).well_formed(),
            a < 256,
        ensures
            final(self).well_formed(),
            final(self).view() == old(self).view(),
            w == old(self).way(a as int),
            final(self).hits(a as int, w as int),
            final(self).valid@ == old(self).valid@.update(slot(set_of(a as int), w as int), true),
            final(self).dirty@ == old(self).dirty@.update(slot(set_of(a as int), w as int), !old(self).missed(a as int) && old(self).dirty[slot(set_of(a as int), w as int)]),
            final(self).tags@ == old(self).tags@.update(slot(set_of(a as int), w as int), final(self).tags@[slot(set_of(a as int), w as int)]),
            final(self).data@ == old(self).data@.update(slot(set_of(a as int), w as int), final(self).data@[slot(set_of(a as int), w as int)]),
            final(self).lru == old(self).lru,
            final(self).mem@ == (if old(self).missed(a as int) && old(self).valid[slot(set_of(a as int), w as int)] && old(self).dirty[slot(set_of(a as int), w as int)] {
                old(self).mem@.update(old(self).home(slot(set_of(a as int), w as int)), old(self).data[slot(set_of(a as int), w as int)])
            } else {
                old(self).mem@
            }),
    {
        let s = (a % 8) as usize;
        let t = a / 8;
        if self.valid[2 * s] && self.tags[2 * s] == t {
            0
        } else if self.valid[2 * s + 1] && self.tags[2 * s + 1] == t {
            1
        } else {
            let w: usize = if self.lru[s] { 1 } else { 0 };
            let i = 2 * s + w;
            // WHY: write back before overwriting: a dirty line's word exists nowhere else.
            self.write_back(i);
            let d = self.mem[a as usize];
            self.data.set(i, d);
            self.tags.set(i, t);
            self.valid.set(i, true);
            w
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write well_formed first: its SKELETON lists the four kinds of conjunct (R1, R2, R3). Then
    the three milestones at the end of the file. read, write and flush_all are then a few
    lines each on top of allocate and write_back (R5, R6).
H2. The distinct-tags clause is the associativity lesson: without it, evicting one way could
    unmask a stale copy of the same address in the other way. lemma_one_home turns it into
    "one slot per home address" (R3); write_back uses that after mem.set, inside an assert
    forall (R4). write needs =~= for placed's Seq frames (R5); its mem frame needs nothing,
    because write never sets mem. flush_all's loop keeps "slots below i are clean" plus the
    frame (R6).
H3. well_formed, after the six lengths:
      &&& forall|i: int| 0 <= i < 16 ==> #[trigger] self.tags[i] < 32
      &&& forall|i: int| 0 <= i < 16 && self.valid[i] && !self.dirty[i] ==>
              #[trigger] self.data[i] == self.mem[self.home(i)]
      &&& forall|s: int| 0 <= s < 8 && self.valid[slot(s, 0)] && self.valid[slot(s, 1)] ==>
              #[trigger] self.tags[slot(s, 0)] != self.tags[slot(s, 1)]
    lemma_one_home: if i != j { assert(c.tags[slot(i / 2, 0)] != c.tags[slot(i / 2, 1)]); }
    write_back, after mem.set:
      assert forall|j: int| 0 <= j < 16 && self.valid[j] && !self.dirty[j] implies
          #[trigger] self.data[j] == self.mem[self.home(j)] by {
          if self.home(j) == addr { lemma_one_home(old(self), i as int, j); } }
    flush_all: for i in 0..16 invariant self.well_formed(), self.view() == old(self).view(),
      self.valid == old(self).valid, (tags, data, lru the same),
      forall|j: int| 0 <= j < i ==> !#[trigger] self.dirty[j], { self.write_back(i); }
*/
