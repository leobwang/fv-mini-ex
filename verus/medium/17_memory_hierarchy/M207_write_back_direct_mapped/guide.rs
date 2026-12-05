/* Guide for M207 (Write-back direct-mapped cache refines memory).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an invariant fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M207_write_back_direct_mapped/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M207` runs every experiment and
    prints what it says. To try a step of the exercise, copy problem.rs, edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cache, no lines, no tags).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, v.set,
spec fn, structs and impl blocks, &mut self with old(self)/final(self), forall in specs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table of 32 entries `base`, edited through a staging buffer `buf` of 4 entries. When `open`,
// the buffer holds block `blk` of the table (entries blk * 4 .. blk * 4 + 3); `changed` means it
// was edited since it was loaded. table() is what a reader sees: the buffer's entry inside the
// open block, base elsewhere. ok(): the lengths, blk < 8, and an open buffer that was not edited
// holds exactly the entries of its block.
pub struct Stage {
    pub base: Vec<u64>,
    pub buf: Vec<u64>,
    pub blk: u64,
    pub open: bool,
    pub changed: bool,
}

impl Stage {
    pub open spec fn shows(&self, i: int) -> bool {
        self.open && i / 4 == self.blk
    }

    pub open spec fn table(&self) -> Seq<u64> {
        Seq::new(32, |i: int| if self.shows(i) { self.buf[i % 4] } else { self.base[i] })
    }

    pub open spec fn ok(&self) -> bool {
        &&& self.base.len() == 32
        &&& self.buf.len() == 4
        &&& self.blk < 8
        &&& self.open && !self.changed ==> forall|j: int| 0 <= j < 4 ==> #[trigger] self.buf[j] == self.base[self.blk * 4 + j]
    }
}

// ==== Part R ==================================================================================

// R1 · a narrowing cast `x as usize` (from u64) changes the CONTEXT only when x is known to fit:
// then the result equals x. usize may be 32 bits, so for an unbounded u64 it is not known.
// Reduce first, `((i / 4) % 8) as usize`: the value is < 8 and the cast is exact. A bound from
// a requires (i < 32) makes `(i / 4) as usize` exact too.
fn r1_slot(i: u64) -> (s: usize)
    ensures
        s == (i / 4) % 8,
{
    // ? assert(((i / 4) as usize) == i / 4);
    ((i / 4) % 8) as usize
}

fn r1_slot_bounded(i: u64) -> (s: usize)
    requires
        i < 32,
    ensures
        s == i / 4,
{
    // ? assert((i as usize) == i);
    (i / 4) as usize
}

impl Stage {
    // R2 · `#[verifier::loop_isolation(false)]` on a fn changes the CONTEXT inside its loops: the
    // requires, and the facts known before the loop about every variable or FIELD the loop does
    // not write, stay known. Here the loop writes only self.buf, so inside it base.len() == 32
    // and b < 8 (from the requires) are still known, and the read of base is in bounds. Without
    // the attribute, a loop body sees only its invariant and the loop's own range facts.
    #[verifier::loop_isolation(false)]  // ◀ R2
    fn r2_peek(&mut self, b: u64)
        requires
            old(self).ok(),
            !old(self).open,
            b < 8,
        ensures
            final(self).table() == old(self).table(),
    {
        for k in 0..4
            invariant
                self.buf.len() == 4,
        {
            let x = self.base[(b as usize) * 4 + k];
            self.buf.set(k, x);
        }
    }

    // R3 · `self.table() == old(self).table()` as a loop invariant changes the GOAL LIST: the
    // view must survive every pass, not only the whole loop. That is the refinement argument for
    // a copy: each single write lands where the view does not read it (here: base inside the open
    // block, which the reader sees through buf). The `==` of two `Seq::new` values is proved
    // entry by entry, as `=~=` would be.
    #[verifier::loop_isolation(false)]
    fn r3_copy_out(&mut self)
        requires
            old(self).ok(),
            old(self).open,
        ensures
            final(self).table() == old(self).table(),
    {
        let b = (self.blk as usize) * 4;
        for k in 0..4
            invariant
                self.base.len() == 32,
                self.table() == old(self).table(),  // ◀ R3
        {
            let x = self.buf[k];
            self.base.set(b + k, x);
        }
    }

    // R4 · `self.ok()` as a loop invariant changes the GOAL LIST: the struct predicate must hold
    // after every pass, while the state is half updated. Pick the moment so that the half-written
    // part is excused: here the buffer is closed, so ok() says nothing about its entries.
    #[verifier::loop_isolation(false)]
    fn r4_load(&mut self, b: u64)
        requires
            old(self).ok(),
            !old(self).open,
            b < 8,
        ensures
            final(self).ok(),
    {
        for k in 0..4
            invariant
                self.ok(),  // ◀ R4
        {
            let x = self.base[(b as usize) * 4 + k];
            self.buf.set(k, x);
        }
    }

    // R5 · a progress invariant `forall|j: int| lo <= j < lo + k ==> #[trigger] v[j] == …` changes
    // the GOAL LIST: the entries copied so far are right. At k = the length it is the whole copy,
    // which is what lets the code after the loop re-open (or mark clean) the block. Index the
    // entry with the bare j and put the range in the condition: then `v[j]` is the trigger (Verus
    // picks it by itself; `#[trigger]` only says so), the same term as in ok()'s forall.
    #[verifier::loop_isolation(false)]
    fn r5_load_open(&mut self, b: u64)
        requires
            old(self).ok(),
            !old(self).open,
            b < 8,
        ensures
            final(self).ok(),
            final(self).open,
    {
        for k in 0..4
            invariant
                self.ok(),
                forall|j: int| 0 <= j < k ==> #[trigger] self.buf[j] == self.base[b * 4 + j],  // ◀ R5
        {
            let x = self.base[(b as usize) * 4 + k];
            self.buf.set(k, x);
        }
        self.blk = b;
        self.changed = false;
        self.open = true;
    }

    // R6 · a call `self.m()` of a `&mut self` method changes the CONTEXT: afterwards the caller
    // knows about *self only what m's ensures say about final(self). Every field m leaves alone
    // must be stated there (a frame clause), or the caller loses it, even though m's body never
    // touches the field.
    fn mark(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).changed,
            final(self).open == old(self).open,  // ◀ R6
            final(self).buf == old(self).buf,
    {
        self.changed = true;
    }

    fn r6_call(&mut self)
        requires
            old(self).ok(),
            old(self).open,
        ensures
            final(self).open,
    {
        self.mark();
        // ? assert(self.buf == old(self).buf);
    }

    // R7 · an ensures `final(self).table() == old(self).table()` is a GOAL proved entry by entry.
    // A change that no entry of the view reads keeps it. Closing the buffer is such a change when
    // the buffer was not edited: inside the block, buf and base agree (ok()), so the reader sees
    // the same value either way. An edited buffer cannot be closed without losing its entries.
    fn r7_close(&mut self)
        requires
            old(self).ok(),
            !old(self).changed,  // ◀ R7
        ensures
            final(self).table() == old(self).table(),
    {
        self.open = false;
    }
}

// ==== Part W ==================================================================================

impl Stage {
    // W1 · R2 + R3 + R4 + R5: write an edited buffer back to base, then mark it unchanged.
    //   While copying, the reader sees buf inside the block, so the view survives each write to
    //   base (R3), and the buffer is still `changed`, so ok() excuses it (R4). The progress
    //   clause (R5) gives, at k = 4, the agreement that `changed = false` needs.
    #[verifier::loop_isolation(false)]
    fn w1_commit(&mut self)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            !final(self).changed || !final(self).open,
            final(self).table() == old(self).table(),
    {
        if self.open && self.changed {
            let b = (self.blk as usize) * 4;
            for k in 0..4
                invariant
                    self.ok(),  // ◀ W1
                    self.table() == old(self).table(),  // ◀ W1
                    forall|j: int| 0 <= j < k ==> #[trigger] self.buf[j] == self.base[self.blk * 4 + j],  // ◀ W1
            {
                let x = self.buf[k];
                self.base.set(b + k, x);
            }
            self.changed = false;  // ◀ W1
        }
    }
}

} // verus!
