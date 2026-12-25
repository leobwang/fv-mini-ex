// M054 | Epoch-stamped array with O(1) clear | 8-12 min | struct invariant, impl View, Seq::new view through a filter, vec!, Vec::set, &mut self
// GOAL
//   An EpochArray holds n u64 cells and can reset them all to 0 in one step. vals[i] is the
//   value last written to cell i, and stamp[i] is the epoch in which it was written; epoch counts
//   the clears so far. The frozen view a@ is the Seq of n cells: cell i reads vals[i] when
//   stamp[i] == epoch, and 0 otherwise. So clear() can be O(1): its frozen ensures says vals and
//   stamp are left exactly as they were, and only epoch may change. epoch_left() = u64::MAX - epoch
//   is how many clears remain. Write the body of the struct invariant well_formed (stub: false),
//   an ordinary spec fn (no #[verifier::type_invariant] here): new ensures it, get requires it,
//   and set and clear require it of old(self) and ensure it of final(self). Then implement new(n)
//   (n zeros), get(i) (r == a@[i]), set(i, x) (a@ with cell i replaced by x) and clear() (n zeros
//   again, with vals and stamp unchanged). The client at the bottom is given and frozen.
//   The check does not see the running time: a clear that reads every cell and changes only epoch
//   passes too.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   well_formed and each method below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · well_formed
  The struct invariant: one `&&&` line per conjunct (R1). Every method requires it and must give
  it back (R2), so it holds the facts about the fields that the methods rely on:
    the two Vecs have the same length     get reads stamp[i] and set writes it, for an i below
                                          vals.len() (the view's length)                       R1
    a bound on every stamp, from epoch    clear moves epoch up by one, and every cell must then
                                          read 0: no stamp may equal the new epoch. A forall over
                                          the cells (guide R6: a Deli counter's tickets are all
                                          below its next number)                               R6
  new must still be able to build it (R3), and set must keep it after writing a stamp.
  Checkpoints (measured with the solution's methods). With the stub's false: "postcondition not
  satisfied" on new's `r.well_formed()`, and nothing else (false makes every requires give
  anything). Without the length conjunct: "precondition not satisfied" on get's `self.stamp[i]`
  and on set's stamp write, and "postcondition not satisfied" on set's
  `final(self)@ == old(self)@.update(i as int, x)` and on clear's last clause. Without the bound:
  "postcondition not satisfied" on clear's last clause only, ✘ on the view =~= the zeros.
*/
// BEGIN SPEC
struct EpochArray {
    vals: Vec<u64>,
    stamp: Vec<u64>,
    epoch: u64,
}

impl View for EpochArray {
    type V = Seq<u64>;

    closed spec fn view(&self) -> Seq<u64> {
        Seq::new(self.vals.len() as nat, |i: int| if self.stamp[i] == self.epoch { self.vals[i] } else { 0 })
    }
}

impl EpochArray {
    spec fn epoch_left(&self) -> int {
        u64::MAX - self.epoch
    }

    spec fn well_formed(&self) -> bool
// END SPEC
    {
        &&& self.stamp.len() == self.vals.len()
        // WHY: clear relies on this: every stamp is at most epoch, so none equals epoch + 1.
        &&& forall|k: int| 0 <= k < self.stamp.len() ==> self.stamp[k] <= self.epoch
    }

    /* SKELETON · new
      1. Two Vecs of n zeros, `vec![0u64; n]` (R3), and epoch 0 (epoch_left() == u64::MAX). Every
         stamp is then the current epoch, so every cell reads its value, 0. The view equality is
         proved entry by entry, with no assert (R3).
      Checkpoints. With the stub's empty Vecs: "postcondition not satisfied" on
      `r@ == Seq::new(n as nat, |k: int| 0u64)`. With stamps of 1 instead of 0 (the cells still
      read 0): "postcondition not satisfied" on `r.well_formed()`, ✘ on the stamp bound.
    */
// BEGIN SPEC
    fn new(n: usize) -> (r: EpochArray)
        ensures
            r.well_formed(),
            r@ == Seq::new(n as nat, |k: int| 0u64),
            r.epoch_left() == u64::MAX,
// END SPEC
    {
        EpochArray { vals: vec![0u64; n], stamp: vec![0u64; n], epoch: 0 }
    }

    /* SKELETON · get
      1. Follow the view's if (R4): compare stamp[i] with epoch, then return vals[i] or 0. The
         requires bounds i by vals.len() (the view's length), and well_formed's length conjunct
         makes stamp[i] a valid read too.
      Checkpoint. Returning vals[i] alone: "postcondition not satisfied" on `r == self@[i as int]`
      (a stale cell holds an old value but reads 0).
    */
// BEGIN SPEC
    fn get(&self, i: usize) -> (r: u64)
        requires
            self.well_formed(),
            i < self@.len(),
        ensures
            r == self@[i as int],
// END SPEC
    {
        if self.stamp[i] == self.epoch { self.vals[i] } else { 0 }
    }

    /* SKELETON · set
      1. Write x into vals at i (R5).
      2. Stamp cell i with the current epoch, so that it reads x (R5). This stamp obeys the bound,
         so well_formed comes back. The view equality needs no assert (W1).
      Checkpoints. Without step 2, or without step 1: "postcondition not satisfied" on
      `final(self)@ == old(self)@.update(i as int, x)`.
    */
// BEGIN SPEC
    fn set(&mut self, i: usize, x: u64)
        requires
            old(self).well_formed(),
            i < old(self)@.len(),
        ensures
            final(self).well_formed(),
            final(self).epoch_left() == old(self).epoch_left(),
            final(self)@ == old(self)@.update(i as int, x),
// END SPEC
    {
        self.vals.set(i, x);
        self.stamp.set(i, self.epoch);
    }

    /* SKELETON · clear
      1. Move epoch up by one; the requires epoch_left() > 0 rules out the overflow. vals and stamp
         stay as they were (the ensures says so). Every stamp was within well_formed's bound of the
         old epoch, so none equals the new one (R6) and every cell reads 0, while the bound still
         holds (W2). No loop over the cells.
      Checkpoints. With the stub's empty body: "postcondition not satisfied" on
      `final(self).epoch_left() == old(self).epoch_left() - 1` and on the last clause. If
      well_formed lacks the stamp bound: "postcondition not satisfied" on the last clause only.
      Zeroing the stamps instead (`self.stamp = vec![0u64; self.stamp.len()];` before the step):
      "postcondition not satisfied" on `final(self).stamp@ == old(self).stamp@`.
    */
// BEGIN SPEC
    fn clear(&mut self)
        requires
            old(self).well_formed(),
            old(self).epoch_left() > 0,
        ensures
            final(self).well_formed(),
            final(self).epoch_left() == old(self).epoch_left() - 1,
            final(self).vals@ == old(self).vals@,
            final(self).stamp@ == old(self).stamp@,
            final(self)@ == Seq::new(old(self)@.len(), |k: int| 0u64),
// END SPEC
    {
        self.epoch = self.epoch + 1;
    }
}

// Given: a client. A cell written before a clear reads 0 after it, although vals still holds the
// old value (clear's ensures keeps vals). It verifies from the ensures of new, set, get and clear
// alone.
// BEGIN SPEC
fn client() {
    let mut a = EpochArray::new(4);
    a.set(1, 7);
    let r1 = a.get(1);
    assert(r1 == 7);
    a.clear();
    let r2 = a.get(1);
    assert(r2 == 0);
    a.set(2, 5);
    let r3 = a.get(2);
    assert(r3 == 5);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with well_formed (R1): what must get and set know about the two Vecs, and what must
    hold of every stamp so that one more epoch makes every cell read 0 (R6)? clear may not touch
    vals or stamp, so that fact has to be in the invariant already.
H2. well_formed has two conjuncts: one about the lengths of the two Vecs, and a forall over the
    cells that bounds each stamp by epoch (guide R6: every Deli ticket is below next). Check the
    bound against new (epoch 0) and set (which stamps with the current epoch): strict < fails
    there. The methods then follow their SKELETONs (R3, R4, W1, W2).
H3. well_formed:
      &&& self.stamp.len() == self.vals.len()
      &&& forall|k: int| 0 <= k < self.stamp.len() ==> self.stamp[k] <= self.epoch
*/
