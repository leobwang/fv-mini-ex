// M096 | Fractional read shares of a config | 10-15 min | FracGhost new/split_to/agree/combine/update, spec real fractions, update needs the whole, Tracked::borrow/borrow_mut, learner-written wf
// GOAL
//   A Store holds one configuration value twice: as an exec number `val: u64`, and as its part
//   `share` of a fractional ghost resource, a FracGhost<u64> from vstd::resource::frac (tracked:
//   proof-only, never copied). Every FracGhost part g has a value g@, an id g.id() (a Loc) and a
//   fraction g.frac(), an exact spec `real` with 0 < g.frac() <= 1 (`1real / 4real` is a
//   quarter; the verifier knows these bounds only after `g.bounded();`). Parts with one id hold
//   the same value, and their fractions add up to at most 1; only a part with frac() == 1 (the
//   whole) may change the value. Readers hold the other parts: a reader's part r of this store
//   has r.id() == self.id() (id() is given), and r@ is the config it may rely on. You write
//   wf() (new must satisfy it, and everything a caller is told is frozen) and the bodies of new
//   (a store holding v, plus two reader parts of a quarter each), read (return the config a
//   reader's part says) and reconfigure (both reader parts come back, a.frac() + b.frac() ==
//   1/2, the value becomes v, and two new quarter parts go out). old(self)/final(self) are the
//   store at entry/at return.
//
// GUIDE
//   Entries R1–R4 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::frac::FracGhost;
use vstd::resource::Loc;

verus! {

// BEGIN SPEC
struct Store {
    val: u64,
    share: Tracked<FracGhost<u64>>,
}

impl Store {
    spec fn id(&self) -> Loc {
        self.share@.id()
    }
}
// END SPEC

impl Store {
    /* SKELETON · wf
      Read the three functions below first: wf() is in the requires of read and reconfigure and in
      the ensures of new and reconfigure, and it is all they know about the two fields. @, id()
      and frac() of a FracGhost are closed (vstd): what you know about them comes only from the
      ensures of new, split_to, agree, combine and update, and of bounded(), a proof fn that only
      reads and adds 0 < frac() <= 1 (R2).
      1. The value link: val is the value the store's own part holds. read needs it to turn what
         agree tells it (R2) into a fact about val.                                            R2
      2. The fraction the store keeps: whatever new does not hand out. reconfigure gets back
         exactly the readers' parts, and update needs the whole (R4, R3): only wf can tell it how
         much the store holds (W2 has this fact in its requires).                         R4 → R3
      Checkpoints (measured on the solution). The stub `true`: "postcondition not satisfied" on
      `out == r@` in read, and "precondition not satisfied" at
      `self.share.borrow_mut().update(v)` and at the first `split_to` in reconfigure. Only the
      value link: the two preconditions in reconfigure. Only the fraction: the postcondition in
      read. The fraction as `>= 1real / 2real` instead of `==`: the precondition at the update
      only, since frac() <= 1 is not known; that wf also works if reconfigure first calls
      `self.share.borrow().bounded();` in its proof { } block.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.share@.frac() == 1real / 2real
        &&& self.share@@ == self.val
    }

    /* SKELETON · new
      Nothing exists yet: new makes the ghost resource and owns every part until it returns.
      1. Make the whole with FracGhost::new(v) in a `let tracked mut`: fraction 1, value v.       R1
      2. Cut the two reader parts off it, each with split_to(1real / 4real) in a `let tracked`.
         What is left stays in g, with the same id and value: check it against your wf.          R1
      3. Return the Store literal (val v, share Tracked(g)) and the two parts wrapped as
         Tracked(..).
      Checkpoints (measured on the solution). The stub (three separate FracGhost::new):
      "postcondition not satisfied" on `r.0.wf()` (tree: `r.0.share.frac() == 1.0 / 2.0 ✘`)
      and on `r.1@.id() == r.0.id()`. With split() (halves) instead of split_to: the same error
      on `r.0.wf()` and on `r.1@.frac() == 1real / 4real`. With a plain
      `let mut g = FracGhost::new(v);`: "cannot call function `…::new` with mode proof".
    */
    // BEGIN SPEC
    fn new(v: u64) -> (r: (Store, Tracked<FracGhost<u64>>, Tracked<FracGhost<u64>>))
        ensures
            r.0.wf(),
            r.0.val == v,
            r.1@.id() == r.0.id(),
            r.2@.id() == r.0.id(),
            r.1@.frac() == 1real / 4real,
            r.2@.frac() == 1real / 4real,
            r.1@@ == v,
            r.2@@ == v,
    // END SPEC
    {
        let tracked mut g = FracGhost::new(v);
        let tracked a = g.split_to(1real / 4real);
        let tracked b = g.split_to(1real / 4real);
        (Store { val: v, share: Tracked(g) }, Tracked(a), Tracked(b))
    }

    /* SKELETON · read
      self and the reader's part r are both shared borrows: read only looks. val is exec and r@
      is spec, so the result can only be val, and the ensures asks you to prove it equals r@.
      1. In a `proof { }` block, make the store's part agree with r: lend it out of the field
         with .borrow() and call agree with r (W1). Then wf() turns that value into val.          R2
      2. Return self.val.
      Checkpoints (measured on the solution). Without the agree: "postcondition not satisfied"
      on `out == r@`. Returning `r@`: "cannot call function `…::view` with mode spec". With
      `self.share@.agree(r)`: "expression has mode spec, expected mode proof" (`@` gives a spec
      copy, not the tracked part). With the agree as a plain statement (no `proof { }`):
      "cannot call function `…::agree` with mode proof".
    */
    // BEGIN SPEC
    fn read(&self, Tracked(r): Tracked<&FracGhost<u64>>) -> (out: u64)
        requires
            self.wf(),
            r.id() == self.id(),
        ensures
            out == r@,
    // END SPEC
    {
        proof { self.share.borrow().agree(r); }
        self.val
    }

    /* SKELETON · reconfigure
      The store's part sits in the Tracked field self.share behind &mut self: it cannot be moved
      out, only lent with .borrow_mut(). The readers' parts a and b come in owned (Tracked(a)
      patterns), and together they are a half: every part handed out is back.
      1. In one `proof { }` block, combine a and then b into the store's part, through
         .borrow_mut(). With wf, the store now holds the whole.                                  R3
      2. In the same block, update the value to v: this needs the whole.                         R4
      3. Cut two new reader parts of 1real / 4real off it, as in new. A bare
         `let tracked x = self.share.borrow_mut().split_to(..);` may stand in the exec body.     R1
      4. Write self.val, so that wf holds again at the return, and return the two new parts
         wrapped as Tracked(..). W2 does steps 1, 2 and 4 on a pie.                              W2
      Checkpoints (measured on the solution). The stub, returning a and b: "postcondition not
      satisfied" on `final(self).val == v` and on `r.0@.frac() == 1real / 4real`. Without
      combining b: "precondition not satisfied" at the update and at the first split_to. Without
      the update: "postcondition not satisfied" on `final(self).wf()` and on `r.0@@ == v`.
      Without the val write: the same error on `final(self).wf()` and on `final(self).val == v`.
      Starting over with `self.share = Tracked(FracGhost::new(v));`: the same error on
      `final(self).id() == old(self).id()`. With `self.share@.combine(a)`: "cannot take mutable
      borrow of ghost-mode place". With `let Tracked(s) = self.share;`: E0507 "cannot move out of
      `self.share` which is behind a mutable reference"; its help line ("consider borrowing
      here": `&self.share`) is E0507 again, "cannot move out of a shared reference", and its
      `clone` help does not apply (a tracked value is never copied). With a combine as a plain
      exec statement: "cannot call function `…::combine` with mode proof".
    */
    // BEGIN SPEC
    fn reconfigure(
        &mut self,
        v: u64,
        Tracked(a): Tracked<FracGhost<u64>>,
        Tracked(b): Tracked<FracGhost<u64>>,
    ) -> (r: (Tracked<FracGhost<u64>>, Tracked<FracGhost<u64>>))
        requires
            old(self).wf(),
            a.id() == old(self).id(),
            b.id() == old(self).id(),
            a.frac() + b.frac() == 1real / 2real,
        ensures
            final(self).wf(),
            final(self).id() == old(self).id(),
            final(self).val == v,
            r.0@.id() == final(self).id(),
            r.1@.id() == final(self).id(),
            r.0@.frac() == 1real / 4real,
            r.1@.frac() == 1real / 4real,
            r.0@@ == v,
            r.1@@ == v,
    // END SPEC
    {
        // WHY: update needs the whole, and the readers' parts are the only way back to it.
        proof {
            self.share.borrow_mut().combine(a);
            self.share.borrow_mut().combine(b);
            self.share.borrow_mut().update(v);
        }
        let tracked x = self.share.borrow_mut().split_to(1real / 4real);
        let tracked y = self.share.borrow_mut().split_to(1real / 4real);
        self.val = v;
        (Tracked(x), Tracked(y))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The store keeps what new does not hand out. A reader learns the value only by agreeing
    with the store's part (R2); changing it needs the whole (R4), so reconfigure first gets
    every part back (R3), and only wf can tell it how much the store holds.
H2. wf: two facts, the value link and the store's fraction (a half). new: new, then two
    split_to (R1). read: agree through self.share.borrow() inside proof { } (W1).
    reconfigure: combine a, combine b and update through self.share.borrow_mut() in one
    proof { } (W2), then two split_to as in new, then write val.
H3. wf:          &&& self.share@.frac() == 1real / 2real
                 &&& self.share@@ == self.val
    read:        proof { self.share.borrow().agree(r); }
    reconfigure: proof { self.share.borrow_mut().combine(a); self.share.borrow_mut().combine(b);
                         self.share.borrow_mut().update(v); }
*/
