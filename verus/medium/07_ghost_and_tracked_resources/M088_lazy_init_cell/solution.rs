// M088 | Lazy initialization with an uninit permission | 10-15 min | pcell_maybe_uninit, PCell::empty, put/read/take, Tracked field borrow, exec flag mirrors a permission, wf
// GOAL
//   A Lazy is a lazily filled u64 slot, like Rust's OnceCell with take: it starts empty,
//   get_or_init(v) stores v if it is empty and returns what it holds, and take empties it again
//   (a later get_or_init fills it anew). The value lives in a PCell from
//   vstd::cell::pcell_maybe_uninit: `cell` is memory that is either empty (uninitialized) or
//   full, and `perm` is its permission, a tracked (proof-only) PointsTo that is the only way to
//   put, read or take. Its spec side: perm@.id() (the CellId of the cell it is the permission
//   for; cell.id() is the cell's own), perm@.is_init() (that cell is full) and perm@.value()
//   (what it holds). The view is frozen (given in a BEGIN/END SPEC region; you do not change
//   it): None when the cell is empty, else Some(value). Write wf (the invariant that every fn
//   requires and gives back, and that new must build), then new, get_or_init and take. Exec
//   code cannot look at perm@: it tests the flag `inited`. Every fn keeps the same cell
//   (cell.id() unchanged).
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// BEGIN SPEC
struct Lazy {
    cell: PCell<u64>,
    perm: Tracked<PointsTo<u64>>,
    inited: bool,
}

impl View for Lazy {
    type V = Option<u64>;

    closed spec fn view(&self) -> Option<u64> {
        if self.perm@.is_init() {
            Some(self.perm@.value())
        } else {
            None
        }
    }
}
// END SPEC

impl Lazy {
    /* SKELETON · wf
      Read get_or_init and take first: wf is what they may assume about self. new must build it
      from nothing, and both must give it back. One `&&&` line per fact (R1):
        the permission is for this cell     put, read and take each require that the
                                            permission they are lent belongs to the cell
                                            they are called on                                 R1
        the flag tells the truth            exec code cannot ask the permission whether the
                                            cell is full (a spec fn), so get_or_init and take
                                            branch on `inited`; in each branch the verifier
                                            must learn from the flag alone whether the cell
                                            is full                                            R1
      Checkpoints (measured on the solution's fns). The stub's false: "postcondition not
      satisfied" on new's `r.wf()`, and nothing else (false lets every requires give anything).
      Without the id line: "precondition not satisfied" on the read, the put and the take
      (✘ on the id equality). Without the flag line, or with `true`: those three "precondition
      not satisfied" (the put's ✘ on `mem_contents() == Uninit`), and "postcondition not
      satisfied" on get_or_init's `r == (match …)` and on take's `r == old(self)@` and
      `final(self)@ is None`.
    */
    // BEGIN SPEC
    spec fn wf(&self) -> bool
    // END SPEC
    {
        &&& self.perm@.id() == self.cell.id()
        &&& self.inited == self.perm@.is_init()
    }

    /* SKELETON · new
      1. Make an empty cell with its permission (R2): the permission is then for that cell, and
         the cell is empty, so the view is None.                                               R2
      2. Build the Lazy from the two parts, with the flag that tells the truth about the cell.   R1
      Checkpoints (measured on the solution). The stub (a full cell from PCell::new(0)):
      "postcondition not satisfied" on `r.wf()` and on `r@ is None`. An empty cell with
      `inited: true`: "postcondition not satisfied" on `r.wf()` (✘ on the flag line).
    */
    // BEGIN SPEC
    fn new() -> (r: Lazy)
        ensures
            r.wf(),
            r@ is None,
    // END SPEC
    {
        let (cell, perm) = PCell::empty();
        Lazy { cell, perm, inited: false }
    }

    /* SKELETON · get_or_init
      self is borrowed (&mut), and the permission sits in its Tracked field perm: lend it to each
      cell call as `Tracked(self.perm.borrow())` (shared) or `Tracked(self.perm.borrow_mut())`
      (R5). It cannot be moved out of self. At the start you know wf (yours); after each cell
      call, only that call's ensures (R3, R4) tell you about the permission.
      1. Branch on the exec flag (R1). wf turns `inited` into a fact about the permission.       R1
      2. Full: read the value through the permission and return it (R4).                  R5 → R4
      3. Empty: put v into the cell (R3), then set the flag, so that wf holds again.
         Return v.                                                                        R5 → R3
      Checkpoints (measured on the solution). The stub `v`: "postcondition not satisfied" on
      `r == (match …)` and on `final(self)@ == Some(r)`. Without the `if` (always put):
      "precondition not satisfied" on the put, and "postcondition not satisfied" on
      `r == (match …)`. Without setting the flag: "postcondition not satisfied" on
      `final(self).wf()`. With `if self.perm@.is_init()`: no verification, but "cannot call
      function `…is_init` with mode spec": exec code cannot ask a spec fn, which is why the flag
      exists. With `let Tracked(p) = self.perm;`: E0507 "cannot move out of `self.perm` which is
      behind a mutable reference"; its help line ("consider borrowing here": `&self.perm`) is E0507
      again, "cannot move out of a shared reference" (`&mut self.perm`: "...of a mutable
      reference"): a `Tracked(p)` pattern always moves. Use `.borrow()`/`.borrow_mut()` (R5).
      With `Tracked(&mut self.perm@)`: "cannot take mutable borrow of ghost-mode place" (`@` is a
      spec copy). With `self.cell.borrow(..)` returned as is: E0308 "mismatched types" (it is a
      &u64; read gives the u64). Building a new full cell with PCell::new(v) and storing it:
      "postcondition not satisfied" on `final(self).cell.id() == old(self).cell.id()`.
    */
    // BEGIN SPEC
    fn get_or_init(&mut self, v: u64) -> (r: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cell.id() == old(self).cell.id(),
            r == (match old(self)@ { Some(x) => x, None => v }),
            final(self)@ == Some(r),
    // END SPEC
    {
        if self.inited {
            self.cell.read(Tracked(self.perm.borrow()))
        } else {
            self.cell.put(Tracked(self.perm.borrow_mut()), v);
            self.inited = true;
            v
        }
    }

    /* SKELETON · take
      As in get_or_init, the permission stays in self.perm and is lent with .borrow_mut() (R5);
      take's ensures (R6) are what you learn about it afterwards.
      1. Branch on the exec flag (R1).                                                          R1
      2. Full: take the value out (R6), which leaves the cell empty; clear the flag; return it
         wrapped in Some.                                                                 R5 → R6
      3. Empty: there is nothing to take; return None.
      Checkpoints (measured on the solution). The stub `None`: "postcondition not satisfied" on
      `r == old(self)@` and on `final(self)@ is None`. Without the `if` (always take):
      "precondition not satisfied" on the take, and "postcondition not satisfied" on
      `r == old(self)@`. Without clearing the flag: "postcondition not satisfied" on
      `final(self).wf()`. Reading instead of taking: "postcondition not satisfied" on
      `final(self).wf()` and on `final(self)@ is None` (read leaves the cell full). Reading and
      then `*self = Lazy::new();`: "postcondition not satisfied" on
      `final(self).cell.id() == old(self).cell.id()`. With `if self.perm@.is_init()`: "cannot call
      function `…is_init` with mode spec", as in get_or_init.
    */
    // BEGIN SPEC
    fn take(&mut self) -> (r: Option<u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cell.id() == old(self).cell.id(),
            r == old(self)@,
            final(self)@ is None,
    // END SPEC
    {
        if self.inited {
            let x = self.cell.take(Tracked(self.perm.borrow_mut()));
            self.inited = false;
            Some(x)
        } else {
            None
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Exec code cannot see perm@, so the flag must carry what the cell calls need: wf says the
    permission is for this cell and `inited` says whether the cell is full (R1). Every fn then
    branches on `inited`, and each branch knows which of put, read and take is allowed.
H2. new: PCell::empty() (R2) and `inited: false`. get_or_init: if inited, read through
    `Tracked(self.perm.borrow())` (R5, R4); else put v through `.borrow_mut()` (R5, R3) and set
    the flag. take: if inited, take through `.borrow_mut()` (R6), clear the flag, return Some;
    else None.
H3. wf:          &&& self.perm@.id() == self.cell.id()
                 &&& self.inited == self.perm@.is_init()
    get_or_init: self.cell.put(Tracked(self.perm.borrow_mut()), v); self.inited = true; v
*/
