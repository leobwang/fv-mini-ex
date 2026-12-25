// H045 | RefCell borrow flags with permissions and reader tokens | 1-2 h | Tracked<Option<PointsTo>> take/put/tracked_borrow, GhostMapAuth reader tokens (insert, agree, delete_points_to), fresh keys from a ghost counter, dom().len() as a count, tracked &self lemma, learner-written wf
// GOAL
//   std::cell::RefCell<u64> checks borrows at run time: any number of readers, or one writer,
//   never both. This RefCellU64 makes each borrow a tracked (proof-only, uncopyable) value you
//   hold. The value sits in cell: PCell<u64> (vstd::cell::pcell, always holds a value); reading
//   or writing it needs its permission, a PointsTo<u64> p with p.id() == cell.id() and contents
//   *p.value(). While no writer is active, perm holds the permission and value() is its
//   contents. try_borrow_mut hands the permission out (writing becomes true); release_mut takes
//   one back. A reader gets a ReadTok, a GhostPointsTo<nat, ()> of the ghost authority rauth
//   (a GhostMapAuth<nat, ()>, whose rauth@@.dom() is the set of live reader keys), named by
//   rid() (a Loc). readers: u64 is the exec reader count; next_key is a ghost counter for fresh
//   keys. Write wf() (stub: true) and the seven functions. wf is yours, but new must establish
//   it and every other ensures is frozen. read and clone_borrow do not look at writing: the
//   token they are shown must prove that no writer is active. old(self)/final(self) are self at
//   the start and at the return.
//   The check does not see whether clone_borrow looks at writing: a body that also tests the flag, or
//   calls try_borrow, passes too. It still needs the token to prove that the test cannot fail.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and each function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use vstd::resource::Loc;

verus! {

/* SKELETON · wf
  wf() is all that every function knows about self, and new must make it true. One clause per
  role, joined with &&& (the formulas are yours):
    1. the writer flag tells the truth: writing exactly when perm holds no permission (M089).
    2. a held permission is the cell's: its id is cell.id().
    3. the exec count tells the truth: readers is the number of live reader keys,
       rauth@@.dom().len().                                                                     R2
    4. every live key is below next_key, so next_key is a fresh key.                            R1
    5. readers and a writer exclude each other: some readers means no writer.
  Clauses 3 and 5 are what turn a token into "no writer" (R3, R5).
  Checkpoints (measured with the solution's functions). With the stub's true: "postcondition
  not satisfied" on all three ensures of lemma_token_live; "precondition not satisfied" at
  add_reader's insert, at read's `self.cell.read(..)` line and at try_borrow_mut's tracked_take;
  "possible arithmetic underflow/overflow" on release's `self.readers - 1`; "postcondition not
  satisfied" on try_borrow_mut's `r is Some ==>` clause. Without clause 1: lemma_token_live's
  `self.perm@ is Some`, the precondition of try_borrow_mut's tracked_take, and its
  `r is Some ==>` clause. Without clause 2: "precondition not satisfied" at read's
  `self.cell.read(..)` line, and "postcondition not satisfied" on try_borrow_mut's
  `r is Some ==>` clause (✘ `r.0.id() == … cid()`). Without clause 3: lemma_token_live's
  `self.readers > 0` and `!self.writing`, and the underflow in release. Without clause 4:
  "precondition not satisfied" at add_reader's insert, and "postcondition not satisfied" on
  add_reader's `final(self).wf()`. Without clause 5: lemma_token_live's `!self.writing` and
  `self.perm@ is Some`.
*/
// BEGIN SPEC
type ReadTok = GhostPointsTo<nat, ()>;

struct RefCellU64 {
    cell: PCell<u64>,
    perm: Tracked<Option<PointsTo<u64>>>,
    readers: u64,
    writing: bool,
    rauth: Tracked<GhostMapAuth<nat, ()>>,
    next_key: Ghost<nat>,
}

impl RefCellU64 {
    spec fn rid(&self) -> Loc {
        self.rauth@.id()
    }

    spec fn cid(&self) -> CellId {
        self.cell.id()
    }

    spec fn value(&self) -> u64 {
        *self.perm@->0.value()
    }

    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& self.writing <==> self.perm@ is None
        &&& self.perm@ is Some ==> self.perm@->0.id() == self.cell.id()
        &&& self.rauth@@.dom().len() == self.readers
        &&& forall|k: nat| #[trigger] self.rauth@@.contains_key(k) ==> k < self.next_key@
        &&& self.readers > 0 ==> !self.writing
    }

    /* SKELETON · new
      Nothing exists yet, so everything is owned here. GhostMapAuth::dummy() (the stub's) gives
      an authority whose map nothing is known about.
      1. Make the cell and its permission with PCell::new (E097 R4).
      2. In a `let tracked`, make an authority over the empty map, Map::empty(), with
         GhostMapAuth::<nat, ()>::new (M094 R2); bind its submap to `_all` and let it drop.
      3. Build the struct: the permission in perm as Tracked(Some(p)) (M089 R2), no readers, no
         writer, the authority as Tracked(..); next_key may start at 0.
      Checkpoints (measured on the solution). The stub (perm None, a dummy authority):
      "postcondition not satisfied" on `r.wf()` (✘ `r.writing == r.perm is None`) and on
      `r.value() == v`.
    */
    // BEGIN SPEC
    fn new(v: u64) -> (r: Self)
        ensures
            r.wf(),
            r.value() == v,
            r.readers == 0,
            !r.writing,
    // END SPEC
    {
        let (cell, Tracked(p)) = PCell::new(v);
        let tracked (auth, _all) = GhostMapAuth::<nat, ()>::new(Map::empty());
        RefCellU64 {
            cell,
            perm: Tracked(Some(p)),
            readers: 0,
            writing: false,
            rauth: Tracked(auth),
            next_key: Ghost(0),
        }
    }

    /* SKELETON · try_borrow
      About rauth only the ensures of the GhostMapAuth proof fns are known (insert: M094 R4;
      agree: R3; delete_points_to: R4). It sits in a Tracked field behind &mut self: change it
      in place through .borrow_mut(), never by moving it out.
      1. Refuse (None) while a writer is active.
      2. Otherwise return what the milestone add_reader returns. Its body:
         a. Refuse (None) at u64::MAX, where the count's `+ 1` would overflow.
         b. In a `let tracked`, insert the key next_key into the authority (M094 R4): wf's key
            clause makes it fresh (R1). The new points-to is the token.                         R1
         c. Move next_key on by one, and count the reader: the live keys grew by one (R2).      R2
         d. Return the token as Some(Tracked(..)).
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      the add_reader call. Without 2a: "possible arithmetic underflow/overflow" on
      `self.readers + 1`. Without moving next_key on: "postcondition not satisfied" on
      add_reader's `final(self).wf()` (✘ on `k < … next_key`). Without counting:
      "postcondition not satisfied" on add_reader's `final(self).wf()` (✘ on
      `….rauth.view().dom().len() == ….readers`) and on its `r is Some ==> …` clause. A key
      that is not fresh (`self.readers as nat`): "precondition not satisfied" at the insert, and
      "postcondition not satisfied" on add_reader's `final(self).wf()` (no ✘ tree printed).
      `self.rauth@.insert(..)`: "cannot take mutable borrow of ghost-mode place" (`@` is a spec
      copy). `let tok = self.rauth.borrow_mut().insert(..);` (a plain let): "cannot call
      function `…::insert` with mode proof".
    */
    // BEGIN SPEC
    fn try_borrow(&mut self) -> (r: Option<Tracked<ReadTok>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).writing == old(self).writing,
            final(self).value() == old(self).value(),
            r is None <==> (old(self).writing || old(self).readers == u64::MAX),
            r is None ==> final(self).readers == old(self).readers,
            r is Some ==> r->0@.id() == old(self).rid() && final(self).readers == old(self).readers + 1,
    // END SPEC
    {
        if self.writing {
            return None;
        }
        self.add_reader()
    }

    /* SKELETON · clone_borrow
      Like Ref::clone: a reader who already holds tok asks for a second token. The frozen ensures
      refuses only at u64::MAX, never because of a writer: tok proves there is none, but only
      through wf (R3, R5), since nothing links tok to the flags before agree.
      1. In a `proof { }` block, call the milestone lemma_token_live on self with tok. Its body
         is R3's agree on self.rauth.borrow(); its receiver is `tracked &self` (R5). Afterwards
         readers > 0, there is no writer, and perm holds the permission.                   R3 → R5
      2. Then return what add_reader returns.
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      the add_reader call (its `!old(self).writing`). Testing `self.writing` instead and
      returning None: "postcondition not satisfied" on `r is None <==> old(self).readers ==
      u64::MAX`.
    */
    // BEGIN SPEC
    fn clone_borrow(&mut self, Tracked(tok): Tracked<&ReadTok>) -> (r: Option<Tracked<ReadTok>>)
        requires
            old(self).wf(),
            tok.id() == old(self).rid(),
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).writing == old(self).writing,
            final(self).value() == old(self).value(),
            r is None <==> old(self).readers == u64::MAX,
            r is None ==> final(self).readers == old(self).readers,
            r is Some ==> r->0@.id() == old(self).rid() && final(self).readers == old(self).readers + 1,
    // END SPEC
    {
        proof {
            self.lemma_token_live(tok);
        }
        self.add_reader()
    }

    /* SKELETON · read
      self is shared (&self) and tok is lent. The permission sits inside the Option in the
      Tracked field perm: a borrowed struct cannot give it up, but it can lend it.
      1. In a `proof { }` block, lemma_token_live(tok) (R5): now perm is known to be Some.       R5
      2. Read the cell with the permission lent out of the Option: self.perm.borrow() lends the
         Option, and tracked_borrow() the permission inside it (R6).                             R6
      Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" at
      the read line (tracked_borrow needs `is Some`). The lemma call outside `proof { }`:
      "cannot call function `…::lemma_token_live` with mode proof". `let Tracked(o) = self.perm;`:
      E0507 "cannot move out of `self.perm` which is behind a shared reference", and rustc's
      help ("consider borrowing here": `&self.perm`) is E0507 again, "cannot move out of a
      shared reference". `self.perm@.tracked_borrow()`: "expression has mode spec, expected
      mode proof" (`@` is a spec copy).
    */
    // BEGIN SPEC
    fn read(&self, Tracked(tok): Tracked<&ReadTok>) -> (x: u64)
        requires
            self.wf(),
            tok.id() == self.rid(),
        ensures
            x == self.value(),
    // END SPEC
    {
        proof {
            self.lemma_token_live(tok);
        }
        self.cell.read(Tracked(self.perm.borrow().tracked_borrow()))
    }

    /* SKELETON · release
      tok is owned here and comes back: it must go into the authority, or it is dropped
      silently and the count no longer matches. rauth changes in place through .borrow_mut().
      1. In a `proof { }` block, agree tok with self.rauth.borrow() (R3): its key is live, so the
         count is positive and `self.readers - 1` cannot underflow.                             R3
      2. In the same block, hand tok back with delete_points_to (R4): the live keys lose tok's
         key, and their count drops by one.                                                     R4
      3. Decrement readers (no runtime check: steps 1–2 prove it is safe).
      Checkpoints (measured on the solution). Without step 1: "possible arithmetic
      underflow/overflow" on `self.readers - 1` and "postcondition not satisfied" on
      `final(self).wf()`. Without step 2: "postcondition not satisfied" on `final(self).wf()`
      (✘ on `….rauth.view().dom().len() == ….readers`): tok was dropped silently. agree after
      delete_points_to: E0382 "borrow of moved value: `tok`". `self.rauth@.delete_points_to(tok)`:
      "cannot take mutable borrow of ghost-mode place". `let Tracked(a) = self.rauth;`: E0507
      "cannot move out of `self.rauth` which is behind a mutable reference", and rustc's help
      ("consider borrowing here": `&self.rauth`) is E0507 again, "cannot move out of a shared
      reference" (`&mut self.rauth`: "…of a mutable reference").
    */
    // BEGIN SPEC
    fn release(&mut self, Tracked(tok): Tracked<ReadTok>)
        requires
            old(self).wf(),
            tok.id() == old(self).rid(),
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).writing == old(self).writing,
            final(self).value() == old(self).value(),
            final(self).readers == old(self).readers - 1,
    // END SPEC
    {
        proof {
            tok.agree(self.rauth.borrow());
            self.rauth.borrow_mut().delete_points_to(tok);
        }
        self.readers = self.readers - 1;
    }

    /* SKELETON · try_borrow_mut
      The permission sits in the Tracked field perm behind &mut self; tracked_take moves it out
      of the Option and leaves None (M089 R3).
      1. Refuse (None) when there are readers or a writer.
      2. Otherwise take the permission out of perm, set writing (wf: writing iff perm is None),
         and return the permission as Some(Tracked(..)).
      Checkpoints (measured on the solution). Without the readers test: "postcondition not
      satisfied" on `final(self).wf()` (✘ on `!….writing`) and on `r is Some <==> (…)`.
      Without the writing test: "precondition not satisfied" at the tracked_take, and
      "postcondition not satisfied" on `r is Some <==> (…)`. Without `self.writing = true`:
      "postcondition not satisfied" on `final(self).wf()` and on the `r is Some ==>` clause.
    */
    // BEGIN SPEC
    fn try_borrow_mut(&mut self) -> (r: Option<Tracked<PointsTo<u64>>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).readers == old(self).readers,
            r is Some <==> (old(self).readers == 0 && !old(self).writing),
            r is Some ==> final(self).writing && r->0@.id() == old(self).cid()
                && *r->0@.value() == old(self).value(),
            r is None ==> final(self).writing == old(self).writing
                && final(self).value() == old(self).value(),
    // END SPEC
    {
        if self.readers != 0 || self.writing {
            return None;
        }
        let tracked p = self.perm.borrow_mut().tracked_take();
        self.writing = true;
        Some(Tracked(p))
    }

    /* SKELETON · release_mut
      p is owned here. wf wants a permission back in perm, and no code can make one, so it must
      be p (M089 R2).
      1. Put p into perm as Tracked(Some(p)), and clear writing.
      Checkpoints (measured on the solution). Without the put: "postcondition not satisfied" on
      `final(self).wf()` and on `final(self).value() == *p.value()` (p is dropped silently).
      Without clearing writing: the same on `final(self).wf()` and on `!final(self).writing`.
      `self.perm@ = Some(p);`: "cannot access proof-mode place in executable context".
    */
    // BEGIN SPEC
    fn release_mut(&mut self, Tracked(p): Tracked<PointsTo<u64>>)
        requires
            old(self).wf(),
            old(self).writing,
            p.id() == old(self).cid(),
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).readers == old(self).readers,
            !final(self).writing,
            final(self).value() == *p.value(),
    // END SPEC
    {
        self.perm = Tracked(Some(p));
        self.writing = false;
    }

    // MILESTONE (optional: change or delete)
    // A reader token of this RefCell proves that it has readers, so no writer, so perm holds
    // the permission. (R3: agree; R5: a lemma whose receiver is tracked.)
    proof fn lemma_token_live(tracked &self, tracked tok: &ReadTok)
        requires
            self.wf(),
            tok.id() == self.rid(),
        ensures
            self.readers > 0,
            !self.writing,
            self.perm@ is Some,
    {
        tok.agree(self.rauth.borrow());
    }

    // MILESTONE (optional: change or delete)
    // The shared half of try_borrow and clone_borrow: with no writer, mint a token under a
    // fresh key and count it, unless the count is at u64::MAX. (R1: fresh keys; R2: counting.)
    fn add_reader(&mut self) -> (r: Option<Tracked<ReadTok>>)
        requires
            old(self).wf(),
            !old(self).writing,
        ensures
            final(self).wf(),
            final(self).rid() == old(self).rid(),
            final(self).cid() == old(self).cid(),
            final(self).writing == old(self).writing,
            final(self).value() == old(self).value(),
            r is None <==> old(self).readers == u64::MAX,
            r is None ==> final(self).readers == old(self).readers,
            r is Some ==> r->0@.id() == old(self).rid() && final(self).readers == old(self).readers + 1,
    {
        if self.readers == u64::MAX {
            return None;
        }
        let tracked tok = self.rauth.borrow_mut().insert(self.next_key@, ());
        self.next_key = Ghost(self.next_key@ + 1);
        self.readers = self.readers + 1;
        Some(Tracked(tok))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The runtime flag becomes a counting fact: every reader token is a live key of rauth, and wf
    says readers counts those keys (R2) and that readers and a writer exclude each other. So a
    token proves readers > 0 (R3), hence no writer, hence the permission is home: that is
    lemma_token_live (R5), and read and clone_borrow need nothing else. Fresh keys come from
    next_key (R1).
H2. wf: writing <==> perm is None; a held permission has the cell's id; dom().len() == readers;
    every live key < next_key; readers > 0 ==> !writing. add_reader: insert next_key, bump
    next_key, count up. release: agree, then delete_points_to, then count down (R3, R4;
    W2 does both halves on a ticket book).
    read: the lemma, then read through self.perm.borrow().tracked_borrow() (R6; W1 is the same
    chain on a shed). try_borrow_mut / release_mut: M089's take and put, plus the flag.
H3. wf:       &&& self.rauth@@.dom().len() == self.readers
              &&& forall|k: nat| #[trigger] self.rauth@@.contains_key(k) ==> k < self.next_key@
              &&& self.readers > 0 ==> !self.writing   (plus the two perm clauses)
    add_reader: let tracked tok = self.rauth.borrow_mut().insert(self.next_key@, ());
    release:  proof { tok.agree(self.rauth.borrow());
                      self.rauth.borrow_mut().delete_points_to(tok); }
    read:     proof { self.lemma_token_live(tok); }
              self.cell.read(Tracked(self.perm.borrow().tracked_borrow()))
*/
