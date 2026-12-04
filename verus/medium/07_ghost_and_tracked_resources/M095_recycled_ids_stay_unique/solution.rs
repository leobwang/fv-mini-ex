// M095 | Recycled IDs stay unique | 15-20 min | vstd::resource::set GhostSetAuth and GhostSingleton, insert, agree, delete_singleton, disjoint, learner-written wf, free list
// GOAL
//   An IdPool hands out u64 ids the way a kernel hands out PIDs: `next` is the lowest id never
//   handed out, and `free` is a stack of ids handed back, reused last-in first-out. With each id
//   comes a token: a GhostSingleton<u64> s, a tracked (proof-only, uncopyable) piece of the
//   pool's ghost set authority `auth`. auth@@ (a Set<u64>) is the set of ids held right now; s@
//   is the id the token stands for, and s.id() == pool.id() (a Loc) says it belongs to this pool.
//   A token wrapped in a Tracked (s: Tracked<GhostSingleton<u64>>, as acquire returns it) takes
//   one more `@` to open the wrapper: s@.id() is its pool's Loc and s@@ the id it stands for.
//   Write wf() (yours: every observable result below is frozen, so any wf that new_pool
//   establishes and the functions keep will do), then new_pool, acquire (pop free, else take
//   next; None exactly when free is empty and next == u64::MAX) and release (push the id back,
//   with no run-time check). Last, acquire_unique: acquire while someone still holds a token
//   `held` of the pool, and prove the id handed out is not held@.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};

verus! {

// BEGIN SPEC
struct IdPool {
    next: u64,
    free: Vec<u64>,
    auth: Tracked<GhostSetAuth<u64>>,
}

impl IdPool {
    spec fn id(&self) -> Loc {
        self.auth@.id()
    }
}
// END SPEC

/* SKELETON · wf
  wf() is what acquire and release may assume, and must give back. Design it from what the ghost
  calls need: insert(v) needs v NOT in auth@@ (R4), for a popped id and for next alike. Three
  facts, never with Set::new: one by membership in auth@@ (R1's shape), one by index over free
  (`forall|i: int| 0 <= i < self.free.len() ==> …`), and one with no_duplicates (R2):
  1. every id in auth@@ (held by someone) is below next: so next is never held                    R1
  2. every entry of free is below next, and is not in auth@@: so a popped id is free              R4
  3. no id appears twice in free: so after a pop, the rest of free misses the popped id           R2
  Checkpoints (measured on the solution). Without fact 1: "precondition not satisfied" on the
  insert in acquire's `next` branch, and "postcondition not satisfied" on release's
  `final(pool).wf()`. Without the "not in auth@@" half of fact 2: "precondition not satisfied" on
  the insert in the pop branch (the set version of a missing `if contains_key`), plus release's
  wf. Without fact 3: "postcondition not satisfied" on acquire's `final(pool).wf()`, the tree
  marking `!(… auth.view().to_iset().contains(… free.view().index(i)))`. Stating the set as
  `auth@@ == Set::new(..)`: E0277, "the trait bound `Set<u64>: SpecEq<Option<Set<u64>>>` is not
  satisfied" (Set::new returns an Option here).
*/
impl IdPool {
// BEGIN SPEC
    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& forall|x: u64| #[trigger] self.auth@@.contains(x) ==> x < self.next
        &&& forall|i: int|
            0 <= i < self.free.len() ==> #[trigger] self.free@[i] < self.next && !self.auth@@.contains(
                self.free@[i],
            )
        // WHY: without it, a pop leaves a second copy of the popped id in free, now also held.
        &&& self.free@.no_duplicates()
    }
}

/* SKELETON · new_pool
  1. Make the authority with GhostSetAuth::new(Set::empty()) in a `let tracked` (R3). It returns
     a pair: the authority, and a GhostSubset of the same set, which you may drop.                R3
  2. Build the IdPool literal: next 0, an empty Vec, the authority wrapped as Tracked(..).
  Checkpoint. With GhostSetAuth::dummy() (the stub): "postcondition not satisfied" on `p.wf()`,
  since nothing is known about a dummy's set.
*/
// BEGIN SPEC
fn new_pool() -> (p: IdPool)
    ensures
        p.wf(),
        p.next == 0,
        p.free@ == Seq::<u64>::empty(),
// END SPEC
{
    let tracked (a, _all) = GhostSetAuth::<u64>::new(Set::empty());
    IdPool { next: 0, free: Vec::new(), auth: Tracked(a) }
}

/* SKELETON · acquire
  Outside vstd, auth@@ and s@ are only names: what you know comes from the ensures of the
  GhostSetAuth/GhostSingleton proof fns. Tokens come only from auth.insert(v) (R4), which adds v
  to auth@@ and needs v not in it; wf must supply that. The authority sits in the Tracked field
  pool.auth, behind &mut: change it in place with pool.auth.borrow_mut() (as in M087), on the
  right of a `let tracked`, which is proof code allowed in an exec body.
  1. Pop free (`match pool.free.pop()`). Some(x): by wf, x is not in auth@@. Insert x and return
     it with its token, as Some((x, Tracked(s))).                                                 R4
  2. None: if next == u64::MAX, return None. Otherwise insert next, then add 1 to next, so that
     wf's "held ids are below next" holds again.                                                  R4
  Checkpoints (measured on the solution). Without `pool.next = pool.next + 1;`: "postcondition not
  satisfied" on `final(pool).wf()` (tree: `x < (mut_ref_future(old(pool))).next ✘`) and on the
  clause ending `final(pool).next == old(pool).next + 1`. With `pool.auth@.insert(x)`: no
  verification, "cannot take mutable borrow of ghost-mode place" (`@` is a spec copy). With a plain
  `let s = pool.auth.borrow_mut().insert(x);`: "cannot call function `…::insert` with mode proof".
  With `let Tracked(a) = pool.auth;`: E0507 "cannot move out of `pool.auth` which is behind a
  mutable reference"; its help line ("consider borrowing here": `&pool.auth`) is E0507 again,
  "cannot move out of a shared reference" (`&mut pool.auth`: "…of a mutable reference").
*/
// BEGIN SPEC
fn acquire(pool: &mut IdPool) -> (r: Option<(u64, Tracked<GhostSingleton<u64>>)>)
    requires
        old(pool).wf(),
    ensures
        final(pool).wf(),
        final(pool).id() == old(pool).id(),
        match r {
            Some((x, s)) => s@.id() == old(pool).id() && s@@ == x,
            None => old(pool).free.len() == 0 && old(pool).next == u64::MAX,
        },
        old(pool).free.len() > 0 ==> r is Some && (r->0).0 == old(pool).free@.last()
            && final(pool).free@ == old(pool).free@.drop_last() && final(pool).next == old(pool).next,
        old(pool).free.len() == 0 && old(pool).next < u64::MAX ==> r is Some && (r->0).0 == old(pool).next
            && final(pool).free@ == old(pool).free@ && final(pool).next == old(pool).next + 1,
        old(pool).free.len() == 0 && old(pool).next == u64::MAX ==> r is None
            && final(pool).free@ == old(pool).free@ && final(pool).next == old(pool).next,
// END SPEC
{
    match pool.free.pop() {
        Some(x) => {
            let tracked s = pool.auth.borrow_mut().insert(x);
            Some((x, Tracked(s)))
        },
        None => {
            if pool.next == u64::MAX {
                return None;
            }
            let x = pool.next;
            let tracked s = pool.auth.borrow_mut().insert(x);
            pool.next = pool.next + 1;
            Some((x, Tracked(s)))
        },
    }
}

/* SKELETON · release
  The token s comes back. s@ == id and s.id() == pool.id() are all you know about it: nothing ties
  s to auth@@ until you ask (R5). No run-time "already free?" check is needed: holding s proves id
  is held, and wf then says it is below next and not in free.
  1. In one `proof { }` block, ask s to agree with the authority, lent read-only by
     pool.auth.borrow(): id is in auth@@.                                                         R5
  2. In the same block, hand the token back with pool.auth.borrow_mut().delete_singleton(s):
     id leaves auth@@.                                                                            R6
  3. After the block, push id onto free.
  Checkpoints (measured on the solution). Without the agree: "postcondition not satisfied" on
  `final(pool).wf()`, the tree marking `free.view().index(i) < … next ✘` and
  `free.view().no_duplicates() ✘`. Without the delete_singleton: the same postcondition, tree
  `!(… auth.view().to_iset().contains(… free.view().index(i))) ✘`. With `s.agree(&pool.auth@)`:
  "expression has mode spec, expected mode proof". With the agree after the delete: E0382 "borrow
  of moved value: `s`" (delete_singleton consumed it).
*/
// BEGIN SPEC
fn release(pool: &mut IdPool, id: u64, Tracked(s): Tracked<GhostSingleton<u64>>)
    requires
        old(pool).wf(),
        s.id() == old(pool).id(),
        s@ == id,
    ensures
        final(pool).wf(),
        final(pool).id() == old(pool).id(),
        final(pool).next == old(pool).next,
        final(pool).free@ == old(pool).free@.push(id),
// END SPEC
{
    proof {
        // WHY: agree is the only link from s to auth@@; with it, wf puts id below next and out of free.
        s.agree(pool.auth.borrow());
        pool.auth.borrow_mut().delete_singleton(s);
    }
    pool.free.push(id);
}

/* SKELETON · acquire_unique
  Someone still holds the token `held` of this pool (borrowed: you see it, you do not get it).
  Acquire an id, and show it is not held's id: a recycled id never collides with a live one.
  1. Call acquire(pool) and match on the result. None: return None.
  2. Some((x, s)): s is a Tracked<GhostSingleton<u64>> and held a token of the same set, so they
     stand for different ids. In a `proof { }` block, call disjoint on s through
     s.borrow_mut() (bind the pattern as `mut s`), with held as the other token. Return
     Some((x, s)).                                                                                R7
  (A second way, through wf instead: before the call, agree held with pool.auth.borrow() (R5);
  held@ is then in auth@@, and your wf keeps it off free and below next.)
  Checkpoints (measured on the solution). Without the disjoint: "postcondition not satisfied" on
  the `match r` clause, tree `!(x == old(held).view()) ✘`. With `s@.disjoint(held)`: "cannot take
  mutable borrow of ghost-mode place". Without `mut` in the pattern: E0596 "cannot borrow `s` as
  mutable". With the pattern `Some((x, Tracked(mut s)))`: E0532 "expected tuple struct or tuple
  variant, found struct `Tracked`" (a Tracked pattern works in parameters and `let`, not in a
  `match` arm).
*/
// BEGIN SPEC
fn acquire_unique(
    pool: &mut IdPool,
    Tracked(held): Tracked<&GhostSingleton<u64>>,
) -> (r: Option<(u64, Tracked<GhostSingleton<u64>>)>)
    requires
        old(pool).wf(),
        held.id() == old(pool).id(),
    ensures
        final(pool).wf(),
        final(pool).id() == old(pool).id(),
        match r {
            Some((x, s)) => s@.id() == old(pool).id() && s@@ == x && x != held@,
            None => old(pool).free.len() == 0 && old(pool).next == u64::MAX,
        },
// END SPEC
{
    match acquire(pool) {
        Some((x, mut s)) => {
            // WHY: s and held are two tokens of one set, so they stand for different ids.
            proof {
                s.borrow_mut().disjoint(held);
            }
            Some((x, s))
        },
        None => None,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An id is never both held (in auth@@) and free (in the free stack), and both kinds stay below
    next. wf says that, and the ghost calls move an id between the two: insert (R4) when it is
    handed out, agree then delete_singleton (R5, R6) when it comes back. A fresh token and a live
    one of the same set never carry one id (R7).
H2. wf: a bound on auth@@ by next (R1, as in W1), a bound and "not held" for each index of free
    (by index: what R4 needs for a pop), and no repeats in free (R2). acquire: pop, else take
    next (W1's shape); release: W2's agree-then-delete chain, then the push. acquire_unique:
    acquire, then W3 in the Some arm.
H3. wf:  forall|x: u64| #[trigger] self.auth@@.contains(x) ==> x < self.next,
         forall|i: int| 0 <= i < self.free.len() ==>
             #[trigger] self.free@[i] < self.next && !self.auth@@.contains(self.free@[i]),
         self.free@.no_duplicates()
    acquire: let tracked s = pool.auth.borrow_mut().insert(x);
    release: proof { s.agree(pool.auth.borrow()); pool.auth.borrow_mut().delete_singleton(s); }
    acquire_unique: match acquire(pool) {
        Some((x, mut s)) => { proof { s.borrow_mut().disjoint(held); } Some((x, s)) },
        None => None,
    }
*/
