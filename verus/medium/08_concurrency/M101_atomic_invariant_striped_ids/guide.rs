/* Guide for M101 (Striped ID allocator on a raw atomic).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file verus/medium/08_concurrency/M101_atomic_invariant_striped_ids/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M101` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ids, lanes or tickets).
Assumed: Verus basics (fn, requires/ensures, u64, structs, spec fn, proof { } blocks), Seq (push,
last), Ghost<T> and Tracked<T> in results and patterns (M086), E075 (open_atomic_invariant! around
one atomic operation) and M095 (GhostSetAuth and GhostSingleton).
*/
use vstd::prelude::*;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton, GhostSubset};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// AtomicInvariant<K, V, P> is a shared ghost box. P has a `spec fn inv(k: K, v: V)`; the box has a
// fixed constant k, and its content v satisfies P::inv(k, v) whenever no thread is inside the box.
//
// Gauge: an atomic value that is never above a cap. The constant is (atomic's id, cap), the
// content is just the atomic's permission.
pub struct GaugePred;

impl InvariantPredicate<(int, int), PermissionU64> for GaugePred {
    open spec fn inv(k: (int, int), p: PermissionU64) -> bool {
        &&& p.view().patomic == k.0
        &&& p.view().value <= k.1
    }
}

pub struct Gauge {
    pub at: PAtomicU64,
    pub inv: Tracked<AtomicInvariant<(int, int), PermissionU64, GaugePred>>,
}

// Latest: an atomic value, and a ghost list of everything ever written to it, oldest first. The
// constant is the atomic's id. The content has two parts, so it is a tracked struct: a `tracked`
// field holds a permission or a resource, a `ghost` field a plain mathematical value.
pub tracked struct LatestState {
    pub tracked p: PermissionU64,
    pub ghost log: Seq<u64>,
}

pub struct LatestPred;

impl InvariantPredicate<int, LatestState> for LatestPred {
    open spec fn inv(k: int, st: LatestState) -> bool {
        &&& st.p.view().patomic == k
        &&& st.log.len() > 0
        &&& st.p.view().value == st.log.last()
    }
}

pub struct Latest {
    pub at: PAtomicU64,
    pub inv: Tracked<AtomicInvariant<int, LatestState, LatestPred>>,
}

impl Latest {
    pub open spec fn ok(&self) -> bool {
        self.inv@.constant() == self.at.id()
    }
}

// Prize: an atomic flag, and one tracked gift for the first thread that sets it. The constant is
// (atomic's id, the gift's Loc). While the flag is 0 the gift is still in the box.
pub tracked struct PrizeState {
    pub tracked p: PermissionU64,
    pub tracked gift: Option<GhostSingleton<int>>,
}

pub struct PrizePred;

impl InvariantPredicate<(int, Loc), PrizeState> for PrizePred {
    open spec fn inv(k: (int, Loc), st: PrizeState) -> bool {
        &&& st.p.view().patomic == k.0
        &&& st.p.view().value == 0 ==> st.gift is Some && st.gift->0.id() == k.1
    }
}

pub struct Prize {
    pub at: PAtomicU64,
    pub inv: Tracked<AtomicInvariant<(int, Loc), PrizeState, PrizePred>>,
}

impl Prize {
    pub open spec fn ok(&self) -> bool {
        self.inv@.constant().0 == self.at.id()
    }
}

// ==== Part R ==================================================================================

// R1 · `let (at, Tracked(perm)) = PAtomicU64::new(x);` changes the CONTEXT: at is a new atomic that
// holds x, perm its one permission, and perm.view() says both: patomic == at.id() and value == x.
// at alone is useless in a proof, and Verus knows nothing about its value without perm.
fn r1_new_atomic(x: u64) -> (r: (PAtomicU64, Tracked<PermissionU64>))
    ensures
        r.1@.view().patomic == r.0.id(),
        r.1@.view().value == x,
{
    let (at, Tracked(perm)) = PAtomicU64::new(x);
    // ? assert(perm.view().patomic == at.id() && perm.view().value == x);
    // ? let (at, _) = PAtomicU64::new(x);
    (at, Tracked(perm))
}

// R2 · `let tracked inv = AtomicInvariant::new(k, v, ns);` moves the content v into a new box with
// constant k. It adds the GOAL P::inv(k, v), and then the CONTEXT has inv.constant() == k. (P comes
// from the type that inv must have.) k is ghost: it may hold ints and ids. ns is an int, the
// namespace: it matters only if one box is opened inside another, so here any int will do.
fn r2_new_box(x: u64) -> (g: Gauge)
    ensures
        g.inv@.constant() == (g.at.id(), 100int),
{
    let mut y = x;
    if y > 100 { y = 100; }  // ◀ R2
    let (at, Tracked(perm)) = PAtomicU64::new(y);
    let ghost k = (at.id(), 100int);
    // ? let ghost k = (at.id(), 200int);
    // ? assert(GaugePred::inv(k, perm));
    let tracked inv = AtomicInvariant::new(k, perm, 7);
    Gauge { at, inv: Tracked(inv) }
}

// R3 · `open_atomic_invariant!(x.inv.borrow() => st => { … })` when the content has several parts.
// CONTEXT: inside the block st is the content, yours to change, and P::inv(k, st) is known. The
// GOAL at the end of the block is P::inv(k, st) again, for the changed st. The one atomic operation
// changes the value; the other parts must follow in the same block, in `proof { }` (a ghost field
// is assigned with `=`). Other threads see the whole block as one step. After the block nothing is
// known about the atomic's value, only about what you carried out, here in old and before.
// The error at the end of a block does not say which part of inv fails. The last assert repeats
// the goal, and its ✔/✘ tree does.
fn r3_set(x: &Latest, v: u64) -> (r: (u64, Ghost<Seq<u64>>))
    requires
        x.ok(),
    ensures
        r.1@.len() > 0,
        r.0 == r.1@.last(),
{
    let mut old: u64 = 0;
    let ghost mut before: Seq<u64> = seq![1];
    open_atomic_invariant!(x.inv.borrow() => st => {
        old = x.at.swap(Tracked(&mut st.p), v);  // ◀ R3
        // ? assert(st.p.view().value == st.log.last());
        proof {
            before = st.log;  // ◀ R3
            st.log = st.log.push(v);  // ◀ R3
        }
        assert(LatestPred::inv(x.inv@.constant(), st));
        // ? let again = x.at.load(Tracked(&st.p));
    });
    (old, Ghost(before))
}

// R4 · a TRACKED value leaves the block like any other result: declare it before the block with
// `let tracked`, assign it inside in `proof { }`, use it afterwards. The CONTEXT keeps what was
// known about it. A tracked value cannot be copied, so it is then gone from the content, and the GOAL at
// the end of the block must hold without it. Here the flag is 1 by then, so no gift is needed.
// (`opt.tracked_take()` moves the value out of an Option that is Some and leaves None.)
fn r4_claim(x: &Prize) -> (r: (bool, Tracked<Option<GhostSingleton<int>>>))
    requires
        x.ok(),
    ensures
        r.0 ==> r.1@ is Some && r.1@->0.id() == x.inv@.constant().1,
{
    let mut was: u64 = 1;
    let tracked mut got: Option<GhostSingleton<int>> = None;
    open_atomic_invariant!(x.inv.borrow() => st => {
        was = x.at.swap(Tracked(&mut st.p), 1);
        proof {
            if was == 0 {
                // ? assert(st.gift is Some);
                got = Some(st.gift.tracked_take());  // ◀ R4
            }
        }
        // ? assert(was == 0 ==> st.gift is None);
    });
    (was == 0, Tracked(got))
}

// R5 · `let tracked s = used.insert(top);` changes the CONTEXT: used@ has the new element top, and s
// is the only receipt for it (s@ == top, s.id() == used.id()). It has the GOAL that top is not in
// used@ yet: a second receipt for the same value cannot be made. A rule for the whole set, "exactly
// the numbers below top", supplies that for the next number, and after the insert the same rule
// holds for top + 1.
proof fn r5_insert(tracked used: &mut GhostSetAuth<int>, top: int) -> (tracked s: GhostSingleton<
    int,
>)
    requires
        10 <= top,
        forall|x: int| #[trigger] old(used)@.contains(x) <==> 10 <= x < top,  // ◀ R5
    ensures
        s.id() == old(used).id(),
        s@ == top,
        final(used).id() == old(used).id(),
        forall|x: int| #[trigger] final(used)@.contains(x) <==> 10 <= x < top + 1,
{
    // ? assert(!used@.contains(top));
    let tracked s = used.insert(top);
    // ? let tracked twice = used.insert(top);
    s
}

// R6 · `pot.combine_singleton(coin);` moves the tracked coin into the pot, a GhostSubset, which owns
// any number of elements of one ghost set. It has the GOAL that both belong to the same set
// (pot.id() == coin.id()). CONTEXT: pot@ has the new element coin@, and it was not there before, since
// nobody else can own the coin's element. So pot@.len() goes up by exactly one. The coin is used
// up: a second pot, or a second count, needs a second coin.
proof fn r6_put_in(tracked pot: &mut GhostSubset<nat>, tracked coin: GhostSingleton<nat>)
    requires
        old(pot).id() == coin.id(),
    ensures
        final(pot).id() == old(pot).id(),
        final(pot)@.len() == old(pot)@.len() + 1,
{
    // ? assert(!pot@.contains(coin@));
    pot.combine_singleton(coin);  // ◀ R6
    // ? assert(!old(pot)@.contains(coin@) && pot@.contains(coin@));
    // ? pot.combine_singleton(coin);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R5 with a content of several parts: make the atomic, then a ghost set and one
// receipt from it, put perm and the receipt into the tracked struct, and make the box. The struct is
// built with `let tracked`. The constant names the parts by their ids: at.id() and auth.id().
// GhostSetAuth::new gives a pair: the authority, and a GhostSubset that owns every element the set
// starts with, here none. Both have the same id. Name a half `_…` if you do not need it.
fn w1_new_prize() -> (x: Prize)
    ensures
        x.ok(),
{
    let (at, Tracked(perm)) = PAtomicU64::new(0);
    let tracked (mut auth, _all) = GhostSetAuth::<int>::new(Set::empty());
    // ? assert(_all.id() == auth.id() && _all@.len() == 0);
    let tracked mut gift: Option<GhostSingleton<int>> = None;
    proof { gift = Some(auth.insert(7)); }  // ◀ W1
    let tracked st = PrizeState { p: perm, gift };
    // ? let tracked (auth, _) = GhostSetAuth::<int>::new(Set::empty());
    let ghost k = (at.id(), auth.id());
    // ? assert(PrizePred::inv(k, st));
    let tracked inv = AtomicInvariant::new(k, st, 7);
    Prize { at, inv: Tracked(inv) }
}

} // verus!
