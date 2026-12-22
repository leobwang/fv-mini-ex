// M101 | Striped ID allocator on a raw atomic | 10-15 min | PAtomicU64/PermissionU64, AtomicInvariant::new, open_atomic_invariant!, several ghost pieces in one invariant, receipts from a GhostSetAuth, Arc and spawn
// GOAL
//   An ID allocator split into 4 stripes, called lanes, so that threads need not share one counter.
//   Lane number `lane` (0 to 3) is one atomic u64 that starts at `lane` and moves up by 4, wrapping
//   at 2^64. So its ids are lane, lane + 4, lane + 8, ..., and two lanes never hand out the same id.
//   id_at(lane, n) is a lane's id number n, counted from 0.
//   "Raw" atomic: vstd keeps the number and the proof about it apart. at: PAtomicU64 holds the
//   number; perm: PermissionU64 is a tracked permission that every operation on at needs
//   (perm.view().value is the number, perm.view().patomic the id of the atomic it belongs to). All
//   threads need perm, so it lives in an AtomicInvariant, a ghost box that threads can share. The
//   box has a fixed ghost value, its constant (here a LaneKey), and its content (here a LaneState)
//   satisfies LanePred::inv(constant, content) whenever no thread is inside the box.
//   The content also holds the ghost set `issued` of the numbers n used so far. Each id comes with a
//   receipt, the GhostSingleton<nat> r with r@ == n and r.id() == loc, the Loc (vstd's name for one
//   ghost resource) of this lane's set. No two receipts of one lane have the same n.
//   Implement new_lane (make the atomic, the set and the box) and alloc_id (take the next id).
//   Given after them: repeats_are_far_apart (a lane repeats an id only 2^62 numbers later) and
//   two_lanes (ids taken by two threads on two lanes differ).
//   A plain load instead of the add fails: the next call would need the same receipt again. One
//   wrong solution does verify: a load, plus ghost code that uses up 2^62 numbers on every call.
//   Memory model: sequentially consistent. Safety only: nothing says that a call returns.
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton};
use vstd::thread::spawn;

verus! {

// BEGIN SPEC
// The id number n of a lane, counted from 0. The atomic wraps at 2^64, and so does this.
pub open spec fn id_at(lane: int, n: nat) -> int {
    (lane + 4 * n) % 0x1_0000_0000_0000_0000
}

// The box's constant: which atomic, which lane, and the Loc of the lane's set of numbers.
pub ghost struct LaneKey {
    pub atomic: int,
    pub lane: int,
    pub loc: Loc,
}

// The box's content: the atomic's permission, the numbers used so far, and the next number.
pub tracked struct LaneState {
    pub tracked perm: PermissionU64,
    pub tracked issued: GhostSetAuth<nat>,
    pub ghost next: nat,
}

pub struct LanePred;

impl InvariantPredicate<LaneKey, LaneState> for LanePred {
    open spec fn inv(k: LaneKey, st: LaneState) -> bool {
        &&& st.perm.view().patomic == k.atomic
        &&& st.perm.view().value == id_at(k.lane, st.next)
        &&& st.issued.id() == k.loc
        &&& forall|n: nat| #[trigger] st.issued@.contains(n) <==> n < st.next
    }
}

pub struct Lane {
    pub at: PAtomicU64,
    pub inv: Tracked<AtomicInvariant<LaneKey, LaneState, LanePred>>,
}

impl Lane {
    pub open spec fn key(&self) -> LaneKey {
        self.inv@.constant()
    }

    pub open spec fn wf(&self) -> bool {
        self.key().atomic == self.at.id() && 0 <= self.key().lane < 4
    }
}
// END SPEC

/* SKELETON · new_lane
  1. Make the atomic with its first id in it. You get the exec part and its permission.        R1
  2. Make the lane's set of numbers, empty: GhostSetAuth::new(Set::empty()) in a `let tracked`
     gives a pair, and you need only its first half, the authority.                            W1
  3. Choose the constant (a LaneKey, `let ghost`): the id of the atomic, the lane, the id of
     the set. It must fit wf, the ensures, and inv.                                        R2, W1
  4. Put the permission, the set and the next number into a LaneState (`let tracked`).         W1
  5. Make the box from the constant, the content and a namespace (any int, say 101), and
     return the Lane, with the box wrapped as Tracked(..).                                     R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With the atomic starting at 0, with next: 1, or with an id from a second set as loc:
  "precondition not satisfied" at AtomicInvariant::new. To see which part of inv fails, write
  `assert(LanePred::inv(k, st));` just above it (k is your constant, st your content).
  With lane: 0 in the constant: the same error, and "postcondition not satisfied" on
  `s.key().lane == lane`. With lane: lane: E0308 "mismatched types" (it must be an int).
*/
// BEGIN SPEC
fn new_lane(lane: u64) -> (s: Lane)
    requires
        lane < 4,
    ensures
        s.wf(),
        s.key().lane == lane,
// END SPEC
{
    let (at, Tracked(perm)) = PAtomicU64::new(lane);
    let tracked (issued, _) = GhostSetAuth::<nat>::new(Set::empty());
    let ghost k = LaneKey { atomic: at.id(), lane: lane as int, loc: issued.id() };
    let tracked st = LaneState { perm, issued, next: 0 };
    let tracked inv = AtomicInvariant::new(k, st, 101);
    Lane { at, inv: Tracked(inv) }
}

/* SKELETON · alloc_id
  1. Before the block, declare the two results: the id (`let`) and the receipt
     (`let tracked`).                                                                          R4
  2. Open the box: open_atomic_invariant!(s.inv.borrow() => st => { .. }). In the block, st is
     the LaneState, and inv is known for it.                                                   R3
  3. In the block, one atomic operation on s.at with &mut st.perm: add 4, wrapping. It returns
     the previous number, which is your id: id_at(lane, st.next), by inv.                      R3
  4. In the same block, in `proof { }`: insert the number of this id into st.issued, which
     gives the receipt, and move st.next up by one. The insert needs a number that is not in
     the set yet, and inv says which one that is.                                          R4, R5
  5. After the block, return the id and the receipt, wrapped as Tracked(..).                   R4
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With a load instead of the add, with 1 instead of 4, or without the change of st.next: "Cannot
  show invariant holds at end of block". To see which part of inv fails, write
  `proof { assert(LanePred::inv(s.key(), st)); }` as the last line of the block.
  With fetch_add (not wrapping): "precondition not satisfied", since nothing bounds the number.
  With st.next moved first, and then st.next inserted: the same error at the end of the block, and
  "postcondition not satisfied" on the clause about r.0. Without the insert: E0381 "used binding
  `receipt` isn't initialized" (receipt is your name for it).
  With step 4 in a second block of its own: the "Cannot show invariant" error on both blocks.
*/
// BEGIN SPEC
fn alloc_id(s: &Lane) -> (r: (u64, Tracked<GhostSingleton<nat>>))
    requires
        s.wf(),
    ensures
        r.1@.id() == s.key().loc,
        r.0 == id_at(s.key().lane, r.1@@),
// END SPEC
{
    let id;
    let tracked receipt;
    open_atomic_invariant!(s.inv.borrow() => st => {
        id = s.at.fetch_add_wrapping(Tracked(&mut st.perm), 4);
        // WHY: the id, its receipt and the new next must change in one step, inside one block.
        proof {
            receipt = st.issued.insert(st.next);
            st.next = st.next + 1;
        }
    });
    (id, Tracked(receipt))
}

// Given: what the receipts buy. Two receipts of one lane have different numbers, so an id comes
// back only when the atomic has wrapped around, 2^64 / 4 numbers later.
// BEGIN SPEC
proof fn repeats_are_far_apart(
    lane: int,
    tracked a: &mut GhostSingleton<nat>,
    tracked b: &GhostSingleton<nat>,
)
    requires
        old(a).id() == b.id(),
    ensures
        id_at(lane, old(a)@) == id_at(lane, b@) ==> old(a)@ - b@ >= 0x4000_0000_0000_0000 || b@
            - old(a)@ >= 0x4000_0000_0000_0000,
{
    a.disjoint(b);
}

// Given: two threads take one id each, on lanes 1 and 2. An Arc is a shared pointer that can be
// moved into a thread. None means that a thread failed: then nothing is known.
fn two_lanes() -> (r: Option<(u64, u64)>)
    ensures
        r matches Some((x, y)) ==> x != y,
{
    let one = Arc::new(new_lane(1));
    let two = Arc::new(new_lane(2));
    let h1 = spawn(
        move || -> (x: u64)
            ensures
                x % 4 == 1,
        { alloc_id(&*one).0 },
    );
    let h2 = spawn(
        move || -> (y: u64)
            ensures
                y % 4 == 2,
        { alloc_id(&*two).0 },
    );
    match (h1.join(), h2.join()) {
        (Ok(x), Ok(y)) => Some((x, y)),
        _ => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv must hold for the content when the box is made (R2), and again at the end of every block
    that opens it (R3). So new_lane picks a content for which it is true, and alloc_id changes all
    parts of the content in one block.
H2. new_lane: no number is used yet, so the set is empty, next is 0, and the atomic holds
    id_at(lane, 0), which is lane. Build it as in W1. alloc_id: fetch_add_wrapping by 4 (R3), then
    in `proof { }` insert st.next and add 1 to it (R5); the receipt leaves the block as in R4.
H3. new_lane: let ghost k = LaneKey { atomic: at.id(), lane: lane as int, loc: issued.id() };
              let tracked st = LaneState { perm, issued, next: 0 };
              let tracked inv = AtomicInvariant::new(k, st, 101);
    alloc_id: id = s.at.fetch_add_wrapping(Tracked(&mut st.perm), 4);
              proof { receipt = st.issued.insert(st.next); st.next = st.next + 1; }
*/
