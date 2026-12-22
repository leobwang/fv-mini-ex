// M101 | Striped ID allocator on a raw atomic | 10-15 min | PAtomicU64/PermissionU64, AtomicInvariant::new, open_atomic_invariant!, several ghost pieces in one invariant, receipts and tickets from GhostSetAuth, Arc and spawn
// GOAL
//   An ID allocator split into 4 stripes, called lanes, so that threads need not share one counter.
//   Lane number `lane` (0 to 3) is one atomic u64 that starts at `lane` and moves up by 4, wrapping
//   at 2^64. So its ids are lane, lane + 4, lane + 8, ..., and two lanes never hand out the same id.
//   id_at(lane, n) is the lane's id with index n, counted from 0.
//   "Raw" atomic: vstd keeps the value and the proof about it apart. at: PAtomicU64 holds the
//   value; perm: PermissionU64 is a tracked permission that every operation on at needs
//   (perm.view().value is the value, perm.view().patomic the id of the atomic it belongs to). All
//   threads need perm, so it lives in an AtomicInvariant, a ghost box that threads can share. The
//   box has a fixed ghost value, its constant (here a LaneKey), and its content (here a LaneState)
//   satisfies LanePred::inv(constant, content) whenever no thread is inside the box.
//   Two ghost sets, each named by its Loc (vstd's name for one ghost resource), control the ids:
//   - Tickets. A call of alloc_id uses up one ticket t, a tracked GhostSingleton<int>. Only the
//     owner of the lane's ticket desk can make tickets, any number of them. The box keeps the used
//     ones in `spent`, and `next`, the index of the next id, is how many there are. So each call
//     moves the lane by exactly one id: none is skipped, and none comes back before the wrap.
//   - Receipts. Each id comes with a receipt, a GhostSingleton<nat>, for its index n. No two
//     receipts of one lane have the same n. In the ensures of alloc_id, r.1 is a Tracked wrapper:
//     r.1@ is the receipt in it, and r.1@@ the receipt's index n.
//   Implement new_lane (make the atomic, the two sets and the box; return the lane and its desk)
//   and alloc_id (take the next id).
//   Given after them: repeats_are_far_apart (equal ids of a lane are at least 2^62 indexes apart)
//   and two_lanes (ids taken by two threads on two lanes differ).
//   Memory model: sequentially consistent. Safety only: nothing says that a call returns.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::sync::Arc;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};
use vstd::resource::Loc;
use vstd::resource::set::{GhostSetAuth, GhostSingleton, GhostSubset};
use vstd::thread::spawn;

verus! {

// BEGIN SPEC
// The id with index n of a lane, counted from 0. The atomic wraps at 2^64, and so does this.
pub open spec fn id_at(lane: int, n: nat) -> int {
    (lane + 4 * n) % 0x1_0000_0000_0000_0000
}

// The box's constant: which atomic, which lane, and the Locs of the lane's two ghost sets.
pub ghost struct LaneKey {
    pub atomic: int,
    pub lane: int,
    pub issued: Loc,
    pub spent: Loc,
}

// The box's content: the atomic's permission, the authority over the indexes used so far (it makes
// the receipts), the tickets used so far, and the index of the next id.
pub tracked struct LaneState {
    pub tracked perm: PermissionU64,
    pub tracked issued: GhostSetAuth<nat>,
    pub tracked spent: GhostSubset<int>,
    pub ghost next: nat,
}

pub struct LanePred;

impl InvariantPredicate<LaneKey, LaneState> for LanePred {
    open spec fn inv(k: LaneKey, st: LaneState) -> bool {
        &&& st.perm.view().patomic == k.atomic
        &&& st.perm.view().value == id_at(k.lane, st.next)
        &&& st.issued.id() == k.issued
        &&& st.spent.id() == k.spent
        &&& st.spent@.len() == st.next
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

    // The box is about this atomic and a lane from 0 to 3, and its namespace is 101.
    pub open spec fn wf(&self) -> bool {
        &&& self.key().atomic == self.at.id()
        &&& 0 <= self.key().lane < 4
        &&& self.inv@.namespace() == 101
    }
}
// END SPEC

/* SKELETON · new_lane
  1. Make the atomic with its first id in it. You get the exec part and its permission.        R1
  2. Make the set of used indexes, empty: GhostSetAuth::new(Set::empty()) in a `let tracked`
     gives a pair, the authority and a GhostSubset. Here you need only the authority.          W1
  3. Make the set of tickets in the same way. Here you need both halves: the authority is the
     desk, which you return, and the GhostSubset is the box's (still empty) `spent`.           W1
  4. Choose the constant (a LaneKey, `let ghost`): the id of the atomic, the lane, the ids of
     the two sets. It must fit wf, the ensures, and inv.                                   R2, W1
  5. Put the permission, the authority over the indexes, the spent tickets and the next index
     into a LaneState (`let tracked`).                                                         W1
  6. Make the box from the constant, the content and the namespace that wf asks for. Return the
     Lane, with the box wrapped as Tracked(..), and the desk, wrapped too.                     R2
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With the atomic starting at 0, with next: 1, or with an id from another set as issued:
  "precondition not satisfied" at AtomicInvariant::new. To see which part of inv fails, write
  `assert(LanePred::inv(k, st));` just above it (k is your constant, st your content).
  With an id from another set as spent: the same error, and "postcondition not satisfied" on the
  clause about r.1@.id(). With lane: 0 in the constant: the same error, and "postcondition not
  satisfied" on `r.0.key().lane == lane`. With lane: lane: E0308 "mismatched types" (it must be an
  int). With namespace 7: "postcondition not satisfied" on `r.0.wf()`.
*/
// BEGIN SPEC
fn new_lane(lane: u64) -> (r: (Lane, Tracked<GhostSetAuth<int>>))
    requires
        lane < 4,
    ensures
        r.0.wf(),
        r.0.key().lane == lane,
        // The desk: the authority over this lane's tickets. No ticket has been made yet.
        r.1@.id() == r.0.key().spent,
        r.1@@ == Set::<int>::empty(),
// END SPEC
{
    let (at, Tracked(perm)) = PAtomicU64::new(lane);
    let tracked (issued, _) = GhostSetAuth::<nat>::new(Set::empty());
    let tracked (desk, spent) = GhostSetAuth::<int>::new(Set::empty());
    let ghost k = LaneKey {
        atomic: at.id(),
        lane: lane as int,
        issued: issued.id(),
        spent: spent.id(),
    };
    let tracked st = LaneState { perm, issued, spent, next: 0 };
    let tracked inv = AtomicInvariant::new(k, st, 101);
    (Lane { at, inv: Tracked(inv) }, Tracked(desk))
}

/* SKELETON · alloc_id
  1. Before the block, declare the two results: the id (`let`) and the receipt
     (`let tracked`).                                                                          R4
  2. Open the box: open_atomic_invariant!(s.inv.borrow() => st => { .. }). In the block, st is
     the LaneState, and inv is known for it.                                                   R3
  3. In the block, one atomic operation on s.at with &mut st.perm: add 4, wrapping. It returns
     the previous value, which is your id: id_at(lane, st.next), by inv.                       R3
  4. In the same block, in `proof { }`: insert the index of this id (not the id) into st.issued,
     which gives the receipt. The insert needs an index that is not in the set yet, and inv says
     which one that is.                                                                    R4, R5
  5. In the same `proof { }`: put the ticket t into st.spent, and move st.next up by one. inv
     needs both, since next is the number of spent tickets.                                R3, R6
  6. After the block, return the id and the receipt, wrapped as Tracked(..).                   R4
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  With a load instead of the add, with 1 instead of 4, without the change of st.next, or without
  the ticket going into st.spent: "Cannot show invariant holds at end of block". To see which part
  of inv fails, write `proof { assert(LanePred::inv(s.key(), st)); }` as the last line of the block.
  With fetch_add (not wrapping): "precondition not satisfied", since nothing bounds the value.
  With st.next moved first, and then st.next inserted: the same error at the end of the block, and
  "postcondition not satisfied" on the clause about r.0. Without the insert: E0381 "used binding
  `receipt` isn't initialized" (receipt is your name for it).
  With steps 4 and 5 in a second block of their own: the "Cannot show invariant" error on both.
*/
// BEGIN SPEC
fn alloc_id(
    s: &Lane,
    Tracked(t): Tracked<GhostSingleton<int>>,
) -> (r: (u64, Tracked<GhostSingleton<nat>>))
    requires
        s.wf(),
        t.id() == s.key().spent,
    ensures
        r.1@.id() == s.key().issued,
        r.0 == id_at(s.key().lane, r.1@@),
// END SPEC
{
    let id;
    let tracked receipt;
    open_atomic_invariant!(s.inv.borrow() => st => {
        id = s.at.fetch_add_wrapping(Tracked(&mut st.perm), 4);
        // WHY: the value, the receipt, the ticket and next must change in one step, in one block.
        proof {
            receipt = st.issued.insert(st.next);
            st.spent.combine_singleton(t);
            st.next = st.next + 1;
        }
    });
    (id, Tracked(receipt))
}

// Given: what the receipts buy. Two receipts of one lane have different indexes, so an id comes
// back only when the atomic has wrapped around, 2^64 / 4 indexes later.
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

// Given: two threads take one id each, on lanes 1 and 2, each with a ticket from that lane's desk.
// An Arc is a shared pointer that can be moved into a thread. None means that a thread failed:
// then nothing is known.
fn two_lanes() -> (r: Option<(u64, u64)>)
    ensures
        r matches Some((x, y)) ==> x != y,
{
    let (lane1, Tracked(mut desk1)) = new_lane(1);
    let (lane2, Tracked(mut desk2)) = new_lane(2);
    let tracked t1 = desk1.insert(0);
    let tracked t2 = desk2.insert(0);
    let one = Arc::new(lane1);
    let two = Arc::new(lane2);
    let h1 = spawn(
        move || -> (x: u64)
            ensures
                x % 4 == 1,
        { alloc_id(&*one, Tracked(t1)).0 },
    );
    let h2 = spawn(
        move || -> (y: u64)
            ensures
                y % 4 == 2,
        { alloc_id(&*two, Tracked(t2)).0 },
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
H2. new_lane: no index and no ticket is used yet, so both sets are empty, next is 0, and the
    atomic holds id_at(lane, 0), which is lane. Build it as in W1. alloc_id: fetch_add_wrapping by
    4 (R3), then in `proof { }` three changes: insert the old next (R5), spend the ticket (R6), and
    add 1 to next. The receipt leaves the block as in R4.
H3. new_lane, the constant: let ghost k = LaneKey {
        atomic: at.id(), lane: lane as int, issued: issued.id(), spent: spent.id() };
    alloc_id, the two ghost calls: receipt = st.issued.insert(st.next);
                                   st.spent.combine_singleton(t);
*/
