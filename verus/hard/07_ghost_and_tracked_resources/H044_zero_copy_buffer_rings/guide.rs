/* Guide for H044 (Zero-copy buffer handoff through submission and completion queues).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H044_zero_copy_buffer_rings/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H044` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Ring, no queues of buffers,
no device, no % 251).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and v@,
spec fn, proof fn, recursion with decreases), E097 (tracked Map: tracked_insert, tracked_remove),
E098 (PCell, PointsTo, read/write through a permission), M087 and M089 (Tracked<T> fields,
`let tracked`, `Tracked(..)` patterns, .borrow_mut() on a Tracked field, a Ghost field set from
a spec expression, a wf-style predicate).
*/
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A pantry Shelf is a line of jars, front first. cells are the jars themselves (a PCell<u64>
// each, holding grams of flour); jars (exec) lists the jar numbers on the shelf, front first;
// lids (tracked) holds those jars' cell permissions in the same order. tidy() says the two
// lists line up: the same length, and lid k is for the cell of jar jars[k].
struct Shelf {
    cells: Vec<PCell<u64>>,
    jars: Vec<usize>,
    lids: Tracked<Seq<PointsTo<u64>>>,
}

impl Shelf {
    spec fn tidy(&self) -> bool {
        &&& self.lids@.len() == self.jars@.len()
        &&& forall|k: int| 0 <= k < self.jars@.len() ==> {
            &&& #[trigger] self.jars@[k] < self.cells@.len()
            &&& self.lids@[k].id() == self.cells@[self.jars@[k] as int].id()
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `proof { s.lids.borrow_mut().tracked_push(pc); }` next to `s.jars.push(j);` changes the
// CONTEXT: s.lids@ is the old one with pc appended, as s.jars@ is the old one with j appended.
// The tracked Seq lives in a Tracked field behind &mut: .borrow_mut() lends it to the proof fn
// tracked_push. Leaving the line out drops pc silently; only tidy() notices (the lengths differ).
fn r1_shelve(s: &mut Shelf, j: usize, Tracked(pc): Tracked<PointsTo<u64>>)
    requires
        old(s).tidy(),
        j < old(s).cells.len(),
        pc.id() == old(s).cells[j as int].id(),
    ensures
        final(s).tidy(),
        final(s).jars@ == old(s).jars@.push(j),
{
    s.jars.push(j);
    proof { s.lids.borrow_mut().tracked_push(pc); }  // ◀ R1
    // ? assert(s.lids@.last() == pc);
}

// R2 · `let j = s.jars.remove(0);` with `let tracked pc = s.lids.borrow_mut().tracked_pop_front();`
// adds the GOALS jars.len() > 0 and lids.len() > 0 (their requires), then changes the CONTEXT: j
// and pc were the fronts, and both lists lost their first entry. tidy()'s forall then holds for
// the shifted lists by itself: entry k of the new lists is entry k + 1 of the old ones.
fn r2_take_front(s: &mut Shelf) -> (r: (usize, Tracked<PointsTo<u64>>))
    requires
        old(s).tidy(),
        old(s).jars.len() > 0,  // ◀ R2
    ensures
        final(s).tidy(),
        r.0 == old(s).jars[0],
        final(s).jars@ == old(s).jars@.drop_first(),
        r.1@.id() == old(s).cells[r.0 as int].id(),
{
    let j = s.jars.remove(0);
    let tracked pc = s.lids.borrow_mut().tracked_pop_front();
    // ? assert(s.jars@ == old(s).jars@.drop_first());
    (j, Tracked(pc))
}

// R3 · `a.is_exclusive(pb)` (a: &mut PointsTo, pb: &PointsTo, in proof code) changes the CONTEXT:
// a.id() != pb.id(), and a is unchanged. Two permissions held at once are for different cells:
// that is what "linear" buys. The call needs a tracked &mut, so a by-value parameter is rebound
// with `let tracked mut a = pa;` first.
fn r3_apart(Tracked(pa): Tracked<PointsTo<u64>>, Tracked(pb): Tracked<&PointsTo<u64>>)
    ensures
        pa.id() != pb.id(),
{
    let tracked mut a = pa;
    // ? assert(a.id() != pb.id());
    proof { a.is_exclusive(pb); }  // ◀ R3
    // ? assert(a == pa);
}

// R4 · `lids.tracked_borrow(k)` lends entry k of a tracked Seq (itself lent with &). It adds the
// GOAL 0 <= k < lids.len(), then changes the CONTEXT: the reference lent is lids[k]. Here it goes
// straight to is_exclusive (R3).
proof fn r4_not_lid(tracked a: &mut PointsTo<u64>, tracked lids: &Seq<PointsTo<u64>>, k: int)
    requires
        0 <= k < lids.len(),  // ◀ R4
    ensures
        *final(a) == *old(a),
        final(a).id() != lids[k].id(),
{
    a.is_exclusive(lids.tracked_borrow(k));
}

// R5 · `m.tracked_borrow(key)` lends the value at key of a tracked Map. It adds the GOAL
// m.dom().contains(key), which is not known for an arbitrary key: test it with an `if` first.
// Inside the `if` the goal is known; outside, the fact is stated under `m.dom().contains(key) ==>`.
proof fn r5_not_in_cupboard(tracked a: &mut PointsTo<u64>, tracked m: &Map<nat, PointsTo<u64>>, key: nat)
    ensures
        *final(a) == *old(a),
        m.dom().contains(key) ==> final(a).id() != m[key].id(),
{
    // ? a.is_exclusive(m.tracked_borrow(key));
    if m.dom().contains(key) {
        a.is_exclusive(m.tracked_borrow(key));  // ◀ R5
    }
}

// R6 · a recursive proof fn over a tracked Seq changes the GOAL LIST: R3/R4 at one index, plus
// the recursive call for the rest of the range. The callee's ensures `*final(a) == *old(a)`
// matters twice: it is what lets the fact from the earlier is_exclusive (about a before the
// call) speak about a after it, and callers need it to know a is still the permission they lent.
proof fn r6_none_from(tracked a: &mut PointsTo<u64>, tracked lids: &Seq<PointsTo<u64>>, lo: int)
    requires
        0 <= lo <= lids.len(),
    ensures
        *final(a) == *old(a),  // ◀ R6
        forall|k: int| lo <= k < lids.len() ==> (#[trigger] lids[k]).id() != final(a).id(),
    decreases lids.len() - lo,
{
    if lo < lids.len() {
        a.is_exclusive(lids.tracked_borrow(lo));
        // ? assert(forall|k: int| lo <= k < lids.len() ==> lids[k].id() != a.id());
        r6_none_from(a, lids, lo + 1);  // ◀ R6
    }
}

// R7 · `m.insert(j, v)` and `m.remove(j)` on a ghost Map change only key j: at every other key x
// the value and membership are the old ones. That needs x != j, which the verifier must know.
proof fn r7_other_keys(m: Map<nat, u64>, j: nat, v: u64, x: nat)
    requires
        x != j,  // ◀ R7
    ensures
        m.insert(j, v)[x] == m[x],
        m.remove(j).dom().contains(x) == m.dom().contains(x),
{
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: move the front jar of shelf a to the back of shelf b (both shelves hold the same
// cells): exec remove and push on the jar lists, tracked pop_front and push on the lids.
fn w1_move_front(a: &mut Shelf, b: &mut Shelf)
    requires
        old(a).tidy(),
        old(b).tidy(),
        old(a).jars.len() > 0,
        old(a).cells@ == old(b).cells@,
    ensures
        final(a).tidy(),
        final(b).tidy(),
        final(a).jars@ == old(a).jars@.drop_first(),
        final(b).jars@ == old(b).jars@.push(old(a).jars[0]),
{
    let j = a.jars.remove(0);
    let tracked pc = a.lids.borrow_mut().tracked_pop_front();
    b.jars.push(j);
    proof { b.lids.borrow_mut().tracked_push(pc); }  // ◀ W1
}

// W2 · R6 + tidy(): whoever holds the permission of jar j's cell knows that j is not on the shelf.
// R6 gives "no lid is for pc's cell"; tidy() says lid k is for jar jars[k]'s cell; so jars[k] != j.
fn w2_not_shelved(s: &Shelf, j: usize, Tracked(pc): Tracked<PointsTo<u64>>)
    requires
        s.tidy(),
        j < s.cells.len(),
        pc.id() == s.cells[j as int].id(),
    ensures
        forall|k: int| 0 <= k < s.jars.len() ==> s.jars[k] != j,
{
    let tracked mut a = pc;
    proof { r6_none_from(&mut a, s.lids.borrow(), 0); }  // ◀ W2
}

} // verus!
