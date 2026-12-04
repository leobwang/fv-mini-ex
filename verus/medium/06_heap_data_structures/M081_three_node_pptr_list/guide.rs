/* Guide for M081 (Three-node PPtr list).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M081_three_node_pptr_list/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M081` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards. On problem.rs, check-file runs `./check -v verus M081`,
    which prints all of Verus's output; the plain `./check verus M081` prints only its last 25
    lines, so with several errors the first ones are cut off.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car is emptied in place: no
link changes, nothing freed, no sums).
Assumed: Verus basics (fn, requires/ensures, u32/u64, spec fn, &mut parameters with old/final),
Rust structs and Option, and E095: PPtr, PointsTo, PPtr::new, borrow, write, Tracked(..)
permissions, and lending a permission to a call.
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A train. Each car is a heap cell (a PPtr<Car>) holding its load and the pointer to the car
// coupled behind it (None for the last car). A pointer is only an address: to read or change a
// car you need that car's permission pq: PointsTo<Car>, and pq.value() is the whole Car, so
// pq.value().load and pq.value().behind are its two fields.
struct Car {
    load: u32,
    behind: Option<PPtr<Car>>,
}

// ==== Part R ==================================================================================

// R1 · `let (p, Tracked(pp)) = PPtr::new(Car { load: 4, behind: Some(q) });` changes the CONTEXT:
// the new cell holds that whole struct, so pp.value().behind == Some(q) is known. A car can only
// hold the pointer of a car that already exists, so a train is built from the back: the rear car
// first, then the car in front of it. Several permissions are returned as one tuple, read in
// ensures as r.1@, r.2@ (`@` unwraps each Tracked).
fn r1_two_cars() -> (r: (PPtr<Car>, Tracked<PointsTo<Car>>, Tracked<PointsTo<Car>>))
    ensures
        r.1@.pptr() == r.0,
        r.1@.is_init(),
        r.2@.is_init(),
        r.1@.value().behind == Some(r.2@.pptr()),
        r.2@.value().behind is None,
{
    let (q, Tracked(pq)) = PPtr::new(Car { load: 7, behind: None });
    let (p, Tracked(pp)) = PPtr::new(Car { load: 4, behind: Some(q) });
    // ? assert(pp.value().behind == Some(pq.pptr()));
    // ? assert(pp.value().load == 4);
    // ? assert(pq.value().behind == Some(p));
    (p, Tracked(pp), Tracked(pq))
}

// R2 · following a link, `let q = p.borrow(Tracked(pp)).behind.unwrap();` then
// `q.borrow(Tracked(pq))`, changes the GOAL LIST: unwrap adds the goal that the field is Some, and
// borrowing with the next car's permission adds pq.pptr() == q. The pointer read out of a car is
// an exec value. One fact proves both goals: the link `pp.value().behind == Some(pq.pptr())`,
// which a requires (or an earlier ensures) must say.
fn r2_rear_load(p: PPtr<Car>, Tracked(pp): Tracked<&PointsTo<Car>>, Tracked(pq): Tracked<&PointsTo<Car>>) -> (n: u32)
    requires
        pp.pptr() == p,
        pp.is_init(),
        pq.is_init(),
        pp.value().behind == Some(pq.pptr()),  // ◀ R2
    ensures
        n == pq.value().load,
{
    let q = p.borrow(Tracked(pp)).behind.unwrap();
    // ? assert(q == pq.pptr());
    // ? let bad = p.borrow(Tracked(pq));
    q.borrow(Tracked(pq)).load
}

// R3 · `let mut k = p.take(Tracked(pp));` ... `p.put(Tracked(pp), k);` with a `&mut` permission
// changes the CONTEXT twice, and the car in place. take needs pp.pptr() == p and pp.is_init(); it moves the Car out and
// leaves the cell empty (!pp.is_init()). Change the local k, then put needs pp.pptr() == p and
// an empty cell, and fills it: pp.value() == k. (E095's write needs a Copy type, and Car is not
// one.) Without the put the cell stays empty at the return.
fn r3_uncouple(p: PPtr<Car>, Tracked(pp): Tracked<&mut PointsTo<Car>>)
    requires
        old(pp).pptr() == p,
        old(pp).is_init(),
    ensures
        final(pp).pptr() == p,
        final(pp).is_init(),
        final(pp).value().load == old(pp).value().load,
        final(pp).value().behind is None,
{
    let mut k = p.take(Tracked(pp));
    // ? assert(!pp.is_init());
    k.behind = None;  // ◀ R3
    p.put(Tracked(pp), k);  // ◀ R3
}

// R4 · a by-value permission parameter `Tracked(pq): Tracked<PointsTo<Car>>`: the caller gives
// the cell away, and this function may free it. Freeing adds a GOAL about the cell:
// `q.free(Tracked(pq))` needs an EMPTY cell, so take
// the value out first; to take, bind the parameter mutably with `let tracked mut pq = pq;`.
// `q.into_inner(Tracked(pq))` does both in one call: it needs a FULL cell (pq.is_init()), returns
// the value, and frees the cell. Either way pq is used up: a later use is a move error.
fn r4_scrap(q: PPtr<Car>, Tracked(pq): Tracked<PointsTo<Car>>)
    requires
        pq.pptr() == q,
        pq.is_init(),
{
    let tracked mut pq = pq;
    q.take(Tracked(&mut pq));  // ◀ R4
    q.free(Tracked(pq));
}

fn r4_unload(q: PPtr<Car>, Tracked(pq): Tracked<PointsTo<Car>>) -> (n: u32)
    requires
        pq.pptr() == q,
        pq.is_init(),  // ◀ R4
    ensures
        n == pq.value().load,
{
    let k = q.into_inner(Tracked(pq));
    k.load
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: empty the car behind p. Follow p's link to the rear car's pointer (R2), then
// take, change and put that car through its `&mut` permission (R3). The front car is only read.
fn w1_empty_rear(p: PPtr<Car>, Tracked(pp): Tracked<&PointsTo<Car>>, Tracked(pq): Tracked<&mut PointsTo<Car>>)
    requires
        pp.pptr() == p,
        pp.is_init(),
        old(pq).is_init(),
        pp.value().behind == Some(old(pq).pptr()),
    ensures
        final(pq).pptr() == old(pq).pptr(),
        final(pq).is_init(),
        final(pq).value().load == 0,
        final(pq).value().behind == old(pq).value().behind,
{
    let q = p.borrow(Tracked(pp)).behind.unwrap();
    let mut k = q.take(Tracked(pq));
    k.load = 0;  // ◀ W1
    q.put(Tracked(pq), k);  // ◀ W1
}

} // verus!
