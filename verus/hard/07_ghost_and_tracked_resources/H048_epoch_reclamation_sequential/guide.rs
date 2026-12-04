/* Guide for H048 (Epoch-based reclamation, sequential model).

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
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H048_epoch_reclamation_sequential/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H048` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, no epochs, no guards,
no Domain, no reclaim).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, Vec and v@,
Option with `is`/`->`, spec fn, proof fn, for and while loops with invariants), E097 (tracked Map:
tracked_empty, tracked_insert, tracked_remove), E098 (PCell, PointsTo, read through a permission),
E099 (GhostMapAuth, GhostPointsTo, agree, Loc ids), M086 and M087 (Tracked<T> fields, `let tracked`,
`Tracked(..)` in parameters, results and patterns, .borrow_mut() on a Tracked field, a wf-style
predicate).
*/
use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A parking garage. Its gate keeps a ledger of the tickets it has handed out:
//   gate: GhostMapAuth<nat, nat>    the authority; gate@ is the ledger, ticket number -> the hour
//                                   the car came in
//   t: GhostPointsTo<nat, nat>      one ticket: t.key() is its number, t.value() the hour
// Both are tracked (proof-only, uncopyable). gate.id() and t.id() (a Loc) say which ledger a
// ticket belongs to. Inside a struct the gate sits in a Tracked field, so b.gate@ is the
// GhostMapAuth and b.gate@@ the ledger.
// The garage's lockers are cells of vstd::cell::pcell_maybe_uninit: a locker PCell<u64> is opened
// with its key, a tracked PointsTo<u64> with key.id() == locker.id(). key.is_init() says the
// locker holds something, and then key.value() is what it holds (a u64, not a reference).

// A Booth hands out tickets numbered next, next + 1, …: ok() says every ticket in the ledger has a
// number below next.
struct Booth {
    next: u64,
    gate: Tracked<GhostMapAuth<nat, nat>>,
}

impl Booth {
    spec fn ok(&self) -> bool {
        forall|k: nat| #[trigger] self.gate@@.contains_key(k) ==> k < self.next
    }
}

// A Shelf of lockers with a key ring: keys@ maps locker numbers to their keys.
struct Shelf {
    lockers: Vec<PCell<u64>>,
    keys: Tracked<Map<nat, PointsTo<u64>>>,
}

// A Lot of 4 parking spaces: since[j] is the hour car j parked, towed[j] whether it was towed.
// overdue(j): not towed yet, and parked 3 hours or more before now.
struct Lot {
    towed: Vec<bool>,
    since: Vec<u64>,
    now: u64,
}

impl Lot {
    spec fn overdue(&self, j: int) -> bool {
        !self.towed@[j] && self.since@[j] + 3 <= self.now
    }
}

// ==== Part R ==================================================================================

// R1 · `let tracked (gate, _) = GhostMapAuth::<nat, nat>::new(m);` creates a ledger: the result is
// a pair (the authority, a GhostSubmap that owns all of m's entries), so the CONTEXT gains
// gate@ == m. With m empty the submap owns nothing and `_` drops it. Nothing is known about the
// new gate.id() except that it is the submap's id. There is no step: without the line there is
// no gate.
fn r1_open_gate() -> (r: Tracked<GhostMapAuth<nat, nat>>)
    ensures
        r@@ == Map::<nat, nat>::empty(),
{
    let tracked (gate, _) = GhostMapAuth::<nat, nat>::new(Map::empty());
    // ? assert(!gate@.contains_key(0));
    Tracked(gate)
}

// R2 · pcell_maybe_uninit: `let (locker, Tracked(key)) = PCell::new(v);` gives a locker and its key
// with key.id() == locker.id(), key.is_init() and key.value() == v. `locker.read(Tracked(&key))`
// adds the GOALS key.id() == locker.id() and key.is_init(), then returns key.value().
fn r2_open(locker: &PCell<u64>, Tracked(key): Tracked<&PointsTo<u64>>) -> (v: u64)
    requires
        key.id() == locker.id(),
        key.is_init(),  // ◀ R2
    ensures
        v == key.value(),
{
    locker.read(Tracked(key))
}

fn r2_fresh() -> (r: (PCell<u64>, Tracked<PointsTo<u64>>))
    ensures
        r.1@.id() == r.0.id(),
        r.1@.is_init(),
        r.1@.value() == 7,
{
    let (locker, Tracked(key)) = PCell::new(7u64);
    // ? assert(key.value() == 7);
    (locker, Tracked(key))
}

// R3 · `gate.insert(k, v)`, a proof fn with a `tracked &mut self` receiver, adds the GOAL
// !gate@.contains_key(k) (a ticket number is handed out once), then changes the CONTEXT: the
// ledger gains k -> v, the id stays, and the result is the new ticket t with t.id() == gate.id(),
// t.key() == k and t.value() == v.
proof fn r3_issue(tracked gate: &mut GhostMapAuth<nat, nat>, n: nat, hour: nat) -> (tracked t:
    GhostPointsTo<nat, nat>)
    requires
        forall|k: nat| #[trigger] old(gate)@.contains_key(k) ==> k < n,  // ◀ R3
    ensures
        final(gate).id() == old(gate).id(),
        final(gate)@ == old(gate)@.insert(n, hour),
        t.id() == final(gate).id(),
        t.key() == n,
        t.value() == hour,
{
    // ? assert(!gate@.contains_key(n));
    gate.insert(n, hour)
}

// R4 · `gate.delete_points_to(t);` takes the ticket back: t is moved in and gone, and the
// CONTEXT gains final(gate)@ == old(gate)@.remove(t.key()). Its only GOAL is the id equality.
// Dropping t instead is allowed (tracked values are affine) but leaves its entry in the ledger.
proof fn r4_leave(tracked gate: &mut GhostMapAuth<nat, nat>, tracked t: GhostPointsTo<nat, nat>)
    requires
        t.id() == old(gate).id(),
    ensures
        final(gate).id() == old(gate).id(),
        final(gate)@ == old(gate)@.remove(t.key()),
{
    // ? assert(gate@.contains_key(t.key()));
    gate.delete_points_to(t);  // ◀ R4
}

// R5 · a proof fn with a `tracked &self` receiver may lend the struct's Tracked fields to other
// proof fns (`self.gate.borrow()`); with a plain `&self` they are spec copies. Exec code calls it
// in a `proof { }` block on its own &self, and afterwards the lemma's ensures are in the CONTEXT.
impl Booth {
    proof fn r5_in_ledger(tracked &self, tracked t: &GhostPointsTo<nat, nat>)
        requires
            t.id() == self.gate@.id(),
        ensures
            self.gate@@.contains_key(t.key()),
            self.gate@@[t.key()] == t.value(),
    {
        t.agree(self.gate.borrow());  // ◀ R5
    }

    fn r5_check(&self, Tracked(t): Tracked<&GhostPointsTo<nat, nat>>)
        requires
            self.ok(),
            t.id() == self.gate@.id(),
        ensures
            t.key() < self.next,
    {
        // ? assert(self.gate@@.contains_key(t.key()));
        proof {
            self.r5_in_ledger(t);  // ◀ R5
        }
    }
}

// R6 · `s.keys.borrow().tracked_borrow(k)` lends ONE value of a tracked Map that sits in a
// Tracked field of a borrowed struct: .borrow() lends the Map, tracked_borrow(k) the key at k. It
// adds the GOAL s.keys@.contains_key(k). `let tracked key = …;` may stand in an exec body.
fn r6_peek(s: &Shelf, j: usize) -> (v: u64)
    requires
        j < s.lockers.len(),
        s.keys@.contains_key(j as nat),  // ◀ R6
        s.keys@[j as nat].id() == s.lockers@[j as int].id(),
        s.keys@[j as nat].is_init(),
    ensures
        v == s.keys@[j as nat].value(),
{
    let tracked key = s.keys.borrow().tracked_borrow(j as nat);
    s.lockers[j].read(Tracked(key))
}

// R7 · in a loop that sets flags, the invariant "every flag so far is old flag OR condition"
// needs its trigger on the flag Vec: `#[trigger] self.towed@[j]`. Left to itself Verus picks the
// spec fn call old(self).overdue(j) as the trigger, and with that trigger the invariant is not
// carried from one pass to the next. The GOAL LIST is the same; only the instantiation changes.
impl Lot {
    fn r7_tow(&mut self)
        requires
            old(self).towed.len() == 4,
            old(self).since.len() == 4,
        ensures
            forall|j: int| 0 <= j < 4 ==> #[trigger] final(self).towed@[j] == (old(self).towed@[j] || old(self).overdue(j)),
    {
        let mut i: usize = 0;
        while i < 4
            invariant
                i <= 4,
                self.towed.len() == 4,
                self.since.len() == 4,
                self.now == old(self).now,
                self.since@ == old(self).since@,
                forall|j: int| 0 <= j < i ==>
                    #[trigger]  // ◀ R7
                    self.towed@[j] == (old(self).towed@[j] || old(self).overdue(j)),
                forall|j: int| i <= j < 4 ==> self.towed@[j] == old(self).towed@[j],
            decreases 4 - i,
        {
            if !self.towed[i] && self.since[i] <= self.now && self.now - self.since[i] >= 3 {
                self.towed.set(i, true);
            }
            i = i + 1;
        }
    }
}

// R8 · a running maximum in an Option. Two invariants give the two halves of "best is the
// maximum": an upper bound of every entry seen, and "attained", an exists naming an entry equal
// to best. The exists is a GOAL each pass; Verus finds the witness itself (the entry just read,
// or the old one).
fn r8_latest(hours: &Vec<u64>) -> (m: Option<u64>)
    ensures
        m is None ==> hours.len() == 0,
        m is Some ==> forall|q: int| 0 <= q < hours.len() ==> hours[q] <= m->0,
        m is Some ==> exists|q: int| 0 <= q < hours.len() && hours[q] == m->0,
{
    let mut best: Option<u64> = None;
    for j in 0..hours.len()
        invariant
            best is None ==> j == 0,
            best is Some ==> forall|q: int| 0 <= q < j ==> hours[q] <= best->0,
            best is Some ==> exists|q: int| 0 <= q < j && hours[q] == best->0,  // ◀ R8
    {
        let h = hours[j];
        match best {
            None => {
                best = Some(h);
            },
            Some(b) => {
                if h > b {
                    best = Some(h);
                }
            },
        }
    }
    best
}

// R9 · `let q = choose|q: int| P(q);` names a witness of a known exists; then an assert about q
// moves the fact to another collection. Here an exists over a Vec's positions becomes an exists
// over a ledger's keys: Verus does not make that step alone, because the second exists needs a
// term ledger.contains_key(…) to match, and the assert supplies it.
proof fn r9_witness(hours: Seq<u64>, ledger: Map<nat, nat>, b: u64)
    requires
        exists|q: int| 0 <= q < hours.len() && #[trigger] hours[q] == b,
        forall|q: int| 0 <= q < hours.len() ==> #[trigger] ledger.contains_key(q as nat) && ledger[q as nat] == hours[q],
    ensures
        exists|k: nat| #[trigger] ledger.contains_key(k) && ledger[k] == b,
{
    let q = choose|q: int| 0 <= q < hours.len() && #[trigger] hours[q] == b;
    assert(ledger.contains_key(q as nat));  // ◀ R9
}

// ==== Part W ==================================================================================

// W1 · R3 through .borrow_mut(): issue a ticket stamped with `hour` from a Booth. The number is
// next, which ok() makes fresh (R3's goal); next then moves on, so ok() holds again.
impl Booth {
    fn w1_issue(&mut self, hour: u64) -> (r: (u64, Tracked<GhostPointsTo<nat, nat>>))
        requires
            old(self).ok(),
            old(self).next < u64::MAX,
        ensures
            final(self).ok(),
            final(self).gate@.id() == old(self).gate@.id(),
            final(self).gate@@ == old(self).gate@@.insert(r.0 as nat, hour as nat),
            r.1@.id() == final(self).gate@.id(),
            r.1@.key() == r.0,
            r.1@.value() == hour,
    {
        let n = self.next;
        let tracked t = self.gate.borrow_mut().insert(n as nat, hour as nat);
        self.next = self.next + 1;  // ◀ W1
        (n, Tracked(t))
    }
}

// W2 · E099's agree + R4, both through the Booth's gate field: a car leaves. agree first, while
// the ticket is still held, tells the Booth that the ticket's number is below next;
// delete_points_to then takes the ticket back.
impl Booth {
    fn w2_leave(&mut self, Tracked(t): Tracked<GhostPointsTo<nat, nat>>)
        requires
            old(self).ok(),
            t.id() == old(self).gate@.id(),
        ensures
            final(self).ok(),
            t.key() < old(self).next,
            final(self).gate@@ == old(self).gate@@.remove(t.key()),
    {
        proof {
            t.agree(self.gate.borrow());  // ◀ W2
            self.gate.borrow_mut().delete_points_to(t);  // ◀ W2
        }
    }
}

} // verus!
