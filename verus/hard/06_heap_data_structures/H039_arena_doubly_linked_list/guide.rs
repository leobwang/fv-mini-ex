/* Guide for H039 (Arena doubly linked list with O(1) unlink).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H039_arena_doubly_linked_list/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H039` runs every experiment and
    prints what it says. Plain `./check verus H039` prints the last 25 lines of a failing run and
    only the message and location of each earlier error; `./check -v verus H039` prints all of it.
    To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a train of coupled cars, not a
list of nodes; no entry adds a car to the train or unlinks one).
Assumed: Verus basics (fn, requires/ensures, Vec and v@, spec fn, proof fn, structs with spec fn
methods), old(x)/final(x) on a `&mut` parameter, `Ghost<T>` fields and parameters, `let ghost`,
`assert forall … implies … by { }`, and the arena list of M080 (usize links, a NIL sentinel, a
ghost order, a Seq::new view).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A train in a rail yard. The yard is a Vec of cars; a car carries a load and is coupled by yard
// index to the car ahead of it (fore) and the car behind it (aft), NO_CAR (usize::MAX) at the
// ends. lead and rear are the first and last car's indices (NO_CAR for an empty train). line is a
// ghost field: line@[p] is the yard index of the car at position p of the train.
//   no_repeats(): no yard index appears twice in line.
//   coupled(cars, line, p): car line[p] is in the yard and both its couplings are right.
//   in_yard(cars, line, p): car line[p] is in the yard (R4 only).
//   ok(): fewer than usize::MAX cars, no repeats, coupled at every position, lead and rear right.
//   loads(): the loads in train order.
const NO_CAR: usize = usize::MAX;

struct Car {
    load: u32,
    fore: usize,
    aft: usize,
}

struct Train {
    cars: Vec<Car>,
    lead: usize,
    rear: usize,
    line: Ghost<Seq<usize>>,
}

spec fn coupled(cars: Seq<Car>, line: Seq<usize>, p: int) -> bool {
    &&& line[p] < cars.len()
    &&& cars[line[p] as int].aft == if p + 1 < line.len() { line[p + 1] } else { NO_CAR }
    &&& cars[line[p] as int].fore == if p > 0 { line[p - 1] } else { NO_CAR }
}

spec fn in_yard(cars: Seq<Car>, line: Seq<usize>, p: int) -> bool {
    line[p] < cars.len()
}

impl Train {
    spec fn no_repeats(&self) -> bool {
        forall|i: int, j: int|
            0 <= i < self.line@.len() && 0 <= j < self.line@.len() && i != j
                ==> #[trigger] self.line@[i] != #[trigger] self.line@[j]
    }

    spec fn ok(&self) -> bool {
        &&& self.cars.len() < usize::MAX
        &&& self.no_repeats()
        &&& forall|p: int| 0 <= p < self.line@.len() ==> #[trigger] coupled(self.cars@, self.line@, p)
        &&& self.lead == if self.line@.len() == 0 { NO_CAR } else { self.line@[0] }
        &&& self.rear == if self.line@.len() == 0 { NO_CAR } else { self.line@.last() }
    }

    spec fn loads(&self) -> Seq<u32> {
        Seq::new(self.line@.len(), |p: int| self.cars@[self.line@[p] as int].load)
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(coupled(t.cars@, t.line@, p));` changes the CONTEXT. ok()'s forall has the
// trigger coupled(…, p): the verifier uses it only at positions where a line mentions that term.
// A read t.cars[c] with c == line@[p] does not mention it (in M080 the trigger was the read
// itself; here it is a named predicate). After the assert, coupled's three facts at p are known:
// c is in the yard, so the read is in bounds and c != NO_CAR, and both couplings.
fn r1_behind(t: &Train, c: usize, Ghost(p): Ghost<int>) -> (d: usize)
    requires
        t.ok(),
        0 <= p < t.line@.len(),
        c == t.line@[p],
    ensures
        d == if p + 1 < t.line@.len() { t.line@[p + 1] } else { NO_CAR },
{
    // ? assert(c < t.cars.len());
    assert(coupled(t.cars@, t.line@, p));  // ◀ R1
    // ? assert(c != NO_CAR);
    t.cars[c].aft
}

// R2 · the sentinel test `t.lead == NO_CAR` answers "is the train empty?" only once the verifier
// knows a real lead is in the yard (below cars.len() < usize::MAX, so never NO_CAR). That fact is
// coupled at position 0: R1 at p = 0, mentioned only when the train has a car (a spec condition,
// so inside proof { }). This changes the CONTEXT for the test.
fn r2_empty(t: &Train) -> (b: bool)
    requires
        t.ok(),
    ensures
        b == (t.line@.len() == 0),
{
    proof { if t.line@.len() > 0 { assert(coupled(t.cars@, t.line@, 0)); } }  // ◀ R2
    t.lead == NO_CAR
}

// R3 · `cars[c].aft = d;`, a write to one field of one Vec entry, changes the CONTEXT: afterwards
// cars@ is the old cars@ with entry c replaced by the old car with only that field changed,
// `Car { aft: d, ..old(cars)@[c] }`. Every other entry, and the car's other fields, are unchanged
// and the length is the same. The write adds the goal c < cars.len().
fn r3_hitch(cars: &mut Vec<Car>, c: usize, d: usize)
    requires
        c < old(cars).len(),
    ensures
        final(cars)@ == old(cars)@.update(c as int, Car { aft: d, ..old(cars)@[c as int] }),
{
    cars[c].aft = d;  // ◀ R3
    // ? assert(cars@[c as int].load == old(cars)@[c as int].load);
}

// R4 · `s.remove(p)` drops position p: its position q is s's position q before p and q + 1 from p
// on. The verifier knows that shift by itself (the probe). But a forall over s whose trigger is a
// named predicate, in_yard(cars, line, k) here, still fires only where that term is mentioned,
// and at the OLD position: to get the fact at new position q, name its old position k and
// mention the predicate there. This changes the CONTEXT inside the assert forall.
proof fn r4_shift(cars: Seq<Car>, line: Seq<usize>, p: int)
    requires
        0 <= p < line.len(),
        forall|k: int| 0 <= k < line.len() ==> #[trigger] in_yard(cars, line, k),
    ensures
        forall|q: int| 0 <= q < line.len() - 1 ==> #[trigger] in_yard(cars, line.remove(p), q),
{
    assert forall|q: int| 0 <= q < line.len() - 1 implies #[trigger] in_yard(cars, line.remove(p), q) by {
        let k = if q < p { q } else { q + 1 };
        // ? assert(line.remove(p)[q] == line[k]);
        assert(in_yard(cars, line, k));  // ◀ R4
    }
}

// R5 · `t.no_repeats()` in the context keeps writes apart. Changing the lead car (position 0)
// leaves the car at position q > 0 as it was only because the two yard indices differ, and that
// is what no_repeats says. Its forall is triggered by any two entries line@[i], line@[j] the
// proof mentions, so the verifier uses it by itself; the step is having it in the context.
proof fn r5_other_car(t: &Train, q: int, w: u32)
    requires
        t.no_repeats(),  // ◀ R5
        0 < q < t.line@.len(),
        t.line@[0] < t.cars.len(),
        t.line@[q] < t.cars.len(),
    ensures
        t.cars@.update(t.line@[0] as int, Car { load: w, ..t.cars@[t.line@[0] as int] })[t.line@[q] as int]
            == t.cars@[t.line@[q] as int],
{
    // ? assert(t.line@[q] != t.line@[0]);
}

// ==== Part W ==================================================================================

// W1 · R1 inside an assert forall: the yard index cars.len(), where the next pushed car will
// land, is not on the train. Every line@[q] is below cars.len(), but only coupled at q says so.
proof fn w1_fresh(t: &Train)
    requires
        t.ok(),
    ensures
        !t.line@.contains(t.cars.len()),
{
    assert forall|q: int| 0 <= q < t.line@.len() implies t.line@[q] != t.cars.len() by {
        assert(coupled(t.cars@, t.line@, q));  // ◀ W1
    }
}

// W2 · R1 + R3 + R5: change the load of the car at position p, in place. ok() must come back:
// after the write the verifier must re-prove coupled at EVERY position (an assert forall), and
// each old fact fires only where mentioned (R1), on the snapshot cs of the cars before the
// write. The write itself needs the old fact at p for its bound (R1, R3). The loads clause needs
// no step: no_repeats keeps the other cars apart (R5).
fn w2_reload(t: &mut Train, c: usize, Ghost(p): Ghost<int>, w: u32)
    requires
        old(t).ok(),
        0 <= p < old(t).line@.len(),
        c == old(t).line@[p],
    ensures
        final(t).ok(),
        final(t).loads() == old(t).loads().update(p, w),
{
    let ghost cs = t.cars@;
    assert(coupled(cs, t.line@, p));  // ◀ W2
    t.cars[c].load = w;
    assert forall|q: int| 0 <= q < t.line@.len() implies #[trigger] coupled(t.cars@, t.line@, q) by {
        assert(coupled(cs, t.line@, q));  // ◀ W2
    }
}

} // verus!
