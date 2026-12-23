/* Guide for H146 (Hypervisor isolation with grant tables).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/21_kernel_services/H146_xen_grant_table_isolation/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H146` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no domains, frames or grants:
a turnstile, a timetable, storage bins, a concert hall and a garage stand in for them).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, Seq/Map/Set and their operations,
recursive proof fns with decreases, assert forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Small state machines. Each has a state struct, an enum of step labels, and a step relation
// next(s, t, label): t is the state after the step.

// Gate: a turnstile counting people in and out.
pub struct Gate {
    pub entered: nat,
    pub left: nat,
    pub inside: nat,
}

pub enum Move {
    In,
    Out,
}

pub open spec fn gate_init(s: Gate) -> bool {
    s.entered == 0 && s.left == 0 && s.inside == 0
}

pub open spec fn gate_next(s: Gate, t: Gate, m: Move) -> bool {
    match m {
        Move::In => t == Gate { entered: s.entered + 1, inside: s.inside + 1, ..s },
        Move::Out => s.inside > 0 && t == Gate { left: s.left + 1, inside: (s.inside - 1) as nat, ..s },
    }
}

// The safety property: nobody leaves who did not come in.
pub open spec fn gate_ok(s: Gate) -> bool {
    s.left <= s.entered
}

// A run: states tr[0..], labels ms[0..], tr[0] initial, each step from tr[i] to tr[i + 1].
pub open spec fn gate_run(tr: Seq<Gate>, ms: Seq<Move>) -> bool {
    &&& tr.len() == ms.len() + 1
    &&& gate_init(tr[0])
    &&& forall|i: int| 0 <= i < ms.len() ==> gate_next(tr[i], tr[i + 1], #[trigger] ms[i])
}

// A property of one STEP (two states): an Out step starts with somebody inside who came in.
pub open spec fn out_ok(s: Gate, t: Gate, m: Move) -> bool {
    match m {
        Move::Out => t.left <= s.entered,
        _ => true,
    }
}

// Bins: bin[b] is the item in storage bin b; listed holds the items the shop offers.
pub struct Bins {
    pub bin: Map<nat, nat>,
    pub listed: Set<nat>,
}

// Item x sits in some bin.
pub open spec fn stocked(s: Bins, x: nat) -> bool {
    exists|b: nat| #[trigger] s.bin.contains_key(b) && s.bin[b] == x
}

pub open spec fn all_stocked(s: Bins) -> bool {
    forall|x: nat| #[trigger] s.listed.contains(x) ==> stocked(s, x)
}

// Hall: seat[(row, col)] is the ticket sold for that seat; sold holds the tickets sold.
pub struct Hall {
    pub seat: Map<(nat, nat), nat>,
    pub sold: Set<nat>,
}

pub open spec fn seated(s: Hall, x: nat) -> bool {
    exists|k: (nat, nat)| #[trigger] s.seat.contains_key(k) && s.seat[k] == x
}

pub open spec fn hall_ok(s: Hall) -> bool {
    forall|x: nat| #[trigger] s.sold.contains(x) ==> seated(s, x)
}

// Garage: parked[p] is the car in spot p; away holds the cars out on the road.
pub struct Garage {
    pub parked: Map<nat, nat>,
    pub away: Set<nat>,
}

pub enum Drive {
    Park { p: nat, car: nat },
    Leave { p: nat },
}

pub open spec fn garage_init(s: Garage) -> bool {
    s.parked == Map::<nat, nat>::empty()
}

pub open spec fn garage_next(s: Garage, t: Garage, a: Drive) -> bool {
    match a {
        Drive::Park { p, car } => s.away.contains(car) && !s.parked.contains_key(p)
            && t == Garage { parked: s.parked.insert(p, car), away: s.away.remove(car) },
        Drive::Leave { p } => s.parked.contains_key(p)
            && t == Garage { parked: s.parked.remove(p), away: s.away.insert(s.parked[p]) },
    }
}

// No car is parked and away at once.
pub open spec fn no_double(s: Garage) -> bool {
    forall|p: nat| #[trigger] s.parked.contains_key(p) ==> !s.away.contains(s.parked[p])
}

pub open spec fn garage_run(tr: Seq<Garage>, ds: Seq<Drive>) -> bool {
    &&& tr.len() == ds.len() + 1
    &&& garage_init(tr[0])
    &&& forall|i: int| 0 <= i < ds.len() ==> garage_next(tr[i], tr[i + 1], #[trigger] ds[i])
}

// A Leave step sends out a car that was not already away.
pub open spec fn leave_ok(s: Garage, t: Garage, a: Drive) -> bool {
    match a {
        Drive::Leave { p } => !s.away.contains(s.parked[p]),
        _ => true,
    }
}

// ==== Part R ==================================================================================

// R1 · an INDUCTIVE INVARIANT changes the GOAL LIST: safety is proved by three lemmas,
// init ==> inv, inv && next ==> inv (the step lemma), inv ==> safe. A safety property is often
// not inductive by itself: gate_ok allows left == entered with somebody inside, and Out then
// breaks it. No run reaches that state, so a conjunct rules it out. That conjunct is the step.
pub open spec fn r1_inv(s: Gate) -> bool {
    &&& gate_ok(s)
    &&& s.inside + s.left == s.entered  // ◀ R1
}

proof fn r1_step(s: Gate, t: Gate, m: Move)
    requires
        r1_inv(s),
        gate_next(s, t, m),
    ensures
        r1_inv(t),
{
}

// R2 · `match m { … }` in a proof changes the CONTEXT per arm: in each arm the verifier knows
// which step ran, so it knows t exactly. An assert in one arm asks whether THAT step keeps the
// property. This is how to find the step that breaks a candidate invariant.
proof fn r2_arms(s: Gate, t: Gate, m: Move)
    requires
        gate_ok(s),
        gate_next(s, t, m),
{
    match m {
        Move::In => {
            // ? assert(gate_ok(t) && t.inside > 0);
        },
        Move::Out => {
            // ? assert(gate_ok(t));
        },
    }
}

// R3 · a trigger written with a TUPLE, `#[trigger] tt.contains_key((line, r))`, fires only on a
// term of that shape: `tt.contains_key((line, x))` for some x. A key k held in a variable is
// not such a term, even when k.0 == line is known, unless both k.0 and k.1 already appear in
// other facts. Writing the key as the tuple (k.0, k.1) changes the CONTEXT: the forall fires, and
// the fact comes back about tt[k].
proof fn r3_tuple(tt: Map<(nat, nat), nat>, line: nat, k: (nat, nat))
    requires
        forall|r: nat| #[trigger] tt.contains_key((line, r)) ==> tt[(line, r)] < 60,
        tt.contains_key(k),
        k.0 == line,
    ensures
        tt[k] < 60,
{
    assert(tt.contains_key((k.0, k.1)));  // ◀ R3
}

// R4 · an `exists` in an invariant must be proved again after every step, and the verifier
// does not search for a witness. `let c = choose|c| P(c);` names the witness that the `exists`
// before the step gives (CONTEXT: P(c) is known), and an assert that mentions c in the new
// state hands it to the `exists` after the step (its trigger term, here t.bin.contains_key(c)).
proof fn r4_carry(s: Bins, t: Bins, b: nat, x: nat)
    requires
        all_stocked(s),
        !s.bin.contains_key(b),
        t == (Bins { bin: s.bin.insert(b, x), ..s }),
    ensures
        all_stocked(t),
{
    assert forall|y: nat| #[trigger] t.listed.contains(y) implies stocked(t, y) by {
        // ? assert(stocked(t, y));
        let c = choose|c: nat| #[trigger] s.bin.contains_key(c) && s.bin[c] == y;
        assert(t.bin.contains_key(c));  // ◀ R4
    }
}

// R5 · a NEW entry needs its witness named too: after an insert at b, the `exists` that the
// new entry satisfies is proved only once a term mentions b in the new map (the GOAL becomes
// one the verifier can check).
proof fn r5_new(s: Bins, b: nat, x: nat) -> (t: Bins)
    ensures
        stocked(t, x),
{
    let t = Bins { bin: s.bin.insert(b, x), ..s };
    assert(t.bin.contains_key(b));  // ◀ R5
    t
}

// R6 · a TWO-BINDER forall, `forall|p: nat, q: nat| #[trigger] m.contains_key(p) &&
// #[trigger] m.contains_key(q) && m[p] == m[q] ==> p == q` (no car in two spots), changes the
// CONTEXT: the two marked terms together are its trigger, so it fires on every pair of keys the
// proof mentions. Leave sends parked[p] away; only this says no OTHER spot holds that car.
pub open spec fn r6_inv(s: Garage) -> bool {
    &&& no_double(s)
    &&& forall|p: nat, q: nat| #[trigger] s.parked.contains_key(p) && #[trigger] s.parked.contains_key(q) && s.parked[p] == s.parked[q] ==> p == q  // ◀ R6
}

proof fn r6_step(s: Garage, t: Garage, a: Drive)
    requires
        r6_inv(s),
        garage_next(s, t, a),
    ensures
        r6_inv(t),
{
}

// R7 · a recursive proof fn with `decreases k` is INDUCTION over the positions of a run. The
// recursive call gives the invariant at k - 1 (CONTEXT), the step lemma moves it to k. The base
// case k == 0 is the init predicate, which Verus unfolds by itself here. The run's forall fires
// on the term ms[k - 1] that the step lemma call mentions.
proof fn r7_prefix(tr: Seq<Gate>, ms: Seq<Move>, k: int)
    requires
        gate_run(tr, ms),
        0 <= k < tr.len(),
    ensures
        r1_inv(tr[k]),
    decreases k,
{
    if k > 0 {
        r7_prefix(tr, ms, k - 1);  // ◀ R7
        r1_step(tr[k - 1], tr[k], ms[k - 1]);  // ◀ R7
    }
}

// R8 · a property of every STEP of a run, `forall|i| 0 <= i < ms.len() ==> out_ok(tr[i],
// tr[i + 1], ms[i])`, is proved with `assert forall … implies … by { … }`: inside the block i is
// arbitrary and in range (CONTEXT), and the run's forall gives the step from tr[i]. What the
// block must add is the invariant at tr[i].
proof fn r8_steps(tr: Seq<Gate>, ms: Seq<Move>)
    requires
        gate_run(tr, ms),
    ensures
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] out_ok(tr[i], tr[i + 1], ms[i]),
{
    assert forall|i: int| 0 <= i < ms.len() implies #[trigger] out_ok(tr[i], tr[i + 1], ms[i]) by {
        // ? assert(gate_next(tr[i], tr[i + 1], ms[i]));
        r7_prefix(tr, ms, i);  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 on a tuple-keyed map: selling seat (row, col) to ticket x keeps "every sold
// ticket has a seat". Old tickets keep their seat (R4's choose); x gets the new one (R5).
proof fn w1_sell(s: Hall, t: Hall, row: nat, col: nat, x: nat)
    requires
        hall_ok(s),
        !s.seat.contains_key((row, col)),
        t == (Hall { seat: s.seat.insert((row, col), x), sold: s.sold.insert(x) }),
    ensures
        hall_ok(t),
{
    assert forall|y: nat| #[trigger] t.sold.contains(y) implies seated(t, y) by {
        if y == x {
            assert(t.seat.contains_key((row, col)));  // ◀ W1
        } else {
            let k = choose|k: (nat, nat)| #[trigger] s.seat.contains_key(k) && s.seat[k] == y;
            assert(t.seat.contains_key(k));  // ◀ W1
        }
    }
}

// W2 · R6 + R7 + R8: in a garage run every Leave step sends out a car that was not away.
// Induction over the run with R6's invariant (R7's shape), then one assert forall over the steps
// (R8). No car is away before its first Park, so init needs nothing about away.
proof fn w2_prefix(tr: Seq<Garage>, ds: Seq<Drive>, k: int)
    requires
        garage_run(tr, ds),
        0 <= k < tr.len(),
    ensures
        r6_inv(tr[k]),
    decreases k,
{
    if k > 0 {
        w2_prefix(tr, ds, k - 1);  // ◀ W2
        r6_step(tr[k - 1], tr[k], ds[k - 1]);  // ◀ W2
    }
}

proof fn w2_steps(tr: Seq<Garage>, ds: Seq<Drive>)
    requires
        garage_run(tr, ds),
    ensures
        forall|i: int| 0 <= i < ds.len() ==> #[trigger] leave_ok(tr[i], tr[i + 1], ds[i]),
{
    assert forall|i: int| 0 <= i < ds.len() implies #[trigger] leave_ok(tr[i], tr[i + 1], ds[i]) by {
        w2_prefix(tr, ds, i);  // ◀ W2
    }
}

} // verus!
