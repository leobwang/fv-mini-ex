/* Guide for H108 (Fork and copy-on-write blocks).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H108_fork_copy_on_write/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H108` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>` (the learner's settings, without the frozen-spec check).
  - `./check verus H108` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H108` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a queue of ticket numbers for a
list of ids, a fleet of cars and their riders for ids shared by several owners).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq/Set/Map), and
M192's entries: `assert(s[k] == x);` for a goal `s.contains(x)`, `choose` for a known one, and
`assert forall … implies … by { … }`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A meter: ticks counts the ticks so far, and total adds up the tick count at every tick
// (0 + 1 + 2 + …). A Bump step adds a tick; a Hold step changes nothing. A run is a sequence of
// meters from the start, moving by one step at a time; moves[k] is the step from ms[k] to ms[k + 1].
pub struct Meter {
    pub ticks: int,
    pub total: int,
}

pub enum Move {
    Bump,
    Hold,
}

pub open spec fn meter_start(m: Meter) -> bool {
    m.ticks == 0 && m.total == 0
}

pub open spec fn meter_next(m: Meter, m2: Meter, mv: Move) -> bool {
    match mv {
        Move::Bump => m2 == Meter { ticks: m.ticks + 1, total: m.total + m.ticks },
        Move::Hold => m2 == m,
    }
}

pub open spec fn meter_run(ms: Seq<Meter>, moves: Seq<Move>) -> bool {
    &&& ms.len() >= 1
    &&& moves.len() == ms.len() - 1
    &&& meter_start(ms[0])
    &&& forall|k: int| 0 <= k < moves.len() ==> meter_next(ms[k], ms[k + 1], #[trigger] moves[k])
}

// the property we care about: the total is never negative
pub open spec fn meter_ok(m: Meter) -> bool {
    m.total >= 0
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT for a state machine changes the GOAL LIST: instead of "every reachable state
// is ok" (a statement about whole runs), prove inv at the start, inv kept by every step, and
// inv ==> ok. meter_ok alone is not kept: a state with total 0 and ticks -5 is ok, and one Bump
// makes it not ok. No run reaches that state, but the step lemma does not know that: such a state
// is a COUNTEREXAMPLE TO INDUCTION. The fix is a conjunct that rules it out, here ticks >= 0.
// The ✘ line of the failing `ensures r1_inv(m2)` names the part that broke.
pub open spec fn r1_inv(m: Meter) -> bool {
    &&& meter_ok(m)
    &&& m.ticks >= 0  // ◀ R1
}

proof fn r1_bump_keeps(m: Meter, m2: Meter)
    requires
        r1_inv(m),
        meter_next(m, m2, Move::Bump),
    ensures
        r1_inv(m2),
{
}

// R2 · a GOAL `s != Set::empty()` changes nothing by itself: the verifier proves a set nonempty
// only from a member it knows. `assert(s.contains(x));` names one, and then the goal is proved.
// The member must be a term the verifier sees: for a set built by insert, the inserted value.
proof fn r2_nonempty(riders: Set<nat>, p: nat)
    ensures
        riders.insert(p) != Set::<nat>::empty(),
{
    // ? assert(riders.insert(p) != Set::<nat>::empty());
    assert(riders.insert(p).contains(p));  // ◀ R2
}

// R3 · `assert(s =~= t);` on two sets changes the CONTEXT: the verifier compares them member by
// member (extensionality) and afterwards knows s == t, so every fact about t holds for s. Here
// p is not a rider, so removing p leaves the set as it was, and it stays nonempty.
proof fn r3_remove_absent(riders: Set<nat>, p: nat)
    requires
        !riders.contains(p),
        riders != Set::<nat>::empty(),
    ensures
        riders.remove(p) != Set::<nat>::empty(),
{
    // ? assert(riders.remove(p) == riders);
    assert(riders.remove(p) =~= riders);  // ◀ R3
}

// R4 · `Map::new(d, f)` is the map with domain d and value f(k) at each k in d. Its CONTEXT facts
// cover only keys in d: `Map::new(d, f)[k] == f(k)` is known when d.contains(k), and for a key
// outside d its value is unknown. A map rebuilt over m.dom() therefore says nothing about a key
// m lacks: a fact `forall k < n ==> m.dom().contains(k)` is what carries it to every k < n.
proof fn r4_rebuilt(fleet: Map<nat, Set<nat>>, c: nat, p: nat)
    requires
        fleet.dom().contains(c),  // ◀ R4
    ensures
        Map::new(fleet.dom(), |k: nat| fleet[k].insert(p))[c] == fleet[c].insert(p),
{
}

// R5 · a recursive proof fn with `decreases k` is an INDUCTION on k: the call at k - 1 is the
// induction hypothesis, and it changes the CONTEXT: afterwards the invariant at ms[k - 1] is
// known. Together with the step from ms[k - 1] to ms[k] (meter_run, at moves[k - 1]) and the
// step lemma it gives the invariant at ms[k]. k == 0 is the start.
proof fn r5_inv_at(ms: Seq<Meter>, moves: Seq<Move>, k: int)
    requires
        meter_run(ms, moves),
        0 <= k < ms.len(),
    ensures
        r1_inv(ms[k]),
    decreases k,
{
    if k > 0 {
        r5_inv_at(ms, moves, k - 1);  // ◀ R5
        match moves[k - 1] {
            Move::Bump => r1_bump_keeps(ms[k - 1], ms[k]),
            Move::Hold => {},
        }
    }
}

// R6 · a forall fact in the CONTEXT is used only at terms that match its trigger (the term marked
// #[trigger]). Here the trigger is `fleet[c].contains(p)`, and the goal mentions only seat[p], so
// the fact never fires. `assert(!fleet[c].contains(p));` mentions the trigger term at (c, p):
// the fact fires there, gives seat[p] == c <==> fleet[c].contains(p), and the goal follows.
proof fn r6_mention(fleet: Map<nat, Set<nat>>, seat: Map<nat, nat>, c: nat, p: nat, d: nat)
    requires
        forall|c: nat, p: nat| #[trigger] fleet[c].contains(p) <==> seat[p] == c,
        fleet[c] == set![d],
        p != d,
    ensures
        seat[p] != c,
{
    // ? assert(seat[p] != c);
    assert(!fleet[c].contains(p));  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · M192's witness (`assert(s[k] == x);`) and choose, inside an `assert forall`: a helper
// lemma whose ensures is a FORALL states a sequence fact once for every value y. One call then
// gives it at every y a later goal mentions (its trigger is the `contains` term). Here: putting x
// at the FRONT of a queue of ticket numbers. The front entry is at index 0, and line's entry j
// moves to j + 1.
proof fn w1_front_contains(line: Seq<nat>, x: nat)
    ensures
        forall|y: nat| #[trigger] (seq![x] + line).contains(y) <==> (line.contains(y) || y == x),
{
    assert forall|y: nat| #[trigger] (seq![x] + line).contains(y) <==> (line.contains(y) || y == x) by {
        if line.contains(y) {
            let j = choose|j: int| 0 <= j < line.len() && line[j] == y;
            assert((seq![x] + line)[j + 1] == y);  // ◀ W1
        }
        assert((seq![x] + line)[0] == x);  // ◀ W1
    }
}

// W2 · R2 + R4, inside an `assert forall`: a new rider p joins every car of the fleet that serves
// the stops in `serves` (joined, below). Afterwards every car 0..7 still has a rider or is parked;
// only the cars that gained p need help, a member (R2). joined rebuilds the map with Map::new over
// the old domain, so the requires must say that every car 0..7 is in it (R4).
pub open spec fn joined(fleet: Map<nat, Set<nat>>, serves: Set<nat>, p: nat) -> Map<nat, Set<nat>> {
    Map::new(fleet.dom(), |k: nat| if serves.contains(k) { fleet[k].insert(p) } else { fleet[k] })
}

proof fn w2_join(fleet: Map<nat, Set<nat>>, parked: Set<nat>, serves: Set<nat>, p: nat)
    requires
        forall|c: nat| c < 8 ==> #[trigger] fleet.dom().contains(c),  // ◀ W2
        forall|c: nat| c < 8 ==> parked.contains(c) || #[trigger] fleet[c] != Set::<nat>::empty(),
    ensures
        forall|c: nat| c < 8 ==> parked.contains(c) || #[trigger] joined(fleet, serves, p)[c] != Set::<nat>::empty(),
{
    assert forall|c: nat| c < 8 implies parked.contains(c) || #[trigger] joined(fleet, serves, p)[c] != Set::<nat>::empty() by {
        if serves.contains(c) {
            assert(joined(fleet, serves, p)[c].contains(p));  // ◀ W2
        }
    }
}

// W3 · R5 + M192's assert forall: every meter of a run is ok. The by block calls the induction
// lemma at k, and inv ==> ok needs nothing more, since meter_ok is a conjunct of r1_inv.
proof fn w3_run_ok(ms: Seq<Meter>, moves: Seq<Move>)
    requires
        meter_run(ms, moves),
    ensures
        forall|k: int| 0 <= k < ms.len() ==> meter_ok(#[trigger] ms[k]),
{
    assert forall|k: int| 0 <= k < ms.len() implies meter_ok(#[trigger] ms[k]) by { r5_inv_at(ms, moves, k); }  // ◀ W3
}

} // verus!
