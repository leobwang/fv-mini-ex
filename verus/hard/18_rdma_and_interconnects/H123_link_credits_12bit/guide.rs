/* Guide for H123 (Link-level credits with 12-bit FCTBS/FCCL).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H123_link_credits_12bit/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H123` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs and run `tools/check-file <copy>` on
    it (the learner's settings, without the frozen-spec check).
  - `./check verus H123` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H123` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift and its riders, a
delivery van's stops along a shift).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match on an enum with named
fields, Seq and its operations push, remove, drop_first), and H108's entries: a state machine as
spec fns, an invariant found by counterexamples to induction, induction over a behavior.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A lift (elevator) with 8 places. inside counts the riders; room counts the places the lift
// still offers at the door. Board: a rider gets in while room > 0. Leave: a rider gets out and
// the place is offered again. A run is a sequence of lifts from the start, moving by one step at
// a time; moves[k] is the step from ls[k] to ls[k + 1].
pub struct Lift {
    pub inside: int,
    pub room: int,
}

pub enum Move {
    Board,
    Leave,
}

pub open spec fn lift_start(l: Lift) -> bool {
    l.inside == 0 && l.room == 8
}

pub open spec fn lift_next(l: Lift, l2: Lift, mv: Move) -> bool {
    match mv {
        Move::Board => l.room > 0 && l2 == Lift { inside: l.inside + 1, room: l.room - 1 },
        Move::Leave => l.inside > 0 && l2 == Lift { inside: l.inside - 1, room: l.room + 1 },
    }
}

pub open spec fn lift_run(ls: Seq<Lift>, moves: Seq<Move>) -> bool {
    &&& ls.len() >= 1
    &&& moves.len() == ls.len() - 1
    &&& lift_start(ls[0])
    &&& forall|k: int| 0 <= k < moves.len() ==> lift_next(ls[k], ls[k + 1], #[trigger] moves[k])
}

// the property we care about: never more than 8 riders
pub open spec fn lift_ok(l: Lift) -> bool {
    l.inside <= 8
}

// A delivery van's stops in the order it makes them. At each stop the driver unloads `boxes`
// boxes, one minute per box, and leaves at minute `leave` of the shift clock.
pub struct Stop {
    pub boxes: nat,
    pub leave: int,
}

// all the boxes on the route, counted from the first stop
pub open spec fn unload(s: Seq<Stop>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0].boxes + unload(s.drop_first()) }
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT conjunct changes the GOAL LIST (H108's R1, on a new machine). lift_ok alone
// is not kept by a step: inside == 8 with room == 1 is ok, and one Board makes it 9. No run
// reaches that state, but the step lemma does not know it: a counterexample to induction. The
// conjunct that rules it out says that riders plus offered places never exceed the 8 places.
pub open spec fn r1_inv(l: Lift) -> bool {
    &&& lift_ok(l)
    &&& l.inside + l.room <= 8  // ◀ R1
}

proof fn r1_board_keeps(l: Lift, l2: Lift)
    requires
        r1_inv(l),
        lift_next(l, l2, Move::Board),
    ensures
        r1_inv(l2),
{
}

// R2 · a MIRROR fact `x == x_g % 4096` in the CONTEXT: a 12-bit register x shows its unbounded
// ghost count x_g modulo 4096. Here odo is a car's 12-bit odometer and odo_g the miles it has
// really driven. With a literal modulus the solver knows the division equation by itself, so the
// mirror fact survives `+ d` with no lemma: the register after the step mirrors the count after
// the step. Without the fact nothing links the two.
proof fn r2_mirror(odo: int, odo_g: int, d: int)
    requires
        odo == odo_g % 4096,  // ◀ R2
    ensures
        (odo + d) % 4096 == (odo_g + d) % 4096,
{
    // ? assert(0 <= odo < 4096);
}

// R3 · a 12-bit "may I go further?" test, (lim - (odo + d)) % 4096 <= 2048, compares registers
// that have both wrapped. It IMPLIES the true test odo_g + d <= lim_g once the CONTEXT says the
// car is not already past its limit (odo_g <= lim_g) and d is small: a true shortfall of up to
// 64 wraps to 4032 or more, far above 2048. The converse (the true test implies the 12-bit one)
// needs more: a gap lim_g - odo_g of at most 2048, which the probe shows is unknown here.
proof fn r3_window(odo: int, odo_g: int, lim: int, lim_g: int, d: int)
    requires
        odo == odo_g % 4096,
        lim == lim_g % 4096,
        1 <= d <= 64,
        odo_g <= lim_g,  // ◀ R3
    ensures
        (lim - (odo + d)) % 4096 <= 2048 ==> odo_g + d <= lim_g,
{
    // ? assert(odo_g + d <= lim_g ==> (lim - (odo + d)) % 4096 <= 2048);
}

// R4 · a PAIRWISE fact over a sequence, `forall|i, j| 0 <= i < j < q.len() ==> R(q[i], q[j])`
// with both reads marked #[trigger], in the CONTEXT: here a deli queue whose ticket numbers grow
// from head to tail. The verifier carries it to q.remove(k) (anyone may give up their place),
// q.drop_first() (the head is served) and q.push(x) by itself: vstd says where each entry of the
// new sequence came from. For push it also needs x related to every old entry (second step).
proof fn r4_pairs(q: Seq<int>, k: int, x: int)
    requires
        forall|i: int, j: int| 0 <= i < j < q.len() ==> #[trigger] q[i] < #[trigger] q[j],  // ◀ R4
        forall|i: int| 0 <= i < q.len() ==> #[trigger] q[i] < x,  // ◀ R4
        0 <= k < q.len(),
    ensures
        forall|i: int, j: int| 0 <= i < j < q.len() - 1 ==> #[trigger] q.remove(k)[i] < #[trigger] q.remove(k)[j],
        forall|i: int, j: int| 0 <= i < j < q.len() - 1 ==> #[trigger] q.drop_first()[i] < #[trigger] q.drop_first()[j],
        forall|i: int, j: int| 0 <= i < j < q.len() + 1 ==> #[trigger] q.push(x)[i] < #[trigger] q.push(x)[j],
{
}

// R5 · an induction whose BOUND MOVES. House numbers along a street grow and lie in (lo, hi], so
// there are at most hi - lo of them. The recursive call on the rest of the street (drop_first)
// is the induction hypothesis, and it changes the CONTEXT only if its requires hold. They hold at
// a NEW lower bound: every later house is above the first one, s[0]. At the old bound lo the
// hypothesis would give lo + (s.len() - 1) <= hi, one short of the goal.
proof fn r5_houses(s: Seq<int>, lo: int, hi: int)
    requires
        lo <= hi,
        forall|i: int| 0 <= i < s.len() ==> lo < #[trigger] s[i] <= hi,
        forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j],
    ensures
        lo + s.len() <= hi,
    decreases s.len(),
{
    if s.len() > 0 {
        r5_houses(s.drop_first(), s[0], hi);  // ◀ R5
    }
}

// R6 · induction over a RUN (H108's R5): the recursive call at k - 1 puts the invariant at
// ls[k - 1] in the CONTEXT; a match on moves[k - 1] calls that step's lemma. Leave needs no lemma
// here: its case is small enough for the verifier inside this function.
proof fn r6_inv_at(ls: Seq<Lift>, moves: Seq<Move>, k: int)
    requires
        lift_run(ls, moves),
        0 <= k < ls.len(),
    ensures
        r1_inv(ls[k]),
    decreases k,
{
    if k > 0 {
        r6_inv_at(ls, moves, k - 1);  // ◀ R6
        match moves[k - 1] {
            Move::Board => r1_board_keeps(ls[k - 1], ls[k]),
            Move::Leave => {},
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 on the van's route: the unloading minutes fit in the shift. The driver starts at
// minute lo and leaves the FIRST stop no earlier than lo plus its boxes; every stop is left by
// minute hi; and a later stop is left at least that stop's boxes after an earlier one. Then all
// the boxes fit between lo and hi. unload peels the first stop, so the induction runs on
// drop_first, and the bound moves to the minute the van left the first stop (R5). Only the first
// stop has a lower bound in the requires: at the new bound, the pairwise fact (R4) is what gives
// the rest of the route its own first-stop requires.
proof fn w1_route(s: Seq<Stop>, lo: int, hi: int)
    requires
        lo <= hi,
        s.len() > 0 ==> lo + s[0].boxes <= s[0].leave,
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).leave <= hi,
        forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).leave + (#[trigger] s[j]).boxes <= s[j].leave,
    ensures
        lo + unload(s) <= hi,
    decreases s.len(),
{
    if s.len() > 0 {
        w1_route(s.drop_first(), s[0].leave, hi);  // ◀ W1
    }
}

// W2 · R6 + an `assert forall` (H108's W3): every lift of a run is ok. The by block calls the
// induction lemma at k; lift_ok is a conjunct of r1_inv, so nothing more is needed. In the
// exercise the by block makes a second call: from the invariant to safety.
proof fn w2_run_ok(ls: Seq<Lift>, moves: Seq<Move>)
    requires
        lift_run(ls, moves),
    ensures
        forall|k: int| 0 <= k < ls.len() ==> lift_ok(#[trigger] ls[k]),
{
    assert forall|k: int| 0 <= k < ls.len() implies lift_ok(#[trigger] ls[k]) by { r6_inv_at(ls, moves, k); }  // ◀ W2
}

} // verus!
