/* Guide for M227 (Header-only version check tears).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/18_rdma_and_interconnects/M227_header_version_torn_read/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M227` runs every experiment and prints what it says.
  - To try a step of the exercise on its own, copy solution.rs or your problem.rs somewhere, edit
    the copy, and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a lift with a door and one
call button; no cache lines, no versions, no reads, no writer).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs and enums, `x is V`, Seq).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
spec fn even(n: nat) -> bool {
    n % 2 == 0
}

// A lift: the floor it is at, whether its door is open, and the floor its one call button asks
// for (None: nobody pressed it).
pub struct Lift {
    pub floor: nat,
    pub open: bool,
    pub call: Option<nat>,
}

pub enum Move {
    Up,
    Open,
    Press(nat),
}

spec fn lift_init(l: Lift) -> bool {
    &&& l.floor == 0
    &&& !l.open
    &&& l.call is None
}

// The lift moves only with its door shut.
spec fn up(l: Lift, l2: Lift) -> bool {
    &&& !l.open
    &&& l2 == Lift { floor: l.floor + 1, ..l }
}

spec fn open(l: Lift, l2: Lift) -> bool {
    &&& !l.open
    &&& l2 == Lift { open: true, ..l }
}

spec fn press(l: Lift, l2: Lift, f: nat) -> bool {
    &&& l.call is None
    &&& l2 == Lift { call: Some(f), ..l }
}

spec fn lift_next(l: Lift, l2: Lift, m: Move) -> bool {
    match m {
        Move::Up => up(l, l2),
        Move::Open => open(l, l2),
        Move::Press(f) => press(l, l2, f),
    }
}

// A trip: states ls from lift_init, with ms[k] the move from ls[k] to ls[k + 1].
spec fn is_trip(ls: Seq<Lift>, ms: Seq<Move>) -> bool {
    &&& ls.len() >= 1
    &&& ms.len() == ls.len() - 1
    &&& lift_init(ls[0])
    &&& forall|k: int| 0 <= k < ms.len() ==> lift_next(ls[k], ls[k + 1], #[trigger] ms[k])
}

// ==== Part R ==================================================================================

// R1 · an `exists` in an ensures adds a goal the solver does not search for: it proves
// `exists|n| P(n)` only from a known fact about one particular value, and only when that fact
// mentions the exists' TRIGGER, the term Verus picked to match on (here even(n); a call of a
// spec fn on the bound variable is the usual pick). `assert(even(6));` gives it the witness 6;
// `3 < 6` alone mentions no even(..) and proves nothing about the exists.
proof fn r1_witness()
    ensures
        exists|n: nat| 3 < n && even(n),
{
    assert(3 < 6);
    // ? assert(even(3));
    assert(even(6));  // ◀ R1
}

// R2 · struct update syntax `Lift { floor: e, ..l }` builds a value in spec code that changes
// the CONTEXT: its named field is e, and every field it does not name is l's. So a step written
// as `l2 == Lift { floor: l.floor + 1, ..l }` is met by exactly that literal, and the witness
// for "some next state exists" is the step's own right-hand side.
proof fn r2_update(l: Lift)
    requires
        !l.open,
    ensures
        exists|l2: Lift| up(l, l2),
{
    // ? assert(Lift { floor: l.floor + 1, ..l }.call == l.call);
    // ? assert(up(l, Lift { floor: l.floor + 1, open: l.open, call: None }));
    assert(up(l, Lift { floor: l.floor + 1, ..l }));  // ◀ R2
}

// R3 · a literal `seq![x, y, z]` changes the CONTEXT: its length, its entries at literal
// indices, and its last entry are known, and a `forall` over its indices is proved by trying
// each index in turn, with no help. An index past the end is an unknown value. No step: the
// solver needs none here, so the entry is probes only.
proof fn r3_literal() {
    let s = seq![4nat, 7, 9];
    // ? assert(s.len() == 3 && s[1] == 7 && s.last() == 9);
    // ? assert(forall|k: int| 0 <= k < 3 ==> s[k] > 3);
    // ? assert(s[3] == 0);
}

// R4 · an Option field in spec code: `o is Some` tests the variant and `o->0` reads its
// payload. These change the CONTEXT only for a value known to be Some: the payload of a None is
// an unknown value, neither 0 nor anything else. No step, probes only.
proof fn r4_option() {
    let a: Option<nat> = Some(5);
    let b: Option<nat> = None;
    // ? assert(a is Some && a->0 == 5 && b is None);
    // ? assert(b->0 == 0);
    // ? assert(b->0 != 0);
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a trip that ends with the door open at floor 2 and the button pressed.
//   Name each state, built from the one before with struct update (R2); collect states and moves
//   in seq! literals (R3); assert the exists body at them, mentioning the trigger is_trip(ls, ms)
//   (R1). The solver checks every move of the literal trip by itself. When it fails, the tree
//   cannot say which k is wrong: assert lift_next(ls[k], ls[k + 1], ms[k]) for one k at a time.
proof fn w1_trip()
    ensures
        exists|ls: Seq<Lift>, ms: Seq<Move>|
            is_trip(ls, ms) && ls.last().floor == 2 && ls.last().open && ls.last().call is Some,
{
    let l0 = Lift { floor: 0, open: false, call: None };
    let l1 = Lift { call: Some(2), ..l0 };
    let l2 = Lift { floor: 1, ..l1 };
    let l3 = Lift { floor: 2, ..l2 };
    let l4 = Lift { open: true, ..l3 };
    let ls = seq![l0, l1, l2, l3, l4];
    let ms = seq![Move::Press(2), Move::Up, Move::Up, Move::Open];
    // ? assert(lift_next(ls[2], ls[3], ms[2]));
    // ? assert(lift_next(ls[3], ls[4], Move::Up));
    assert(is_trip(ls, ms) && ls.last().floor == 2 && ls.last().open && ls.last().call is Some);  // ◀ W1
}

} // verus!
