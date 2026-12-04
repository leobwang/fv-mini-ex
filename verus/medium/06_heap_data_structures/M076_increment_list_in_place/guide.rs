/* Guide for M076 (Increment every node in place).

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
  - From a terminal: `tools/check-file verus/medium/06_heap_data_structures/M076_increment_list_in_place/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M076` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Node, no + 1).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, recursive spec fns with decreases), Rust structs, Option, Box and `match`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A chain of cells: None is the empty chain, Some(k) is a cell holding k.n followed by the chain
// k.rest. nums(c) is the sequence of its numbers. In spec code a Box is invisible: `k.n` and
// `k.rest` work on a `Box<Cell>` directly. nums unfolds one level by itself: for Some(k) the
// verifier knows nums(c) == seq![k.n] + nums(k.rest), but not what a given index of that is
// until the index appears in a line.
struct Cell {
    n: u32,
    rest: Option<Box<Cell>>,
}

spec fn nums(c: Option<Box<Cell>>) -> Seq<u32>
    decreases c,
{
    match c {
        None => seq![],
        Some(k) => seq![k.n] + nums(k.rest),
    }
}

// ==== Part R ==================================================================================

// R1 · `match l { Some(k) => …, None => … }` on `l: &mut Option<Box<Cell>>` binds `k: &mut
// Box<Cell>`, and `k.n = v;` writes the cell in place. That changes the CONTEXT: afterwards the
// verifier knows *l is the old chain with that one field changed, and at the return *final(l) is
// that value. *old(l) stays the chain at the start; the cell's other field is unchanged.
fn r1_set_head(l: &mut Option<Box<Cell>>)
    ensures
        nums(*final(l)).len() == nums(*old(l)).len(),
        *old(l) is Some ==> nums(*final(l))[0] == 7,
{
    match l {
        Some(k) => {
            k.n = 7;  // ◀ R1
            // ? assert(k.rest == old(l)->0.rest);
        },
        None => {},
    }
}

// R2 · a recursive call on `&mut k.rest` changes the CONTEXT like any call with `&mut`: the
// callee's `requires` (about its old value, the current k.rest) is a GOAL at the call, and
// afterwards its `ensures` about the new k.rest are known. The verifier also knows that *final(l)
// is this cell with that new rest, so facts about the tail become facts about the whole chain
// without a line from you. A recursive fn needs `decreases`; on a `&mut` parameter write
// `decreases *l` (the chain at the start; `decreases l` is an internal error). The call on
// `&mut k.rest` is on a smaller chain. Calling on l itself is not.
fn r2_zero_all(l: &mut Option<Box<Cell>>)
    ensures
        nums(*final(l)).len() == nums(*old(l)).len(),
        forall|i: int| 0 <= i < nums(*final(l)).len() ==> nums(*final(l))[i] == 0,
    decreases *l,  // ◀ R2
{
    match l {
        Some(k) => {
            k.n = 0;
            r2_zero_all(&mut k.rest);  // ◀ R2
            // ? assert(nums(k.rest).len() == nums(old(l)->0.rest).len());
        },
        None => {
            // ? r2_zero_all(l);
        },
    }
}

// R3 · a `forall` in `requires` (or anywhere in the CONTEXT) is used only at terms that match its
// trigger, here nums(*old(l))[i]. The cell's field k.n is the same number as nums(*old(l))[0], but
// no line says so, so the bound k.n < 1000 is not known. `assert(nums(*old(l))[0] == k.n);`
// mentions index 0: the verifier proves it by unfolding nums, the forall fires at 0, and the
// bound on k.n follows. Here it keeps `4 * k.n` from overflowing.
fn r3_quadruple_head(l: &mut Option<Box<Cell>>)
    requires
        forall|i: int| 0 <= i < nums(*old(l)).len() ==> nums(*old(l))[i] < 1000,
    ensures
        nums(*final(l)).len() == nums(*old(l)).len(),
{
    match l {
        Some(k) => {
            // ? assert(k.n < 1000);
            assert(nums(*old(l))[0] == k.n);  // ◀ R3
            k.n = 4 * k.n;
        },
        None => {},
    }
}

// R4 · `assert(nums(c->0.rest) =~= nums(c).drop_first());` changes the CONTEXT. A forall about
// the whole chain gives a forall about its tail only through an index shift: index i of the tail
// is index i + 1 of the chain. The verifier does not find that shift by itself. Saying that the
// tail's sequence is the chain's sequence without its first element (`drop_first`, compared
// element by element with `=~=`) supplies it, and the forall then fires at every i + 1.
proof fn r4_tail(c: Option<Box<Cell>>)
    requires
        c is Some,
        forall|i: int| 0 <= i < nums(c).len() ==> nums(c)[i] < 1000,
    ensures
        forall|i: int| 0 <= i < nums(c->0.rest).len() ==> nums(c->0.rest)[i] < 1000,
{
    // ? assert(nums(c->0.rest).len() > 0 ==> nums(c->0.rest)[0] < 1000);
    assert(nums(c->0.rest) =~= nums(c).drop_first());  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 on a shared reference `c: &Option<Box<Cell>>` (no old/final): add up a chain of
// at most 1000 numbers, each below 1000. The head's bound (R3) is needed for the result's bound,
// and the tail's bound (R4) for the recursive call's `requires`. The length bound passes down by
// itself: nums(k.rest) is one shorter.
fn w1_bounded_sum(c: &Option<Box<Cell>>) -> (s: u64)
    requires
        nums(*c).len() <= 1000,
        forall|i: int| 0 <= i < nums(*c).len() ==> nums(*c)[i] < 1000,
    ensures
        s <= 1000 * nums(*c).len(),
    decreases *c,
{
    match c {
        Some(k) => {
            assert(nums(*c)[0] == k.n);  // ◀ W1
            assert(nums(k.rest) =~= nums(*c).drop_first());  // ◀ W1
            k.n as u64 + w1_bounded_sum(&k.rest)
        },
        None => 0,
    }
}

} // verus!
