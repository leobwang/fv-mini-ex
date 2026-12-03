/* Guide for E063 (Exec equality on enums).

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
  - From a terminal: `tools/check-file verus/easy/E063_exec_equality_on_enums/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E063` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no traffic lights).
Assumed: Verus basics (fn, requires/ensures, Vec and its view v@, v[i]), enums and `match`
(E023), and `==` in spec code.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Dir: a compass direction, an enum with four variants and no data.
// Cell: a square of a grid, a struct with two fields.
// Each keeps its usual derives (PartialEq, Eq: exec `==` compiles; Clone, Copy: values are copied,
// so `v[i]` reads an entry out of a Vec) on one line, and Structural on a line of its own.

#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Structural)]  // ◀ R1
pub enum Dir {
    North,
    East,
    South,
    West,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Structural)]  // ◀ W1
pub struct Cell {
    pub row: u8,
    pub col: u8,
}

// ==== Part R ==================================================================================

// R1 · `#[derive(Structural)]` changes the CONTEXT after an exec `==` or `!=` on the type. Exec
// `a == b` calls the type's PartialEq::eq, which is ordinary code: without Structural the
// verifier knows nothing about the bool it returns. With Structural (allowed only when every
// field is itself Structural; Verus checks that) exec `a == b` is known to equal spec `a == b`,
// the same variant with the same fields.
fn r1_is_north(d: Dir) -> (r: bool)
    ensures
        r <==> d == Dir::North,
{
    let r = d == Dir::North;
    // ? assert(r == (d == Dir::North));
    // ? assert(r ==> d is North);
    r
}

// ==== Part W ==================================================================================

// W1 · R1 on a struct stored in a Vec: v[i] copies the Cell out (Copy), and exec `==` on two
// Cells means spec `==`: every field equal.
fn w1_same_cell(v: &Vec<Cell>, i: usize, j: usize) -> (r: bool)
    requires
        i < v.len(),
        j < v.len(),
    ensures
        r <==> v@[i as int] == v@[j as int],
{
    let same = v[i] == v[j];
    // ? assert(same ==> v@[i as int].col == v@[j as int].col);
    // ? assert(v@[i as int].row == v@[j as int].row ==> same);
    same
}

} // verus!
