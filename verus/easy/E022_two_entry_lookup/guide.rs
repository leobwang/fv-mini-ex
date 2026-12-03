/* Guide for E022 (Two-entry lookup).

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
  - From a terminal: `tools/check-file verus/easy/E022_two_entry_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E022` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: Verus basics (exec fn, requires/ensures, proof fn, u32/u64, the spec integer int with
literals like 7int, assert, if-else expressions).
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `map![a => x, b => y]` is the spec map `Map::empty().insert(a, x).insert(b, y)`, and `m[k]`
// is its value at a key k in its domain. It changes the GOAL: a clause that mentions the literal is
// a clause about that chain of inserts. A later insert at the same key OVERWRITES the earlier one,
// so the value at the first key a is x only when a != b; if a == b it is y.
proof fn r1_first_key(a: int, b: int)
    requires
        a != b,  // ◀ R1
    ensures
        map![a => 7int, b => 9int][a] == 7,
{
    // ? assert(map![a => 7int, b => 9int] == Map::<int, int>::empty().insert(a, 7int).insert(b, 9int));
    // ? assert(map![a => 7int, b => 9int][b] == 9);
    // ? assert(map![a => 7int, a => 9int][a] == 9);
}

// R2 · `m.dom()` is the set of keys of m, and `m.dom().contains(k)` says k is a key. It changes the
// GOAL: for a literal, `map![a => x, b => y].dom().contains(c)` holds exactly when c == a or
// c == b, whatever the values. So c is NOT a key only when it differs from both keys. The
// domain of a two-entry literal may have one element: a and b may be equal.
proof fn r2_not_a_key(a: int, b: int, c: int)
    requires
        c != a,
        c != b,  // ◀ R2
    ensures
        !map![a => 1int, b => 2int].dom().contains(c),
{
    // ? assert(map![a => 1int, b => 2int].dom().contains(b));
    // ? assert(map![a => 1int, b => 2int].dom().len() == 2);
}

// R3 · `Option<T>` in a contract: `r is Some` says r holds a value, `r->0` is that value. They
// change the GOAL LIST: `r is Some <==> P` asks for Some exactly when P holds (both directions),
// and `r is Some ==> r->0 == e` asks for the right value only when r is Some. `r->0` of a None is
// some unknown value, so a fact about it is provable only under `r is Some`.
fn r3_checked_div(x: u32, y: u32) -> (r: Option<u32>)
    ensures
        r is Some <==> y != 0,
        r is Some ==> r->0 == x / y,
{
    let mut r: Option<u32> = None;
    if y != 0 { r = Some(x / y); }  // ◀ R3
    // ? assert(r is None ==> y == 0);
    // ? assert(r->0 == x / y);
    r
}

} // verus!
