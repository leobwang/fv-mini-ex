/* Guide for E099 (A points-to agrees with its authority).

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
  - From a terminal: `tools/check-file verus/easy/E099_ghost_map_points_to_agree/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E099` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a table whose whole map is given).
Assumed: Verus basics (proof fn, requires/ensures, spec Map with contains_key and m[k], map!
literals, tracked parameters).
*/
use vstd::prelude::*;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Every entry works on one ghost table from nat keys to int values, held as two kinds of tracked
// (proof-only, uncopyable) values:
//   a: &GhostMapAuth<nat, int>    the authority: a@ is the whole table, a Map<nat, int>
//   p: &GhostPointsTo<nat, int>   one entry of a table: p.key() maps to p.value()
// a.id() and p.id() name the table each belongs to (a vstd::resource::Loc).

// ==== Part R ==================================================================================

// R1 · `p.agree(a);` changes the CONTEXT. It is a proof fn of GhostPointsTo: it adds the goal
// p.id() == a.id() (R2), then a@.contains_key(p.key()) and a@[p.key()] == p.value() are known.
// Before the call nothing ties p to a@: the two are separate values to the verifier.
proof fn r1_entry_positive(tracked a: &GhostMapAuth<nat, int>, tracked p: &GhostPointsTo<nat, int>)
    requires
        p.id() == a.id(),
        forall|k: nat| #[trigger] a@.contains_key(k) ==> a@[k] > 0,
    ensures
        p.value() > 0,
{
    // ? assert(a@.contains_key(p.key()));
    p.agree(a);  // ◀ R1
}

// R2 · `p.id() == a.id()` in `requires` changes the CONTEXT: it says that p is an entry of a's
// table and not of another one. agree's only `requires` is that equality, so it is the goal the
// call adds. With two authorities a and b, the id picks the one p agrees with.
proof fn r2_which_table(
    tracked a: &GhostMapAuth<nat, int>,
    tracked b: &GhostMapAuth<nat, int>,
    tracked p: &GhostPointsTo<nat, int>,
)
    requires
        p.id() == b.id(),  // ◀ R2
    ensures
        b@.contains_key(p.key()),
{
    // ? p.agree(a);
    p.agree(b);
}

// ==== Part W ==================================================================================

// W1 · R2 + R1 on a table whose whole map is known: the only key is 3, holding 7, so an entry of
// that table can only be 3 -> 7.
proof fn w1_only_entry(tracked a: &GhostMapAuth<nat, int>, tracked p: &GhostPointsTo<nat, int>)
    requires
        p.id() == a.id(),
        a@ == map![3nat => 7int],
    ensures
        p.key() == 3,
        p.value() == 7,
{
    p.agree(a);  // ◀ W1
}

} // verus!
