/* Guide for E142 (Iceberg refresh goes to the back).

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
  - From a terminal: `tools/check-file verus/easy/E142_iceberg_replenish/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E142` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a round-robin run queue of
task ids instead of a price level's order queue).
Assumed: Verus basics (fn, requires/ensures, let, if, u64, Vec and v@, struct, spec fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A plain resting order: its id and its leaves (shares still open).
struct Order {
    id: u64,
    leaves: u64,
}

// ==== Part R ==================================================================================

// R1 · a `&mut` struct parameter changes the GOAL LIST: `old(o)` is the struct on entry and
// `final(o)` the struct on return, and every `ensures` about `final(o)` is a goal at the return.
// `o.leaves = e;` changes that one field; every field the body does not assign keeps its old
// value, so `final(o).id == old(o).id` needs no code. In the body, `o` is the current value.
fn r1_reduce(o: &mut Order, q: u64)
    requires
        q <= old(o).leaves,  // ◀ R1
    ensures
        final(o).leaves == old(o).leaves - q,
        final(o).id == old(o).id,
{
    o.leaves = o.leaves - q;  // ◀ R1
    // ? assert(o.id == old(o).id);
    // ? let bad: u64 = o.leaves - 1;
}

// R2 · `v.remove(0)` adds a GOAL, then changes the CONTEXT. The goal is its precondition
// 0 < v.len(). Afterwards v@ is old v@ without its first entry, that is
// old(v)@.subrange(1, old length), the length is one less, and the returned value is the old v[0].
// (`v.push(x)` then appends x at the back: v@ == previous v@.push(x).)
fn r2_pop_front(v: &mut Vec<u64>) -> (x: u64)
    requires
        v.len() > 0,  // ◀ R2
    ensures
        x == old(v)[0],
        final(v)@ == old(v)@.subrange(1, old(v).len() as int),
{
    let x = v.remove(0);
    // ? assert(v@ == old(v)@.subrange(1, old(v).len() as int));
    // ? assert(v.len() == old(v).len() - 1);
    x
}

// R3 · an `if / else` changes the GOAL LIST: each branch ends at its own return, and every
// `ensures` clause is a goal at each of them. A clause `c ==> P` holds by itself in a branch whose
// test rules c out. A branch that does not assign a field leaves it at its old value, so a clause
// about that field must still hold there: here the closing branch must set leaves to 0.
fn r3_close(o: &mut Order, q: u64) -> (closed: bool)
    requires
        q <= old(o).leaves,
    ensures
        final(o).leaves == old(o).leaves - q,
        q < old(o).leaves ==> !closed,
        q == old(o).leaves ==> closed,
{
    if q < o.leaves {
        o.leaves = o.leaves - q;
        false
    } else {
        // ? assert(q == o.leaves);
        o.leaves = 0;  // ◀ R3
        true
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a round-robin run queue of task ids, front first. The task at the front ran
// one time slice. If it finished it leaves the queue; otherwise it goes to the back. Both cases
// start with remove(0) (R2); only the second pushes the id back (R3's case split).
fn w1_requeue(v: &mut Vec<u64>, finished: bool)
    requires
        v.len() > 0,
    ensures
        finished ==> final(v)@ == old(v)@.subrange(1, old(v).len() as int),
        !finished ==> final(v)@ == old(v)@.subrange(1, old(v).len() as int).push(old(v)[0]),
{
    let front = v.remove(0);
    if !finished {
        v.push(front);  // ◀ W1
    }
}

} // verus!
