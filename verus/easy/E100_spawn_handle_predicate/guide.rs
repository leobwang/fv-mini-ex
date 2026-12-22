/* Guide for E100 (Hand back a thread's promise).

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
  - From a terminal: `tools/check-file verus/easy/E100_spawn_handle_predicate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E100` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a cap at 100, not a doubling).
Assumed: Verus basics (fn, requires/ensures, u32/u64, match), E072 (Heap cell with a permission) and
E074 (Join a spawned thread).
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};
use vstd::thread::{spawn, JoinHandle};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None beyond vstd: every entry works on heap cells holding a u32.

// ==== Part R ==================================================================================

// R1 · a `move` closure that uses `perm` changes the CONTEXT on both sides. The thread now OWNS the
// permission, so it may touch the cell, and what the function knew about perm (its requires) is
// known in the closure body. The caller has lost perm: using it after the spawn is a Rust error, so
// two threads can never both write the cell. To write, the thread needs a &mut permission, and a
// closure cannot take &mut of a captured variable: rebind it first, `let tracked mut mine = perm;`.
fn r1_give(p: PPtr<u32>, Tracked(perm): Tracked<PointsTo<u32>>) -> (h: JoinHandle<u32>)
    requires
        perm.pptr() == p,  // ◀ R1
    ensures
        forall|v: u32| #[trigger] h.predicate(v) ==> v == 7,
{
    let h = spawn(
        move || -> (v: u32)
            ensures
                v == 7,
        {
            let tracked mut mine = perm;
            // ? p.write(Tracked(&mut perm), 7);
            p.write(Tracked(&mut mine), 7);
            p.read(Tracked(&mine))
        },
    );
    // ? let early = p.read(Tracked(&perm));
    h
}

// R2 · a closure that returns `Tracked(mine)` hands the permission back, and its `ensures` changes
// the CONTEXT of whoever joins: h.predicate(t) implies those clauses about t@, the permission inside
// t, and nothing else. Say which cell it covers (pptr), that the cell holds a value (is_init) and
// which value. The clauses are GOALS for the closure's body. In them, as in the function's ensures,
// perm still means the permission as it was passed in.
fn r2_hand_back(p: PPtr<u32>, Tracked(perm): Tracked<PointsTo<u32>>) -> (h: JoinHandle<
    Tracked<PointsTo<u32>>,
>)
    requires
        perm.pptr() == p,
    ensures
        forall|t: Tracked<PointsTo<u32>>| #[trigger]
            h.predicate(t) ==> t@.pptr() == p && t@.is_init() && t@.value() == 7,
{
    spawn(
        move || -> (t: Tracked<PointsTo<u32>>)
            ensures
                t@.pptr() == p,  // ◀ R2
                t@.is_init(),  // ◀ R2
                t@.value() == 7,  // ◀ R2
        {
            let tracked mut mine = perm;
            // ? assert(mine.is_init());
            p.write(Tracked(&mut mine), 7);
            // ? assert(mine.value() == 7);
            // ? assert(perm.value() == 7);
            Tracked(mine)
        },
    )
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 and the join: a thread caps the number in a cell at 100, and hands the permission
// back. In the Ok arm, `let Tracked(back) = t;` takes the permission out of t, and the thread's
// promise about it is exactly what into_inner (free the cell, return its value) needs.
fn w1_cap(x: u32) -> (r: u32)
    ensures
        r <= 100,
        r <= x,
{
    let (p, Tracked(perm)) = PPtr::new(x);
    let h = spawn(
        move || -> (t: Tracked<PointsTo<u32>>)
            ensures
                t@.pptr() == p,  // ◀ W1
                t@.is_init(),  // ◀ W1
                t@.value() <= 100,  // ◀ W1
                t@.value() <= perm.value(),  // ◀ W1
        {
            let tracked mut mine = perm;
            if p.read(Tracked(&mine)) > 100 {
                p.write(Tracked(&mut mine), 100);
            }
            Tracked(mine)
        },
    );
    match h.join() {
        Ok(t) => {
            let Tracked(back) = t;
            // ? assert(back.value() <= x);
            // ? assert(back.value() == x);
            p.into_inner(Tracked(back))
        },
        Err(_) => 0,
    }
}

} // verus!
