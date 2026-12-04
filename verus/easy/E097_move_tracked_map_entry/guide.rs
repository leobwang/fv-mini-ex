/* Guide for E097 (Move a permission between keys).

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
  - From a terminal: `tools/check-file verus/easy/E097_move_tracked_map_entry/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E097` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pages, no moving).
Assumed: Verus basics (proof fn, requires/ensures, the spec type Map<K, V> with contains_key and
m[k], `&mut` parameters with old/final) and E071 (tracked values, `let tracked`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A front desk keeps access passes in a tracked map from slot numbers to passes. desk::Pass is a
// tracked token like the exercise's permission: its field is private to mod desk and the module
// exports no constructor, so code outside desk can move a Pass but never make or copy one. Every
// Pass in these entries comes in as a tracked parameter or out of a map.
pub mod desk {
    use vstd::prelude::*;

    pub tracked struct Pass {
        ghost door: nat,
    }

    impl Pass {
        pub closed spec fn door(self) -> nat {
            self.door
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `let tracked t = m.tracked_remove(k);` and `m.tracked_insert(k, t);` change the CONTEXT,
// and a whole-map `ensures *final(m) == …` reads them as spec map operations. After
// tracked_remove (which requires m.contains_key(k)), *m == the previous m.remove(k) and t is the
// value that was at k. After tracked_insert, *m == the previous m.insert(k, t). Inside the body
// `*m` is the map as it stands. A whole-map clause pins every key at once: what was removed, what
// was added, and that nothing else changed.
proof fn r1_reissue(tracked m: &mut Map<nat, desk::Pass>, tracked fresh: desk::Pass, k: nat) -> (tracked out: desk::Pass)
    requires
        old(m).contains_key(k),
    ensures
        *final(m) == old(m).insert(k, fresh),
        out == old(m)[k],
{
    let tracked t = m.tracked_remove(k);
    // ? assert(*m == old(m).remove(k));
    // ? assert(!m.contains_key(k));
    m.tracked_insert(k, fresh);  // ◀ R1
    t
}

// R2 · a conditional take into a tracked Option changes the CONTEXT. `let tracked mut o = None;`
// starts the result, and `if m.contains_key(k) { o = Some(m.tracked_remove(k)); }` fills it only
// when the key is there: proof code may branch on a spec condition, and inside the branch the
// condition is known, which is exactly tracked_remove's precondition. Returning
// `-> (tracked o: Option<desk::Pass>)` hands the value back to the caller, whose ensures say which case
// happened (`o == Some(..)`, `o is None`).
proof fn r2_take(tracked m: &mut Map<nat, desk::Pass>, k: nat) -> (tracked o: Option<desk::Pass>)
    ensures
        *final(m) == old(m).remove(k),
        old(m).contains_key(k) ==> o == Some(old(m)[k]),
        !old(m).contains_key(k) ==> o is None,
{
    let tracked mut o: Option<desk::Pass> = None;
    // ? let tracked x = m.tracked_remove(k);
    if m.contains_key(k) {
        // ? assert(m.contains_key(k));
        o = Some(m.tracked_remove(k));  // ◀ R2
    }
    o
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: install the pass b at slot k, handing back the pass that was there, if any.
// Take first (R2), then insert (R1). tracked_insert overwrites, and a tracked value may be dropped
// (used at most once, not exactly once): without the take, the old pass vanishes with no error,
// and only the clause about prev notices.
proof fn w1_install(tracked m: &mut Map<nat, desk::Pass>, tracked b: desk::Pass, k: nat) -> (tracked prev: Option<desk::Pass>)
    ensures
        *final(m) == old(m).insert(k, b),
        old(m).contains_key(k) ==> prev == Some(old(m)[k]),
        !old(m).contains_key(k) ==> prev is None,
{
    let tracked mut prev: Option<desk::Pass> = None;
    if m.contains_key(k) {
        prev = Some(m.tracked_remove(k));  // ◀ W1
    }
    m.tracked_insert(k, b);  // ◀ W1
    prev
}

} // verus!
