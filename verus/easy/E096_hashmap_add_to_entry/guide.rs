/* Guide for E096 (Add to a HashMap entry).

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
  - From a terminal: `tools/check-file verus/easy/E096_hashmap_add_to_entry/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E096` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined with an if, on objects that are not the exercise's (no sums, no u64
values, no default 0).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final), the spec Map with
contains_key, m[k] and insert (E022), and std HashMap with its view m@, get and insert (E061).
*/
use vstd::prelude::*;
use std::collections::HashMap;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A points table: HashMap<u64, u32> from a player number to that player's points. A player who
// is not in the table yet joins with 100 points. No spec fns are needed: vstd specifies HashMap
// and its entry API through the view m@, a spec Map<u64, u32>.

// ==== Part R ==================================================================================

// R1 · `m.entry(k).or_insert(v0);` changes the CONTEXT: afterwards k is in m@. If k was absent it
// was added with the value v0; if it was present its value is unchanged. m@.dom() is the key set
// of the Map, so m@.dom().contains(k) is the same fact as m@.contains_key(k).
fn r1_join(m: &mut HashMap<u64, u32>, k: u64)
    ensures
        final(m)@ == if old(m)@.dom().contains(k) { old(m)@ } else { old(m)@.insert(k, 100) },
{
    // ? assert(old(m)@.dom().contains(k) == old(m)@.contains_key(k));
    // ? assert(old(m)@.dom().contains(k));
    m.entry(k).or_insert(100);  // ◀ R1
    // ? assert(m@.dom().contains(k));
    // ? assert(m@[k] == 100);
}

// R2 · `let r = m.entry(k).or_insert(v0);` changes the CONTEXT: r is a mutable reference
// &mut u32 to k's value inside the map, and *r reads it: *r == old(m)@[k] when k was present,
// *r == v0 when it was absent. Neither case is known on its own, only the two implications.
fn r2_points(m: &mut HashMap<u64, u32>, k: u64) -> (n: u32)
    ensures
        n == if old(m)@.dom().contains(k) { old(m)@[k] } else { 100 },
{
    let mut n: u32 = 0;
    let r = m.entry(k).or_insert(100);
    // ? assert(*r == 100);
    // ? assert(old(m)@.dom().contains(k) ==> *r == old(m)@[k]);
    n = *r;  // ◀ R2
    n
}

// R3 · `*r = e;` changes the CONTEXT: it writes e into the map's slot for k. Once r is no longer
// used, the verifier knows m@ == old(m)@.insert(k, e), whatever k held before. Copying the value
// out (`let mut c = *r; c = e;`) changes only the copy, never the map.
fn r3_set(m: &mut HashMap<u64, u32>, k: u64)
    ensures
        final(m)@ == old(m)@.insert(k, 5),
{
    let r = m.entry(k).or_insert(100);
    *r = 5;  // ◀ R3
    // ? assert(m@ == old(m)@.insert(k, 5));
}

// R4 · exec arithmetic on *r adds an OVERFLOW goal: `*r * 2` must stay below 2^32. What is known
// about *r is R2's two cases, so a `requires` bounding a present value covers one case, and the
// default (100) the other. The `ensures` computes in int, so it casts back with `as u32`.
fn r4_double(m: &mut HashMap<u64, u32>, k: u64)
    requires
        old(m)@.dom().contains(k) ==> old(m)@[k] <= 1000,  // ◀ R4
    ensures
        final(m)@ == old(m)@.insert(k, ((if old(m)@.dom().contains(k) { old(m)@[k] } else { 100 }) * 2) as u32),
{
    let r = m.entry(k).or_insert(100);
    // ? assert(*r <= 1000);
    *r = *r * 2;
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + `if`: cap a player's points at 1000 (a new player joins with 100). The write
// happens in one branch only; in the other, k still holds what or_insert left there (R1).
fn w1_cap(m: &mut HashMap<u64, u32>, k: u64)
    ensures
        final(m)@ == old(m)@.insert(k, if !old(m)@.dom().contains(k) { 100 } else if old(m)@[k] > 1000 { 1000 } else { old(m)@[k] }),
{
    let r = m.entry(k).or_insert(100);
    if *r > 1000 {
        *r = 1000;  // ◀ W1
    }
}

} // verus!
