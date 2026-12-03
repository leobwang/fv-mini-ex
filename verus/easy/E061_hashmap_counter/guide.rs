/* Guide for E061 (HashMap counter).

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
  - From a terminal: `tools/check-file verus/easy/E061_hashmap_counter/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E061` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined with contains_key and remove, on objects that are not the exercise's
(no counts, no + 1).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final), Option with match
(E020), and the spec Map with map![..], contains_key, m[k] and insert (E022).
*/
use vstd::prelude::*;
use std::collections::HashMap;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A stock table: HashMap<u64, u32> from an item number to how many of that item are in stock.
// No spec fns are needed: vstd specifies HashMap through its view m@, a spec Map<u64, u32>.

// ==== Part R ==================================================================================

// R1 · `HashMap::new()`, `m.insert(k, v)` and the view `m@` change the CONTEXT. m@ is a spec
// Map<K, V> (E022) holding exactly the map's entries. After `let mut m = HashMap::new();`, m@ is
// the empty Map. After `m.insert(k, v);`, m@ is the old m@.insert(k, v): k now maps to v, an old
// value for k is replaced, and every other key is unchanged.
fn r1_insert() -> (m: HashMap<u64, u32>)
    ensures
        m@ == map![7u64 => 1u32, 9u64 => 5u32],
{
    let mut m: HashMap<u64, u32> = HashMap::new();
    // ? assert(m@ == Map::<u64, u32>::empty());
    m.insert(7, 3);
    // ? assert(m@.contains_key(9));
    m.insert(9, 5);  // ◀ R1
    // ? assert(m@[7] == 3 && m@[9] == 5);
    m.insert(7, 1);  // ◀ R1
    // ? assert(m@.len() == 2);
    m
}

// R2 · `m.get(&k)` changes the CONTEXT of each arm of a match on its result. It returns an
// Option<&V>: Some(v) exactly when m@.contains_key(k), and then v is a reference to the stored
// value, *v == m@[k]. None exactly when k is absent. Before the match neither case is known.
// Indexing `m[&k]` compiles, but its precondition cannot be proved at this pin: read with get.
fn r2_get(m: &HashMap<u64, u32>, k: u64, d: u32) -> (r: u32)
    ensures
        r == if m@.contains_key(k) { m@[k] } else { d },
{
    let mut r: u32 = d;
    // ? assert(m@.contains_key(k));
    match m.get(&k) {
        Some(v) => {
            // ? assert(m@.contains_key(k) && *v == m@[k]);
            r = *v;  // ◀ R2
            // ? let bad: u32 = m[&k];
        },
        None => {
            // ? assert(!m@.contains_key(k));
        },
    }
    r
}

// ==== Part W ==================================================================================

// W1 · R1 + `m.contains_key(&k)`: add an item with stock n only if it is not listed yet.
// `m.contains_key(&k)` returns a bool equal to m@.contains_key(k).
fn w1_add_new(m: &mut HashMap<u64, u32>, k: u64, n: u32)
    ensures
        final(m)@ == if old(m)@.contains_key(k) { old(m)@ } else { old(m)@.insert(k, n) },
{
    if !m.contains_key(&k) {
        m.insert(k, n);  // ◀ W1
    }
}

// W2 · R1 + `m.remove(&k)`: move the stock listed under item a to item b. `m.remove(&k)` makes
// m@ the old m@.remove(k) and returns the removed value: Some(old m@[k]) if k was present, else
// None. Unlike get, it returns the value itself, not a reference.
fn w2_rename(m: &mut HashMap<u64, u32>, a: u64, b: u64)
    ensures
        final(m)@ == if old(m)@.contains_key(a) { old(m)@.remove(a).insert(b, old(m)@[a]) } else { old(m)@ },
{
    match m.remove(&a) {
        Some(n) => {
            m.insert(b, n);  // ◀ W2
        },
        None => {},
    }
}

} // verus!
