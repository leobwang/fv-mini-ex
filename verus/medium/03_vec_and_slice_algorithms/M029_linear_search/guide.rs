/* Guide for M029 (Linear search).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M029_linear_search/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M029` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no key, no first occurrence).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, usize/u32/u64, Vec and
v@, spec code on int).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// No spec functions of its own: the entries work on plain numbers and Vec<u32>s, with properties
// such as "below a bound b", "even" and "equal to the next element".

// ==== Part R ==================================================================================

// R1 · `ensures match r { Some(h) => P(h), None => Q }` changes the GOAL LIST: at each return the
// verifier proves only the arm for the value returned. A `return Some(..)` must give P for that
// value; a `return None` (or a final `None`) must give Q. After `if c { return ..; }` the code
// below knows `!c`.
fn r1_half(x: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(h) => h + h == x,
            None => x % 2 == 1,
        },
{
    if x % 2 == 0 {
        return Some(x / 2);  // ◀ R1
    }
    // ? assert(x % 2 == 1);
    None
}

// R2 · `while c decreases e { … }` changes the GOAL LIST: a while loop must say why it stops.
// Every pass must make `e` smaller while keeping it >= 0; for an index walking up to n, that is
// `n - i`. After the loop the verifier knows the negated guard `!c`, and nothing more about `i`
// unless an invariant says so.
fn r2_walk(n: u64) {
    let mut i: u64 = 0;
    while i < n
        decreases n - i,  // ◀ R2
    {
        i += 1;
    }
    // ? assert(i >= n);
    // ? assert(i == n);
}

// R3 · `invariant forall|k: int| 0 <= k < i ==> P(v[k])` changes the GOAL LIST: it records what the
// scan has learned so far, "every element before i has P". It holds at i = 0 (nothing scanned),
// one pass keeps it once v[i] is known to have P, and after the loop (i >= v.len()) it covers the
// whole Vec. In spec code `v[k]` takes an int index.
fn r3_all_below(v: &Vec<u32>, b: u32) -> (r: bool)
    ensures
        r ==> forall|k: int| 0 <= k < v.len() ==> v[k] < b,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] < b,  // ◀ R3
        decreases v.len() - i,
    {
        if v[i] >= b {
            return false;
        }
        // ? assert(v[i as int] < b);
        i += 1;
    }
    true
}

// R4 · `return` inside a loop changes the GOAL LIST: on that path the loop ends, so the invariant
// need not hold again; the postcondition must hold right there, from the invariant at the start
// of this pass and what the body has learned (here: v[i] is odd). Without the return the pass
// goes on, and the invariant must survive an element that breaks it.
fn r4_all_even(v: &Vec<u32>) -> (r: bool)
    ensures
        r <==> forall|k: int| 0 <= k < v.len() ==> v[k] % 2 == 0,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] % 2 == 0,
        decreases v.len() - i,
    {
        if v[i] % 2 == 1 {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> v[k] % 2 == 0));
            return false;  // ◀ R4
        }
        i += 1;
    }
    true
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: two Vecs of the same length; return SOME position where they agree, or
// None when they agree nowhere. The invariant says they differ at every position before i; the
// early return proves the Some arm; the final None proves the None arm from the invariant.
fn w1_agree(a: &Vec<u32>, b: &Vec<u32>) -> (r: Option<usize>)
    requires
        a.len() == b.len(),
    ensures
        match r {
            Some(p) => p < a.len() && a[p as int] == b[p as int],
            None => forall|k: int| 0 <= k < a.len() ==> a[k] != b[k],
        },
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            a.len() == b.len(),
            forall|k: int| 0 <= k < i ==> a[k] != b[k],  // ◀ W1
        decreases a.len() - i,
    {
        if a[i] == b[i] {
            return Some(i);  // ◀ W1
        }
        i += 1;
    }
    None
}

} // verus!
