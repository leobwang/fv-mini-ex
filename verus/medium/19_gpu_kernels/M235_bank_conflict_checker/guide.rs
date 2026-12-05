/* Guide for M235 (Bank-conflict checker with broadcast).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M235_bank_conflict_checker/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M235` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (framebuffer pixels and tiles,
not lanes and banks).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec, v@,
spec fn), `vec![x; n]` and `v.set(i, x)`, `exists` (E014).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A framebuffer row of 64 pixel columns is cut into 8 tiles of 8 columns: column c (0 <= c < 64)
// lies in tile tile(c) = c / 8.
pub open spec fn tile(c: int) -> int {
    c / 8
}

// A row of pixel values is uniform when any two of its pixels are equal.
pub open spec fn uniform(px: Seq<u32>) -> bool {
    forall|a: int, b: int| #![trigger px[a], px[b]]
        0 <= a < px.len() && 0 <= b < px.len() ==> px[a] == px[b]
}

// ==== Part R ==================================================================================

// R1 · `ensures r <==> P` on a bool result changes the GOAL LIST: every `return true` must prove
// P, and every `return false` must prove !P, that is, show a counterexample. Here P is a forall,
// so `return true` after the loop needs an invariant that carries P for the scanned part, and the
// early `return false` needs the element that breaks P (v[i], which the code just read).
fn r1_no_zero(v: &Vec<u32>) -> (ok: bool)
    ensures
        ok <==> forall|k: int| 0 <= k < v.len() ==> v[k] != 0,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < i ==> v[k] != 0,  // ◀ R1
    {
        if v[i] == 0 {
            // ? assert(!(forall|k: int| 0 <= k < v.len() ==> v[k] != 0));
            return false;
        }
    }
    true
}

// R2 · a lookup table filled in a loop needs the invariant "every element scanned so far is
// recorded in the table", `forall|k: int| 0 <= k < i ==> seen[key(v[k])]`, plus the table's
// length. It changes the GOAL LIST: `set` at index key(v[i]) records the new element and leaves
// every other slot alone, so the invariant is kept; the length says each `set` is in range.
fn r2_mark_tiles(v: &Vec<u32>) -> (seen: Vec<bool>)
    requires
        forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
    ensures
        seen.len() == 8,
        forall|k: int| 0 <= k < v.len() ==> seen[tile(v[k] as int)],
{
    let mut seen: Vec<bool> = vec![false; 8];
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
            seen.len() == 8,  // ◀ R2
            forall|k: int| 0 <= k < i ==> seen[tile(v[k] as int)],  // ◀ R2
    {
        seen.set((v[i] / 8) as usize, true);
    }
    seen
}

// R3 · `exists` inside an invariant: "every marked slot was marked by some element scanned so
// far", `forall|t: int| 0 <= t < 8 && seen[t] ==> exists|k: int| 0 <= k < i && key(v[k]) == t`.
// It changes the GOAL LIST (keep it), and later the CONTEXT: wherever seen[t] is known, the
// verifier also knows an element k with key(v[k]) == t, and can use that k. To keep it after
// marking slot key(v[i]), the witness is i; the code's own read of v[i] puts the trigger term
// v[i] in front of the verifier, so no extra line is needed (the probe).
fn r3_tile_witness(v: &Vec<u32>) -> (seen: Vec<bool>)
    requires
        forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
    ensures
        seen.len() == 8,
        forall|t: int| 0 <= t < 8 && seen[t] ==> exists|k: int| 0 <= k < v.len() && tile(v[k] as int) == t,
{
    let mut seen: Vec<bool> = vec![false; 8];
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
            seen.len() == 8,
            forall|t: int| 0 <= t < 8 && seen[t] ==> exists|k: int| 0 <= k < i && tile(v[k] as int) == t,  // ◀ R3
    {
        seen.set((v[i] / 8) as usize, true);
        // ? assert(exists|k: int| 0 <= k <= i && tile(v[k] as int) == tile(v[i as int] as int));
    }
    seen
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: the table says exactly which tiles are touched: a slot is marked if and only if
// some element lies in that tile. "Every element is recorded" (R2) gives the <== direction, and
// "every mark has a witness" (R3) the ==> direction.
fn w1_touched_tiles(v: &Vec<u32>) -> (seen: Vec<bool>)
    requires
        forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
    ensures
        seen.len() == 8,
        forall|t: int| 0 <= t < 8 ==> (seen[t] <==> exists|k: int| 0 <= k < v.len() && tile(v[k] as int) == t),
{
    let mut seen: Vec<bool> = vec![false; 8];
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> v[k] < 64,
            seen.len() == 8,
            forall|k: int| 0 <= k < i ==> seen[tile(v[k] as int)],  // ◀ W1
            forall|t: int| 0 <= t < 8 && seen[t] ==> exists|k: int| 0 <= k < i && tile(v[k] as int) == t,  // ◀ W1
    {
        seen.set((v[i] / 8) as usize, true);
    }
    seen
}

// W2 · R1 + a representative: a pairwise spec ("any two pixels are equal") checked against one
// stored pixel rep. The invariant says every scanned pixel equals rep; then any two scanned
// pixels are equal (both equal rep), and at the early return the pair (0, i) is the
// counterexample.
fn w2_uniform(px: &Vec<u32>) -> (ok: bool)
    requires
        px.len() > 0,
    ensures
        ok <==> uniform(px@),
{
    let rep = px[0];
    for i in 0..px.len()
        invariant
            px.len() > 0,
            rep == px[0],  // ◀ W2
            forall|k: int| 0 <= k < i ==> px[k] == rep,  // ◀ W2
    {
        if px[i] != rep {
            return false;
        }
    }
    true
}

} // verus!
