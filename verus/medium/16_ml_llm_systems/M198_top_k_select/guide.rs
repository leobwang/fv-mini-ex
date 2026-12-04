/* Guide for M198 (Top-k token selection).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M198_top_k_select/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M198` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy solution.rs outside the repo (e.g. /tmp/try.rs), delete
    the step and run `tools/check-file /tmp/try.rs` (./check --scratch: the learner's settings,
    no spec check), or edit problem.rs in place and restore it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a car park: bays, an occupied
mask, the list of bays handed out, and a fee per bay; the cheapest free bay, not the largest).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and
v@, v.set, vec![x; n], &mut parameters with old/final, spec fn, proof fn, proof blocks).
*/
use vstd::prelude::*;
use vstd::seq_lib::lemma_seq_contains_after_push;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park of n bays, numbered 0..n. occ[b] says bay b is occupied, fee[b] is its fee, and
// parked lists the bays handed out so far, in order. Drivers want the cheapest free bay.

// ==== Part R ==================================================================================

// R1 · `broadcast use lemma_seq_contains_after_push;` changes the CONTEXT: from this line to the
// end of its block (not into a later loop's body; at file level, everywhere), every term
// s.push(x).contains(y) comes with s.push(x).contains(y) <==> x == y || s.contains(y).
// Without it the verifier knows s.push(x) entry by entry, but `contains` is an `exists` over the
// indices, and the verifier does not search for the index (the witness) by itself.
proof fn r1_contains_after_push(s: Seq<usize>, x: usize, y: usize)
    ensures
        s.push(x).contains(x),
        s.contains(y) ==> s.push(x).contains(y),
        s.push(x).contains(y) ==> x == y || s.contains(y),
{
    // ? assert(s.push(x)[s.len() as int] == x);
    broadcast use lemma_seq_contains_after_push;  // ◀ R1
}

// R2 · a masked argmin with a SENTINEL: scan every bay, skip the occupied ones (the mask), and
// keep the best so far in b, where b == n means "none yet". Three invariants describe b:
// either b is the sentinel or a free bay already scanned; while b is the sentinel, every bay
// scanned is occupied; once b is a bay, it is the cheapest free bay scanned so far. The
// `b == n ||` in the test guards fee[b]: the right side of || runs only when b != n.
fn r2_cheapest_free(occ: &Vec<bool>, fee: &Vec<i32>) -> (b: usize)
    requires
        occ.len() == fee.len(),
    ensures
        b <= fee.len(),
        b == fee.len() ==> forall|v: int| 0 <= v < fee.len() ==> occ[v],
        b < fee.len() ==> !occ[b as int],
        b < fee.len() ==> forall|v: int| 0 <= v < fee.len() && !occ[v] ==> fee[b as int] <= fee[v],
{
    let n = fee.len();
    let mut b: usize = n;
    for u in 0..n
        invariant
            n == fee.len(),
            occ.len() == n,
            b == n || (b < u && !occ[b as int]),  // ◀ R2
            b == n ==> forall|v: int| 0 <= v < u ==> occ[v],  // ◀ R2
            b < n ==> forall|v: int| 0 <= v < u && !occ[v] ==> fee[b as int] <= fee[v],  // ◀ R2
    {
        if !occ[u] && (b == n || fee[u] < fee[b]) {
            b = u;
        }
    }
    b
}

// R3 · an `exists` fact in the CONTEXT rules out the sentinel. Here it is a `requires`; in the
// exercise it is the ensures of a lemma call. The verifier names the witness w, and !occ[w]
// contradicts "every bay is occupied", so b == n is impossible.
fn r3_free_found(occ: &Vec<bool>, fee: &Vec<i32>) -> (b: usize)
    requires
        occ.len() == fee.len(),
        exists|w: usize| w < occ.len() && !occ[w as int],  // ◀ R3
    ensures
        b < fee.len(),
        !occ[b as int],
        forall|v: int| 0 <= v < fee.len() && !occ[v] ==> fee[b as int] <= fee[v],
{
    let b = r2_cheapest_free(occ, fee);
    // ? assert(b < fee.len());
    b
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: hand out one bay. The occupied mask mirrors the list of bays handed out:
// occ[u] <==> parked contains u. Pushing b and setting occ[b] keeps the mirror (R1 links the
// longer list's `contains` to the shorter one's), and b was free, so the list keeps no
// duplicates. b is the cheapest bay among those free before this call.
fn w1_park(occ: &mut Vec<bool>, parked: &mut Vec<usize>, fee: &Vec<i32>) -> (b: usize)
    requires
        old(occ).len() == fee.len(),
        forall|u: usize| u < fee.len() ==> (old(occ)[u as int] <==> old(parked)@.contains(u)),
        old(parked)@.no_duplicates(),
        exists|w: usize| w < fee.len() && !old(parked)@.contains(w),
    ensures
        b < fee.len(),
        final(occ).len() == fee.len(),
        final(parked)@ == old(parked)@.push(b),
        forall|u: usize| u < fee.len() ==> (final(occ)[u as int] <==> final(parked)@.contains(u)),
        final(parked)@.no_duplicates(),
        forall|u: usize| u < fee.len() && !old(parked)@.contains(u) ==> fee[b as int] <= fee[u as int],
{
    broadcast use lemma_seq_contains_after_push;  // ◀ W1
    let b = r3_free_found(occ, fee);
    parked.push(b);
    occ.set(b, true);
    b
}

} // verus!
