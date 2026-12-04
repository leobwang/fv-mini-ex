/* Guide for M195 (FCFS admission under token and block budgets).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M195_admission_under_budgets/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M195` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs outside the repo (e.g. /tmp/m195.rs), edit the
    copy and run `tools/check-file /tmp/m195.rs`: it verifies any .rs copy with the learner's
    settings (./check --scratch, no spec check).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a delivery van loading parcels
under one trolley count, standing in for the queue and its two budgets).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn, if/else), unfolding a recursive spec fn on a prefix with =~= (M037), and a
maximality ensures `k == n || …` (E128).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A delivery van loads parcels in queue order; w[i] is parcel i's weight in kg. Both spec fns
// peel off the LAST parcel, like most recursive spec fns on sequences:
//   kg(s)    the total weight of the parcels in s
//   heavy(s) how many parcels of s weigh 50 kg or more (each one needs a trolley)
spec fn kg(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { kg(s.drop_last()) + s.last() }
}

spec fn heavy(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { heavy(s.drop_last()) + if s.last() >= 50 { 1int } else { 0int } }
}

// ==== Part R ==================================================================================

// R1 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT for
// EVERY spec fn that peels off the last element: after it, kg and heavy both unfold one parcel on
// the prefix s[0..k+1). One assert serves all of them; without it neither unfolds.
proof fn r1_unfold_both(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        kg(s.subrange(0, k + 1)) == kg(s.subrange(0, k)) + s[k],
        heavy(s.subrange(0, k + 1)) == heavy(s.subrange(0, k)) + if s[k] >= 50 { 1int } else { 0int },
{
    // ? assert(kg(s.subrange(0, k + 1)) == kg(s.subrange(0, k)) + s[k]);
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R1
}

// R2 · `return i;` inside a `for` loop changes the GOAL LIST: on that path the loop ends, and the
// `ensures` is a goal right there, proved from the invariant and the branch condition; no
// invariant goal arises for that path. The code after the loop is the other exit, with the
// invariant at i = v.len(). Each exit proves the maximality clause with its own disjunct.
fn r2_first_heavy(v: &Vec<u32>) -> (k: usize)
    ensures
        k <= v.len(),
        forall|j: int| 0 <= j < k ==> v[j] < 50,
        k == v.len() || v[k as int] >= 50,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] < 50,  // ◀ R2
    {
        if v[i] >= 50 {
            // ? assert(v[i as int] >= 50);
            return i;
        }
    }
    v.len()
}

// R3 · a running total that the loop keeps below a u32 cap is its own overflow bound. With the
// invariant t <= cap, the next `t + v[i] as u64` is below 2^32 + 2^32, far inside u64: no
// product, no lemma, no `requires` on the lengths. Without it t is any u64, and the `+` may
// overflow.
fn r3_capped(v: &Vec<u32>, cap: u32) -> (t: u64)
    ensures
        t <= cap,
{
    let mut t: u64 = 0;
    for i in 0..v.len()
        invariant
            t <= cap,  // ◀ R3
    {
        // ? assert(t + v[i as int] < 0x2_0000_0000);
        let n = t + v[i] as u64;
        if n > cap as u64 {
            return t;
        }
        t = n;
    }
    t
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: load parcels in queue order while the heavy ones still have trolleys
// (tr of them), and return how many were loaded. A running count c of heavy parcels, kept equal
// to heavy of the loaded prefix and below tr. In the body, unfold heavy FIRST (R1): the test
// `n > tr` is about the prefix v[0..i+1), so the early return (R2) needs the unfolded fact too.
fn w1_load(v: &Vec<u32>, tr: u32) -> (k: usize)
    ensures
        k <= v.len(),
        heavy(v@.subrange(0, k as int)) <= tr,
        k == v.len() || heavy(v@.subrange(0, k + 1)) > tr,
{
    let mut c: u64 = 0;
    for i in 0..v.len()
        invariant
            c == heavy(v@.subrange(0, i as int)),  // ◀ W1
            c <= tr,  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        let n = if v[i] >= 50 { c + 1 } else { c };
        if n > tr as u64 {
            return i;
        }
        c = n;
    }
    v.len()
}

} // verus!
