/* Guide for M202 (MoE expert capacity slots).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M202_moe_capacity_slots/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M202` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs outside the repo (e.g. /tmp/m202.rs), edit the
    copy and run `tools/check-file /tmp/m202.rs`: it verifies any .rs copy with the learner's
    settings (./check --scratch, no spec check).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (cars parking in the zones of a
car park stand in for the batch and its choices; a yes/no "zone already used" stands in for a
number; there is no limit and nothing is turned away).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u32/u64/usize,
Vec and v@, Vec::new/push, spec fn, proof fn), and M124's byte histogram: vec![x; n], read then
Vec::set, a per-bucket invariant, and the drop_last =~= unfold of a last-peeling spec fn.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A car park has 8 zones. v[i] < 8 is the zone car i parks in, cars arriving in order i = 0, 1, ...
// parked(s, z) = did some car of s park in zone z? Like the exercise's spec fn it peels off the
// LAST element: parked(s, z) is defined from parked(s.drop_last(), z).
pub open spec fn parked(s: Seq<u32>, z: u32) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { parked(s.drop_last(), z) || s.last() == z }
}

// shared(s, i) = had an earlier car (index < i) already parked in car i's zone? A spec fn of a
// POSITION i, evaluated on the prefix BEFORE i, at the value s[i] found AT i.
pub open spec fn shared(s: Seq<u32>, i: int) -> bool {
    parked(s.subrange(0, i), s[i])
}

// ==== Part R ==================================================================================

// R1 · a per-bucket fact read at the bucket v[i] changes the CONTEXT: if every bucket z of h holds
// parked(v@.subrange(0, i), z), then the bucket h[v[i]] holds parked(v@.subrange(0, i), v[i]),
// which is shared(v@, i) by its definition. Reading the bucket BEFORE changing it gives the value
// of a spec fn of the position i. The cast round trip (v[i] as usize) as u32 == v[i] is automatic.
fn r1_read(h: &Vec<bool>, v: &Vec<u32>, i: usize) -> (f: bool)
    requires
        i < v.len(),
        v[i as int] < 8,
        h.len() == 8,
        forall|z: int| 0 <= z < 8 ==> h[z] == parked(v@.subrange(0, i as int), z as u32),  // ◀ R1
    ensures
        f == shared(v@, i as int),
{
    let z = v[i] as usize;
    // ? assert(z as u32 == v[i as int]);
    h[z]
}

// R2 · a push in both branches of an `if`, with an `if` inside the invariant's forall, changes the
// GOAL LIST: "entry k is f(k) when P(k), and the sentinel otherwise", for every k pushed so far.
// Each branch pushes one entry and must re-establish its own half. Here the rule is: keep a value
// below the limit lim, replace any other by the sentinel 0xFFFF_FFFF.
fn r2_keep_or_mark(v: &Vec<u32>, lim: u32) -> (w: Vec<u32>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> if v[k] < lim { w[k] == v[k] } else { w[k] == 0xFFFF_FFFF },
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            w.len() == i,
            forall|k: int| 0 <= k < i ==> if v[k] < lim { w[k] == v[k] } else { w[k] == 0xFFFF_FFFF },  // ◀ R2
    {
        if v[i] < lim {
            w.push(v[i]);
        } else {
            w.push(0xFFFF_FFFF);
        }
        // ? assert(w[i as int] == v[i as int]);
        // ? assert(if v[i as int] < lim { w[i as int] == v[i as int] } else { w[i as int] == 0xFFFF_FFFF });
    }
    w
}

// R3 · u32 buckets need TWO facts in the invariant for `r + 1`: the per-bucket bound h[z] <= i
// (a bucket grows by at most 1 per pass) and the restated length bound v.len() <= 65536 (loop
// isolation drops the `requires`). Together: r <= i < v.len() <= 65536, so r + 1 fits in a u32.
// With only one of the two, the value r read from the bucket can be any u32, up to u32::MAX.
fn r3_tally(v: &Vec<u32>) -> (h: Vec<u32>)
    requires
        v.len() <= 65536,
    ensures
        h.len() == 8,
        forall|z: int| 0 <= z < 8 ==> h[z] <= v.len(),
{
    let mut h: Vec<u32> = vec![0u32; 8];
    for i in 0..v.len()
        invariant
            v.len() <= 65536,  // ◀ R3
            h.len() == 8,
            forall|z: int| 0 <= z < 8 ==> h[z] <= i,  // ◀ R3
    {
        let z = (v[i] % 8) as usize;
        let r = h[z];
        // ? assert(r < 65536);
        h.set(z, r + 1);
    }
    h
}

// R4 · a recursive proof fn with `decreases k` changes the GOAL LIST: it proves its ensures for
// every k at once, by induction. Inside, a call at k - 1 hands back the ensures for k - 1 (the
// induction hypothesis), and `decreases k` makes Verus check that the call really is smaller.
// Here: once car j has parked, its zone stays parked in every longer prefix. One unfold step
// (drop_last =~=) connects the prefix of length k to the prefix of length k - 1. At k == j + 1
// no call is needed: the last car of v[..j + 1] is car j itself.
proof fn r4_stays(s: Seq<u32>, j: int, k: int)
    requires
        0 <= j < k <= s.len(),
    ensures
        parked(s.subrange(0, k), s[j]),
    decreases k,
{
    if k > j + 1 {
        // ? assert(parked(s.subrange(0, k - 1), s[j]));
        r4_stays(s, j, k - 1);  // ◀ R4
        assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));  // ◀ R4
    }
}

// ==== Part W ==================================================================================

// W1 · M124's loop + R1 + the pushed-entries invariant: for each car, record whether its zone was
// already used by an earlier car. A table h of 8 booleans, one per zone. Invariants: the restated
// zone bound and h.len() (so h[z] is a valid read), every zone z holds parked(scanned part, z),
// and every flag pushed so far is right. Body: unfold parked one element, read h[z] BEFORE
// setting it (R1), push it, then mark zone z.
fn w1_flags(v: &Vec<u32>) -> (w: Vec<bool>)
    requires
        forall|k: int| 0 <= k < v.len() ==> v[k] < 8,
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] == shared(v@, k),
{
    let mut h: Vec<bool> = vec![false; 8];
    let mut w: Vec<bool> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> v[k] < 8,  // ◀ W1
            h.len() == 8,
            forall|z: int| 0 <= z < 8 ==> h[z] == parked(v@.subrange(0, i as int), z as u32),  // ◀ W1
            w.len() == i,
            forall|k: int| 0 <= k < i ==> w[k] == shared(v@, k),  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        let z = v[i] as usize;
        let f = h[z];
        w.push(f);
        h.set(z, true);
    }
    w
}

// W2 · R4 used: a lemma's ensures, at the arguments of the call, become CONTEXT. Two cars j < i in
// the same zone: car i finds its zone already used, because r4_stays at k = i says the zone of
// car j (which is car i's zone) is parked in v[..i].
proof fn w2_second_car(s: Seq<u32>, j: int, i: int)
    requires
        0 <= j < i < s.len(),
        s[j] == s[i],
    ensures
        shared(s, i),
{
    r4_stays(s, j, i);  // ◀ W2
}

} // verus!
