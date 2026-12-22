/* Guide for H148 (Integral image: O(1) costmap footprint check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a check fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/22_robot_control_software/H148_integral_image_footprint_check/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H148` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no image, no rectangle).
Assumed: Verus basics, for loops with invariants, Vec::push, overflow goals (M037), recursive proof
fns, `by (nonlinear_arith) requires` (E147).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// load(q, lo, hi) = q[lo] + ... + q[hi - 1], the weight of the parcels lo..hi on a belt. It peels off
// the LAST parcel. It is 0 when hi <= lo.
spec fn load(q: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else { load(q, lo, hi - 1) + q[hi - 1] }
}

// trips(q, m, n) = the weight carried by n trips that each carry the parcels 0..m.
spec fn trips(q: Seq<u8>, m: int, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { trips(q, m, n - 1) + load(q, 0, m) }
}

// tag(b, i) = the label printed on slot i of bay b.
spec fn tag(b: int, i: int) -> int {
    10 * b + i
}

// ==== Part R ==================================================================================

// R1 · a flat index `b * per + i` (bay b, slot i, `per` slots in a bay) adds two goals to the GOAL
// LIST when it is computed and used in exec code: the product must fit in usize, and the index must
// be `< rack.len()`. Both need a product inequality, which Verus proves only by (nonlinear_arith). By
// itself it knows just that a product of two non-negative numbers is non-negative.
fn r1_flat_index(rack: &Vec<u8>, per: usize, b: usize, i: usize) -> (r: u8)
    requires
        rack.len() == 50 * per,
        per <= 1000,
        b < 50,
        i < per,
{
    // ? assert(b * per >= 0);
    // ? assert(b * per <= 49 * per);
    assert(b * per + i < 50 * per) by (nonlinear_arith) requires b < 50, i < per;  // ◀ R1
    rack[b * per + i]
}

// R2 · `p * q` and `p * (q - 1)` are unrelated to the solver: it treats each product of two variables
// as one unknown number. The equation between them, by (nonlinear_arith), changes the CONTEXT: one
// more row of p adds p.
proof fn r2_one_more_row(p: int, q: int, t: int)
    requires
        t <= 9 * (p * (q - 1)),
    ensures
        t + 9 * p <= 9 * (p * q),
{
    // ? assert(p * q == q * p);
    assert(p * q == p * (q - 1) + p) by (nonlinear_arith);  // ◀ R2
}

// R3 · a proof fn that calls itself on the shorter range changes the CONTEXT: the bound for
// lo..hi - 1 becomes known. The solver unfolds load one level by itself, so adding one u8 gives the
// bound for lo..hi. Both ends are proved together: later entries need `0 <=` as well.
proof fn r3_load_bound(q: Seq<u8>, lo: int, hi: int)
    requires
        lo <= hi,
    ensures
        0 <= load(q, lo, hi) <= 255 * (hi - lo),
    decreases hi - lo,
{
    if lo < hi {
        r3_load_bound(q, lo, hi - 1);  // ◀ R3
    }
}

// R4 · a `forall` is used only at terms that match its trigger. Here the trigger is `tag(b, i)`, not
// the read of `rack`: a read alone leaves the `forall` unused. An assert that mentions `tag` at the
// right arguments changes the CONTEXT: the instance for them is known from there on.
fn r4_mention(rack: &Vec<u32>, i: usize, Ghost(b): Ghost<int>) -> (r: u32)
    requires
        rack.len() == 30,
        i < 30,
        0 <= b < 1000,
        forall|c: int| 0 <= c < 30 ==> rack[c] == #[trigger] tag(b, c),
    ensures
        r < 20_000,
{
    let r = rack[i];
    // ? assert(r < 20_000);
    assert(r == tag(b, i as int));  // ◀ R4
    r
}

// R5 · `let ghost first = w@;` names the value of w at this point, for proof code only. While a loop
// pushes, two invariants change the GOAL LIST: the old entries are still `first`, and the new ones,
// at first.len() + i, are right. Facts about `first` need no re-proof: `first` never changes.
fn r5_snapshot(w: &mut Vec<u32>, n: u32)
    ensures
        final(w).len() == old(w).len() + n,
        forall|k: int| 0 <= k < old(w).len() ==> final(w)[k] == old(w)[k],
        forall|i: int| 0 <= i < n ==> final(w)[old(w).len() + i] == #[trigger] tag(0, i),
{
    let ghost first = w@;
    for j in 0..n
        invariant
            w.len() == first.len() + j,  // ◀ R5
            forall|k: int| 0 <= k < first.len() ==> w[k] == first[k],  // ◀ R5
            forall|i: int| 0 <= i < j ==> w[first.len() + i] == #[trigger] tag(0, i),  // ◀ R5
    {
        w.push(j);
    }
}

// R6 · cutting a range at m. The definition peels from the TOP, so the induction runs on hi and the
// cut m stays fixed: at hi == m the right part is empty, and one more parcel goes to both sides.
proof fn r6_cut(q: Seq<u8>, lo: int, m: int, hi: int)
    requires
        lo <= m <= hi,
    ensures
        load(q, lo, hi) == load(q, lo, m) + load(q, m, hi),
    decreases hi - m,
{
    if m < hi {
        r6_cut(q, lo, m, hi - 1);  // ◀ R6
    }
}

// R7 · every single `+` and `-` on u32 is its own goal in the GOAL LIST: the final value being in
// range is not enough, each intermediate value must be too. So the order matters.
fn r7_order(stock: u32, sold: u32, back: u32) -> (r: u32)
    requires
        back <= sold,
        sold - back <= stock,
    ensures
        r == stock - sold + back,
{
    // ? let bad = stock - sold + back;
    // ? let bad = stock + back - sold;
    stock - (sold - back)
}

// R8 · from "the sum is 0" to "each term is 0". The last term is 0 only because the REST is not
// negative, and that is R3's lower bound, not something the solver sees in the definition.
proof fn r8_zero_term(q: Seq<u8>, lo: int, hi: int, k: int)
    requires
        lo <= k < hi,
        load(q, lo, hi) == 0,
    ensures
        q[k] == 0,
    decreases hi - lo,
{
    r3_load_bound(q, lo, hi - 1);  // ◀ R8
    if k < hi - 1 {
        r8_zero_term(q, lo, hi - 1, k);
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: a sum of sums. The outer induction calls ITSELF on one trip less, the INNER lemma for
// the trip it adds, and R2 for the product in the bound.
proof fn w1_trips_bound(q: Seq<u8>, m: int, n: int)
    requires
        0 <= m,
        0 <= n,
    ensures
        0 <= trips(q, m, n) <= 255 * (m * n),
    decreases n,
{
    if n > 0 {
        w1_trips_bound(q, m, n - 1);  // ◀ W1
        r3_load_bound(q, 0, m);  // ◀ W1
        assert(m * n == m * (n - 1) + m) by (nonlinear_arith);  // ◀ W1
    } else {
        // ? assert(m * n == 0);
    }
}

// W2 · R1 + R4 + R5: print the labels of all bays into one flat Vec, bay by bay.
//   outer invariant: the finished bays 0..b, at c * per + i;
//   inner loop: R5's snapshot and the bay in progress, at full.len() + i;
//   after it: one `assert forall` turns the two parts into the outer invariant for b + 1.
fn w2_labels(bays: usize, per: usize) -> (w: Vec<u32>)
    requires
        bays <= 1000,
        per <= 1000,
    ensures
        w.len() == bays * per,
        forall|c: int, i: int| 0 <= c < bays && 0 <= i < per ==> w[c * per + i] == #[trigger] tag(c, i),
{
    let mut w: Vec<u32> = Vec::new();
    // `w.len() == 0 * per` at the start: a product with a constant. Verus sees through it in some files
    // and not in others, so this line is not a step to toggle: just keep it.
    assert(0 * per == 0) by (nonlinear_arith);
    for b in 0..bays
        invariant
            bays <= 1000,
            per <= 1000,
            w.len() == b * per,
            forall|c: int, i: int| 0 <= c < b && 0 <= i < per ==> w[c * per + i] == #[trigger] tag(c, i),
    {
        let ghost full = w@;
        for j in 0..per
            invariant
                b < 1000,
                per <= 1000,
                w.len() == full.len() + j,
                forall|k: int| 0 <= k < full.len() ==> w[k] == full[k],
                forall|i: int| 0 <= i < j ==> w[full.len() + i] == #[trigger] tag(b as int, i),
        {
            w.push(10 * (b as u32) + j as u32);
        }
        proof {
            assert((b + 1) * per == b * per + per) by (nonlinear_arith);  // ◀ W2
            assert forall|c: int, i: int| 0 <= c < b + 1 && 0 <= i < per implies
                w[c * per + i] == #[trigger] tag(c, i) by {
                // ? assert(c * per + i < w.len());
                if c < b {
                    assert(0 <= c * per && c * per + i < b * per) by (nonlinear_arith) requires 0 <= c < b, 0 <= i < per;  // ◀ W2
                }
            }
        }
    }
    w
}

} // verus!
