/* Guide for M273 (Convex geofence: checking waypoints suffices).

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
  - From a terminal: `tools/check-file verus/medium/22_robot_control_software/M273_convex_geofence_mission_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M273` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (mixing salt water: one coordinate,
where the exercise has two).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i32/u32, Vec and v@,
spec fn, proof fn, a lemma call).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Salt water. A mixture has `salt` grams of salt in `litres` litres. A rule (a, b) asks for at least
// b grams in every a litres, written without a division: a * salt >= litres * b.
// margin = by how much rule number k is exceeded; meets = every rule holds.
spec fn margin(rules: Seq<(int, int)>, k: int, salt: int, litres: int) -> int {
    rules[k].0 * salt - litres * rules[k].1
}

spec fn meets(rules: Seq<(int, int)>, salt: int, litres: int) -> bool {
    forall|k: int| 0 <= k < rules.len() ==> #[trigger] margin(rules, k, salt, litres) >= 0
}

// every reading is below zero
spec fn all_cold(v: Seq<i32>) -> bool {
    forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] < 0
}

// ==== Part R ==================================================================================

// R1 · mentioning a trigger term changes the CONTEXT. The `forall` inside meets is used only at a k
// for which the term margin(rules, k, salt, litres) appears; its written-out body does not count.
// Naming the value with `let` is enough.
proof fn r1_fire(rules: Seq<(int, int)>, i: int, salt: int, litres: int)
    requires
        0 <= i < rules.len(),
        meets(rules, salt, litres),
    ensures
        rules[i].0 * salt >= litres * rules[i].1,
{
    // ? assert(rules[i].0 * salt - litres * rules[i].1 >= 0);
    let g = margin(rules, i, salt, litres);  // ◀ R1
    // ? assert(g >= 0);
}

// R2 · `assert forall|x, y| P implies Q by { … }` changes the GOAL: Q for one arbitrary x and y, with
// P known inside the block. Afterwards the whole forall is known. The block is where a lemma about
// one x and y is called. ms is a list of mixtures (salt, litres).
proof fn r2_every(rules: Seq<(int, int)>, ms: Seq<(int, int)>)
    requires
        forall|i: int| 0 <= i < ms.len() ==> meets(rules, (#[trigger] ms[i]).0, ms[i].1),
    ensures
        forall|i: int, k: int| 0 <= i < ms.len() && 0 <= k < rules.len()
            ==> (#[trigger] rules[k]).0 * (#[trigger] ms[i]).0 >= ms[i].1 * rules[k].1,
{
    assert forall|i: int, k: int| 0 <= i < ms.len() && 0 <= k < rules.len()
        implies (#[trigger] rules[k]).0 * (#[trigger] ms[i]).0 >= ms[i].1 * rules[k].1 by {
        // ? assert(meets(rules, ms[i].0, ms[i].1));
        // ? assert(rules[k].0 * ms[i].0 >= ms[i].1 * rules[k].1);
        r1_fire(rules, k, ms[i].0, ms[i].1);  // ◀ R2
    }
}

// R3 · an identity between products of variables. The default solver does not multiply out a
// product of variables or reorder its factors; `by (nonlinear_arith)` does. Afterwards the equation
// is in the CONTEXT. Keep each assert to one multiplication step.
proof fn r3_factor(a: int, s: int, m: int, n: int)
    ensures
        a * (s * m + n) == s * (a * m) + a * n,
{
    // ? assert(a * (s * m + n) == s * (a * m) + a * n);
    assert(a * (s * m + n) == s * (a * m) + a * n) by (nonlinear_arith);  // ◀ R3
}

// R4 · the sign of a product. `requires` lists what the nonlinear prover may use, and it sees nothing
// else: the sign of BOTH factors. The conclusion is stated with s multiplied into the difference:
// the default solver does not connect s * (x - y) with s * x - s * y.
proof fn r4_sign(s: int, x: int, y: int)
    requires
        s >= 0,
        x - y >= 0,
    ensures
        s * x - s * y >= 0,
{
    // ? assert(s * x - s * y >= 0) by (nonlinear_arith) requires x - y >= 0;
    // ? assert(s * (x - y) >= 0) by (nonlinear_arith) requires s >= 0, x - y >= 0; assert(s * x - s * y >= 0);
    assert(s * x - s * y >= 0) by (nonlinear_arith) requires s >= 0, x - y >= 0;  // ◀ R4
}

// R5 · `r <==> forall …` with an early return changes the GOAL LIST. `return false` needs one
// counterexample, and the branch condition is one. The `true` at the end needs the forall, which
// the invariant collects: "every element before k passed".
fn r5_scan(v: &Vec<i32>) -> (r: bool)
    ensures
        r <==> all_cold(v@),
{
    for k in 0..v.len()
        invariant
            forall|i: int| 0 <= i < k ==> #[trigger] v[i] < 0,  // ◀ R5
    {
        // ? return false;
        if v[k] >= 0 {
            // ? assert(!all_cold(v@));
            return false;
        }
    }
    true
}

// R6 · an inner loop changes the CONTEXT once more: its body knows its own invariant and the range of
// its own index, and nothing from the outer loop. Even the range of the outer index is gone.
fn r6_nested(a: &Vec<u32>, b: &Vec<u32>) -> (m: u32)
    requires
        forall|p: int| 0 <= p < a.len() ==> #[trigger] a[p] <= 1000,
        forall|q: int| 0 <= q < b.len() ==> #[trigger] b[q] <= 1000,
    ensures
        m <= 2000,
{
    let mut m: u32 = 0;
    for i in 0..a.len()
        invariant
            m <= 2000,
            forall|p: int| 0 <= p < a.len() ==> #[trigger] a[p] <= 1000,
            forall|q: int| 0 <= q < b.len() ==> #[trigger] b[q] <= 1000,
    {
        for j in 0..b.len()
            invariant
                m <= 2000,
                i < a.len(),  // ◀ R6
                forall|p: int| 0 <= p < a.len() ==> #[trigger] a[p] <= 1000,  // ◀ R6
                forall|q: int| 0 <= q < b.len() ==> #[trigger] b[q] <= 1000,
        {
            let sum = a[i] + b[j];
            if sum > m {
                m = sum;
            }
        }
    }
    m
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: mix s litres holding m grams per litre with t litres holding n grams per
// litre. If both meet every rule, so does the mixture: s * m + t * n grams in s + t litres.
//   For one rule (R2): name both margins (R1); split the salt part of the mixture's margin by
//   source (R3), then the litres part (R3); each source's share is >= 0 (R4).
proof fn w1_mix(rules: Seq<(int, int)>, m: int, n: int, s: int, t: int)
    requires
        s >= 0,
        t >= 0,
        meets(rules, m, 1),
        meets(rules, n, 1),
    ensures
        meets(rules, s * m + t * n, s + t),
{
    assert forall|k: int| 0 <= k < rules.len() implies #[trigger] margin(rules, k, s * m + t * n, s + t) >= 0 by {
        let (a, b) = rules[k];
        let (gm, gn) = (margin(rules, k, m, 1), margin(rules, k, n, 1));  // ◀ W1
        assert(a * m - b >= 0 && a * n - b >= 0);
        assert(a * (s * m + t * n) == s * (a * m) + t * (a * n)) by (nonlinear_arith);  // ◀ W1
        assert((s + t) * b == s * b + t * b) by (nonlinear_arith);  // ◀ W1
        assert(s * (a * m) - s * b >= 0) by (nonlinear_arith) requires s >= 0, a * m - b >= 0;  // ◀ W1
        assert(t * (a * n) - t * b >= 0) by (nonlinear_arith) requires t >= 0, a * n - b >= 0;  // ◀ W1
    }
}

} // verus!
