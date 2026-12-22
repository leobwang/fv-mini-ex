/* Guide for M283 (Flux-form diffusion conserves mass exactly).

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
  - From a terminal: `tools/check-file verus/medium/23_simulation_engine_kernels/M283_flux_form_diffusion/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M283` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no flux, no diffusion).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i32, Vec and v@, spec fn,
proof fn, int arithmetic in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A card game at a round table with n seats, 0 .. n - 1 (n >= 2); seat 0 comes after seat n - 1. The
// partner of a player sits two seats further round. c[j] is the score of seat j.
const C_MAX: i32 = 0x2000_0000;

spec fn partner(n: int, seat: int) -> int {
    if seat < n - 2 { seat + 2 } else { seat - (n - 2) }
}

spec fn ok(c: Seq<i32>) -> bool {
    &&& c.len() >= 2
    &&& forall|j: int| 0 <= j < c.len() ==> -C_MAX <= #[trigger] c[j] <= C_MAX
}

// Half the lead of a seat over its partner, rounded down.
spec fn lead(c: Seq<i32>, seat: int) -> int {
    (c[seat] - c[partner(c.len() as int, seat)]) / 2
}

// a[0] + ... + a[k - 1], by recursion on the number of terms.
spec fn sum(a: Seq<int>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { sum(a, k - 1) + a[k - 1] }
}

// A mountain trail: h[i] is the height at marker i. climb(h, k) adds up the k height differences
// h[1] - h[0], ..., h[k] - h[k - 1] of the first k stretches (negative: downhill).
spec fn climb(h: Seq<int>, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { climb(h, k - 1) + (h[k] - h[k - 1]) }
}

// ==== Part R ==================================================================================

// R1 · `assert((d >> k) == d / 2^k) by (bit_vector);` changes the CONTEXT. Exec `>>` on a signed
// integer rounds down, like `/` in spec code, but the verifier gives `>>` no arithmetic meaning until
// the bit-vector solver proves this link. Exec `/` rounds toward zero, so it is a different function.
// In spec code a - b is an unbounded int, which has no `>>`; so the difference is stored in an i32 first.
fn r1_half_gap(a: i32, b: i32) -> (r: i32)
    requires
        -C_MAX <= a <= C_MAX,
        -C_MAX <= b <= C_MAX,
    ensures
        r == (a - b) / 2,
{
    let d = a - b;
    // ? let bad = d / 2; assert(bad == (a - b) / 2);
    // ? assert((d >> 1) == d / 2);
    assert((d >> 1) == d / 2) by (bit_vector);  // ◀ R1
    d >> 1
}

// R2 · a predicate with a range for EVERY entry, restated as an invariant, changes the CONTEXT of the
// loop body: `requires` are not known inside a loop. With it, each read c[j] brings its own range, and
// the overflow goal of a difference of two entries follows.
fn r2_differences(c: &Vec<i32>)
    requires
        ok(c@),
{
    for i in 1..c.len()
        invariant
            ok(c@),  // ◀ R2
    {
        let d = c[i] - c[i - 1];
        // ? assert(-C_MAX <= d <= C_MAX);
    }
}

// R3 · an index that wraps round a ring is an `if` with one branch per case, not a `%`. The GOAL is the
// spec's `if`, and each branch must also stay in range: it is checked knowing its condition, so
// `i + 2` is checked only where i < n - 2, and `i - (n - 2)` only where i >= n - 2. The condition itself
// is computed for every i, before a branch is chosen, so its `n - 2` needs 2 <= n. The two probes show
// what each branch does without the `if`.
fn r3_partner(n: usize, i: usize) -> (r: usize)
    requires
        i < n,
        2 <= n,  // ◀ R3
    ensures
        r == partner(n as int, i as int),
        r < n,
{
    // ? let bad = i + 2;
    // ? let bad = i - (n - 2);
    if i < n - 2 { i + 2 } else { i - (n - 2) }
}

// R4 · a loop that builds a Vec by push keeps two invariants, both in the GOAL LIST: the length, which
// says where the next push lands, and "every entry pushed so far is right". The rule for entry j may
// read any entries of the input, because the loop does not change the input.
fn r4_beats_first(c: &Vec<i32>) -> (w: Vec<bool>)
    requires
        c.len() >= 1,
    ensures
        w.len() == c.len(),
        forall|j: int| 0 <= j < c.len() ==> #[trigger] w[j] == (c[j] > c[0]),
{
    let mut w: Vec<bool> = Vec::new();
    for i in 0..c.len()
        invariant
            c.len() >= 1,
            w.len() == i,  // ◀ R4
            forall|j: int| 0 <= j < i ==> #[trigger] w[j] == (c[j] > c[0]),  // ◀ R4
    {
        w.push(c[i] > c[0]);
        // ? assert(w[i as int] == (c[i as int] > c[0]));
    }
    w
}

// R5 · a recursive call of the lemma changes the CONTEXT: it is the induction hypothesis, the lemma's
// `ensures` for k - 1. `decreases k` makes the recursion legal. The verifier unfolds sum(_, k) by one
// term by itself, because sum(_, k) appears in the goal.
proof fn r5_doubled(a: Seq<int>, b: Seq<int>, k: int)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == 2 * a[j],
        0 <= k <= a.len(),
    ensures
        sum(b, k) == 2 * sum(a, k),
    decreases k,
{
    // ? assert(k > 0 ==> sum(b, k) == sum(b, k - 1) + b[k - 1]);
    // ? assert(sum(b, k) == 2 * sum(a, k));
    if k > 0 { r5_doubled(a, b, k - 1); }  // ◀ R5
}

// R6 · telescoping. "A round trip climbs 0 in total" has no induction of its own: after k stretches
// the total is not 0. State what IS true after k stretches, for every k, with everything that is left
// over: the end minus the start. That lemma has an easy induction, and the round trip is the one case
// where the leftover cancels. Its `ensures` changes the CONTEXT of the caller.
proof fn r6_first_k(h: Seq<int>, k: int)
    requires
        0 <= k < h.len(),
    ensures
        climb(h, k) == h[k] - h[0],  // ◀ R6
    decreases k,
{
    if k > 0 {
        r6_first_k(h, k - 1);
    }
    // ? assert(climb(h, k) == 0);
}

proof fn r6_round_trip(h: Seq<int>)
    requires
        h.len() >= 1,
        h[h.len() - 1] == h[0],
    ensures
        climb(h, h.len() - 1) == 0,
{
    r6_first_k(h, h.len() - 1);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a new Vec whose entry j is lead(c, j), a rule that reads two seats.
//   invariants: ok (R2), the length and the entries so far (R4);
//   in the body: the partner of seat i (R3), the difference in a variable, the shift fact (R1).
fn w1_leads(c: &Vec<i32>) -> (w: Vec<i32>)
    requires
        ok(c@),
    ensures
        w.len() == c.len(),
        forall|j: int| 0 <= j < c.len() ==> #[trigger] w[j] == lead(c@, j),
{
    let mut w: Vec<i32> = Vec::new();
    for i in 0..c.len()
        invariant
            ok(c@),  // ◀ W1
            w.len() == i,  // ◀ W1
            forall|j: int| 0 <= j < i ==> #[trigger] w[j] == lead(c@, j),  // ◀ W1
    {
        let p = if i < c.len() - 2 { i + 2 } else { i - (c.len() - 2) };
        let d = c[i] - c[p];
        // ? assert(d / 2 == lead(c@, i as int));
        // ? assert((d >> 1) == lead(c@, i as int));
        assert((d >> 1) == d / 2) by (bit_vector);  // ◀ W1
        w.push(d >> 1);
    }
    w
}

// W2 · R5 + R6: two sums that differ by a leftover. A water tank: level[i] is its level at the start of
//   day i, used[i] what flows out on day i, and filled[i] what is poured in. Each day's balance is
//   filled = used + the change of the level. Over k days the changes telescope.
proof fn w2_tank(level: Seq<int>, used: Seq<int>, filled: Seq<int>, k: int)
    requires
        level.len() == used.len() + 1,
        filled.len() == used.len(),
        forall|j: int| 0 <= j < used.len() ==> #[trigger] filled[j] == used[j] + level[j + 1] - level[j],  // ◀ W2
        0 <= k <= used.len(),
    ensures
        sum(filled, k) == sum(used, k) + level[k] - level[0],
    decreases k,
{
    if k > 0 { w2_tank(level, used, filled, k - 1); }  // ◀ W2
    // ? assert(sum(filled, k) == sum(used, k));
}

} // verus!
