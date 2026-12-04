/* Guide for M199 (Nucleus (top-p) cutoff).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M199_top_p_cutoff/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M199` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy problem.rs outside the repo (e.g. /tmp/m199.rs), edit the
    copy and run `tools/check-file /tmp/m199.rs`: it verifies any .rs copy with the learner's
    settings (./check --scratch, no spec check).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (shelves of stock with a load
limit stand in for the candidates and their mass; there is no fraction).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u32/u64, Vec and
v@, spec fn, proof fn), and M037's running total: a recursive sum spec unfolded with drop_last and
=~=, and a linear bound `t <= i * K` on the total.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// stock(s) = the total number of items on the shelves s[0], s[1], ... (one u32 count per shelf).
// It peels off the LAST shelf, like M037's sum.
spec fn stock(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { stock(s.drop_last()) + s.last() }
}

// ==== Part R ==================================================================================

// R1 · a fraction threshold without floats: "filled / cap >= a / b" is the cross-multiplied
// b * filled >= a * cap (for b, cap > 0). In spec code both products are int. In exec code each
// product of two variables adds an OVERFLOW goal that bounds on the factors do not prove: a
// nonlinear assert bounding the product by a LITERAL closes it (M191 R2).
fn r1_at_least(filled: u64, cap: u64, a: u32, b: u32) -> (r: bool)
    requires
        filled <= 0x1_0000_0000,
        cap <= 0x1_0000_0000,
        a <= 65536,
        b <= 65536,
    ensures
        r == (b * filled >= a * cap),
{
    // ? let bad = (b as u64) * filled;
    assert(b * filled <= 0x1_0000_0000_0000) by (nonlinear_arith) requires b <= 65536, filled <= 0x1_0000_0000;  // ◀ R1
    assert(a * cap <= 0x1_0000_0000_0000) by (nonlinear_arith) requires a <= 65536, cap <= 0x1_0000_0000;  // ◀ R1
    (b as u64) * filled >= (a as u64) * cap
}

// R2 · two facts about products that the verifier does not prove by itself, though they are
// "obvious": a common factor keeps an inequality (a <= b, t >= 0 gives a * t <= b * t), and a
// product of positives is positive. One nonlinear assert with its own `requires` gives both.
proof fn r2_scale(a: int, b: int, t: int)
    requires
        0 < a <= b,
        0 < t,
    ensures
        0 < a * t,
        a * t <= b * t,
{
    // ? assert(a * t <= b * t);
    // ? assert(0 < a * t);
    assert(0 < a * t <= b * t) by (nonlinear_arith) requires 0 < a <= b, 0 < t;  // ◀ R2
}

// R3 · a product in a loop GUARD adds an overflow goal that is checked at the start of every
// pass, before any line of the body, from the invariant alone. There is no place for an assert in
// front of it, so the guard's bound must BE an invariant, `d * i <= LITERAL`, and the body
// re-proves it for the new i with a nonlinear assert. (The restated `d <= 65536` feeds that
// assert's `requires`: loop isolation.) Rows of d seats: add rows until they hold at least lim
// seats, at most n rows.
fn r3_rows(d: u32, n: u32, lim: u64) -> (i: u32)
    requires
        d <= 65536,
        n <= 65536,
    ensures
        i == n || d * i >= lim,
{
    let mut i: u32 = 0;
    while i < n && (d as u64) * (i as u64) < lim
        invariant
            i <= n <= 65536,
            d <= 65536,
            d * i <= 0x1_0000_0000,  // ◀ R3
        decreases n - i,
    {
        i = i + 1;
        assert(d * i <= 0x1_0000_0000) by (nonlinear_arith) requires d <= 65536, i <= 65536;  // ◀ R3
    }
    i
}

// R4 · a MINIMALITY invariant: "the count before this one had not reached the goal", written so
// that it says nothing at the start: `i == 0 || g(i - 1) < lim`. The guard held at the start of
// the pass (g(i) < lim), and after i = i + 1 that is exactly the invariant for the new i. After the
// loop it becomes the ensures "i is the smallest count that reaches lim" when g only grows.
fn r4_first_multiple(lim: u32) -> (i: u32)
    requires
        lim <= 3000,
    ensures
        3 * i >= lim,
        i == 0 || 3 * (i - 1) < lim,
{
    let mut i: u32 = 0;
    while 3 * i < lim
        invariant
            lim <= 3000,
            i <= 1000,
            i == 0 || 3 * (i - 1) < lim,  // ◀ R4
        decreases 1000 - i,
    {
        i = i + 1;
    }
    i
}

// ==== Part W ==================================================================================

// W1 · R3 + M037's running total: walk the shelves from the front, adding each shelf's items to a
// running total c, while the load d * c (d = the weight of one item) is below the limit q. Stop at
// the end or at the first shelf count whose load reaches q.
//   invariant: c is the stock of the scanned shelves (M037), with its linear bound for `c + v[k]`;
//   d * c bounded by a literal for the guard (R3), re-proved after the update.
fn w1_load(v: &Vec<u32>, d: u32, q: u64) -> (k: usize)
    requires
        v.len() <= 65536,
        forall|i: int| 0 <= i < v.len() ==> v[i] <= 65536,
        d <= 65536,
    ensures
        k <= v.len(),
        k == v.len() || d * stock(v@.subrange(0, k as int)) >= q,
{
    let mut c: u64 = 0;
    let mut k: usize = 0;
    while k < v.len() && (d as u64) * c < q
        invariant
            k <= v.len() <= 65536,
            forall|i: int| 0 <= i < v.len() ==> v[i] <= 65536,
            d <= 65536,
            c == stock(v@.subrange(0, k as int)),  // ◀ W1
            c <= k * 65536,
            d * c <= 0x1_0000_0000_0000,  // ◀ W1
        decreases v.len() - k,
    {
        assert(v@.subrange(0, k + 1).drop_last() =~= v@.subrange(0, k as int));  // ◀ W1
        c = c + v[k] as u64;
        k = k + 1;
        assert(d * c <= 0x1_0000_0000_0000) by (nonlinear_arith) requires d <= 65536, c <= 0x1_0000_0000;  // ◀ W1
    }
    k
}

} // verus!
