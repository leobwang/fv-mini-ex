/* Guide for M072 (Mark-to-market with zip).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M072_portfolio_value_with_zip/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M072` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no prices, no products).
Assumed: Verus basics, M037 (a running total, push, subrange and the drop_last =~= unfolding),
E093 (`for x in it: v.iter()` with `it.index@`) and M066 (a product bounded by nonlinear_arith,
recapped in R4).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// agree(xs, ys) = at how many positions xs and ys hold the same value. Like most recursive spec
// fns on sequences it peels off the LAST element, here of both sequences at once. It looks only
// at xs's length: ys is meant to be just as long.
pub open spec fn agree(xs: Seq<u64>, ys: Seq<u64>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        agree(xs.drop_last(), ys.drop_last()) + if xs.last() == ys.last() { 1nat } else { 0nat }
    }
}

// ==== Part R ==================================================================================

// R1 · `for p in it: xs.iter().zip(ys.iter())` changes the CONTEXT in the loop body. p is a
// pair of references: p.0 into xs, p.1 into ys, read as *p.0 and *p.1. `it.index@` is the ghost
// position of the pair, and in the body *p.0 == xs@[it.index@] and *p.1 == ys@[it.index@] are
// known by themselves, as is it.index@ being below both lengths.
fn r1_same_somewhere(xs: &Vec<u64>, ys: &Vec<u64>) -> (r: bool)
    ensures
        r ==> exists|i: int| 0 <= i < xs.len() && i < ys.len() && xs[i] == ys[i],
{
    for p in it: xs.iter().zip(ys.iter()) {
        // ? assert(*p.0 == xs@[it.index@]);
        // ? assert(*p.1 == ys@[it.index@]);
        // ? assert(it.index@ < xs.len() && it.index@ < ys.len());
        // ? assert(*p.1 == xs@[it.index@]);
        if *p.0 == *p.1 {
            return true;
        }
    }
    false
}

// R2 · a zip loop stops at the SHORTER sequence, and the invariant through `it.index@` changes
// the GOAL LIST as in E093: true at 0, kept by one pass, and after the loop true with it.index@
// replaced by the number of pairs. That number is the whole of xs only if xs and ys are equally
// long: a `requires` that says so is what lets the invariant cover all of xs.
fn r2_pointwise_le(xs: &Vec<u64>, ys: &Vec<u64>) -> (r: bool)
    requires
        xs.len() == ys.len(),  // ◀ R2
    ensures
        r <==> forall|j: int| 0 <= j < xs.len() ==> xs[j] <= ys[j],
{
    for p in it: xs.iter().zip(ys.iter())
        invariant
            forall|j: int| 0 <= j < it.index@ ==> xs[j] <= ys[j],  // ◀ R2
    {
        if *p.0 > *p.1 {
            return false;
        }
    }
    true
}

// R3 · unfolding a spec fn that peels BOTH sequences needs one =~= per sequence. Each assert
// changes the CONTEXT with one fact "the longer prefix without its last element is the shorter
// prefix" (M037's step); the unfolding of agree needs both.
proof fn r3_unfold_both(xs: Seq<u64>, ys: Seq<u64>, k: int)
    requires
        0 <= k < xs.len(),
        k < ys.len(),
    ensures
        agree(xs.subrange(0, k + 1), ys.subrange(0, k + 1)) == agree(xs.subrange(0, k), ys.subrange(0, k))
            + if xs[k] == ys[k] { 1nat } else { 0nat },
{
    assert(xs.subrange(0, k + 1).drop_last() =~= xs.subrange(0, k));  // ◀ R3
    assert(ys.subrange(0, k + 1).drop_last() =~= ys.subrange(0, k));  // ◀ R3
}

// R4 · `assert(x * y <= K) by (nonlinear_arith) requires A, B;` changes the CONTEXT: the verifier
// does not bound a product of two variables by itself, even from small bounds on each, so every
// exec `x * y` gets an overflow goal it cannot prove. The `by (nonlinear_arith)` block is proved
// by a separate nonlinear check from its own `requires` plus the type range of each machine-integer
// variable it mentions, and nothing else around it. Here x and y are u32, whose range is too wide,
// so their bounds go in the `requires`; stated over the u8s w and h, the type ranges are enough.
// Afterwards x * y <= K is known, and the overflow goal follows.
fn r4_area(w: u8, h: u8) -> (s: u32)
    ensures
        s == w * h,
{
    let x = w as u32;
    let y = h as u32;
    // ? let bad = x * y;
    // ? assert(x * y <= 0xFE01) by (nonlinear_arith);
    // ? assert(w * h <= 0xFE01) by (nonlinear_arith);
    assert(x * y <= 0xFE01) by (nonlinear_arith) requires x <= 0xFF, y <= 0xFF;  // ◀ R4
    x * y
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: count the positions where xs and ys agree, in one zip loop.
//   invariants: the length bound, restated (inside the loop body the `requires` are forgotten,
//   and the u32 counter's `+ 1` needs the bound; the equal lengths are not needed in the body);
//   c is agree of the two prefixes cut at it.index@; c <= it.index@ bounds it for the `+ 1`.
//   body: unfold agree one position (R3, one =~= per sequence).
//   after the loop: the `requires` are known again; the prefixes are cut at the full length, and
//   one =~= per sequence makes them the whole sequences.
fn w1_count_agree(xs: &Vec<u64>, ys: &Vec<u64>) -> (c: u32)
    requires
        xs.len() == ys.len() <= 100_000,
    ensures
        c == agree(xs@, ys@),
{
    let mut c: u32 = 0;
    for p in it: xs.iter().zip(ys.iter())
        invariant
            xs.len() <= 100_000,  // ◀ W1
            c == agree(xs@.subrange(0, it.index@), ys@.subrange(0, it.index@)),  // ◀ W1
            c <= it.index@,  // ◀ W1
    {
        // ? assert(xs.len() == ys.len());
        assert(xs@.subrange(0, it.index@ + 1).drop_last() =~= xs@.subrange(0, it.index@));  // ◀ W1
        assert(ys@.subrange(0, it.index@ + 1).drop_last() =~= ys@.subrange(0, it.index@));  // ◀ W1
        if *p.0 == *p.1 {
            c = c + 1;
        }
    }
    // ? assert(c == agree(xs@, ys@));
    assert(xs@.subrange(0, xs.len() as int) =~= xs@);  // ◀ W1
    assert(ys@.subrange(0, ys.len() as int) =~= ys@);  // ◀ W1
    c
}

} // verus!
