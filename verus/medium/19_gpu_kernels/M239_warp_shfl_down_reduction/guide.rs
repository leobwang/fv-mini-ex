/* Guide for M239 (Warp shuffle-down reduction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or a lemma call fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/19_gpu_kernels/M239_warp_shfl_down_reduction/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M239` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a max over a sequence that
shrinks by half each step, not a sum over a fixed 32-lane warp).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int and nat), Seq (s[i], s.len(),
subrange, +, drop_last, Seq::new), recursive spec fns with `decreases`, `=~=` (M037).
The problem bans reveal_with_fuel (and reveal_hide_, the call it expands to), so this guide does
not use them either.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// mx(x, y) is the larger of x and y. peak(s) is the largest entry of s (0 for an empty s). Like
// most recursive spec fns on sequences it peels off the LAST entry.
pub open spec fn mx(x: nat, y: nat) -> nat {
    if x >= y { x } else { y }
}

pub open spec fn peak(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { mx(peak(s.drop_last()), s.last()) }
}

// A max tree that halves its sequence each step (a shared-memory style reduction): fold(s, k)
// has k entries, entry i taking the larger of s[i] and its partner s[i + k] in the upper half.
// tree(s, k) folds at k, then at k / 2, and so on down to 1.
pub open spec fn fold(s: Seq<nat>, k: int) -> Seq<nat> {
    Seq::new(k as nat, |i: int| mx(s[i], s[i + k]))
}

pub open spec fn tree(s: Seq<nat>, k: nat) -> Seq<nat>
    decreases k,
{
    if k == 0 { s } else { tree(fold(s, k as int), k / 2) }
}

// levels(o): how many times o halves before it reaches 1. exp2(k) == 2^k.
pub open spec fn levels(o: nat) -> nat
    decreases o,
{
    if o <= 1 { 0 } else { 1 + levels(o / 2) }
}

pub open spec fn exp2(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 2 * exp2((k - 1) as nat) }
}

// Given, already proved: the peak of a concatenation is the larger of the two peaks.
proof fn lemma_peak_concat(x: Seq<nat>, y: Seq<nat>)
    ensures
        peak(x + y) == mx(peak(x), peak(y)),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        lemma_peak_concat(x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
    }
}

// Given, already proved: if c takes the larger of a and b entry by entry, peak(c) is the larger
// of peak(a) and peak(b).
proof fn lemma_peak_pointwise(c: Seq<nat>, a: Seq<nat>, b: Seq<nat>)
    requires
        a.len() == c.len(),
        b.len() == c.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] == mx(a[i], b[i]),
    ensures
        peak(c) == mx(peak(a), peak(b)),
    decreases c.len(),
{
    if c.len() > 0 {
        lemma_peak_pointwise(c.drop_last(), a.drop_last(), b.drop_last());
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(x + y =~= s);` changes the CONTEXT: afterwards x + y == s is known, so a lemma
// stated about a concatenation x + y now speaks about s. To the verifier, peak(x + y) and peak(s)
// are different terms until it knows x + y == s, and it compares two sequences element by element
// only when asked (=~=).
proof fn r1_split(s: Seq<nat>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        peak(s) == mx(peak(s.subrange(0, j)), peak(s.subrange(j, s.len() as int))),
{
    lemma_peak_concat(s.subrange(0, j), s.subrange(j, s.len() as int));  // ◀ R1
    // ? assert(peak(s.subrange(0, j) + s.subrange(j, s.len() as int)) == peak(s));
    assert(s.subrange(0, j) + s.subrange(j, s.len() as int) =~= s);  // ◀ R1
}

// R2 · a call to a lemma whose `requires` is a forall (`forall|i| … c[i] == mx(a[i], b[i])`) adds
// that forall to the GOAL LIST. When c is built with Seq::new and a, b are subranges, the verifier
// proves it by itself from the index facts Seq::new(n, f)[i] == f(i) and
// s.subrange(lo, hi)[i] == s[lo + i]. The work is choosing a, b, c so that it is true.
proof fn r2_pointwise(s: Seq<nat>, k: int)
    requires
        0 <= k,
        s.len() == 2 * k,
    ensures
        peak(fold(s, k)) == mx(peak(s.subrange(0, k)), peak(s.subrange(k, 2 * k))),
{
    // ? assert(forall|i: int| 0 <= i < k ==> fold(s, k)[i] == mx(s.subrange(0, k)[i], s.subrange(k, 2 * k)[i]));
    // ? lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(0, k));
    lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(k, 2 * k));  // ◀ R2
}

// R3 · `assert(f(t.drop_last()) == …);` changes the CONTEXT: it makes the verifier unfold the
// recursive f at t.drop_last(). The verifier unfolds f(t) one level by itself (to
// mx(peak(t.drop_last()), t.last())), but not the call inside it. For a one-entry t that inner call
// is at the empty sequence: mentioning it unfolds it to 0.
proof fn r3_one(t: Seq<nat>)
    requires
        t.len() == 1,
    ensures
        peak(t) == t[0],
{
    // ? assert(peak(t) == mx(peak(t.drop_last()), t[0]));
    // ? assert(peak(t) == t[0]);
    assert(peak(t.drop_last()) == 0);  // ◀ R3
}

// R4 · a recursive proof fn with `decreases o` and a call at o / 2 is induction over halvings:
// the call adds its `requires` (at o / 2) and `o / 2 < o` to the GOAL LIST and gives its ensures
// (at o / 2) in the CONTEXT. A `requires` that lists the powers of two as a disjunction is kept
// by o / 2 for o > 1 (the verifier sees that by itself), and it says o is even, so 2 * (o / 2) == o.
proof fn r4_halving(o: nat)
    requires
        o == 1 || o == 2 || o == 4 || o == 8 || o == 16,
    ensures
        exp2(levels(o)) == o,
    decreases o,
{
    if o > 1 {
        // ? assert(o / 2 == 1 || o / 2 == 2 || o / 2 == 4 || o / 2 == 8);
        r4_halving(o / 2);  // ◀ R4
    }
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: one fold keeps the peak. Entry by entry, fold(s, k) is the larger of the lower
// half and the upper half (R2); the two halves glued back are s (R1).
proof fn w1_fold_keeps_peak(s: Seq<nat>, k: int)
    requires
        1 <= k,
        s.len() == 2 * k,
    ensures
        peak(fold(s, k)) == peak(s),
{
    lemma_peak_pointwise(fold(s, k), s.subrange(0, k), s.subrange(k, 2 * k));  // ◀ W1
    lemma_peak_concat(s.subrange(0, k), s.subrange(k, 2 * k));  // ◀ W1
    assert(s.subrange(0, k) + s.subrange(k, 2 * k) =~= s);  // ◀ W1
}

// W2 · R4 + R3 + W1: the top of the tree is the peak. Each step folds the sequence into a new,
// shorter one, so the fact to prove by induction is about ANY sequence of length 2 * k: W1 for
// this fold, then the recursive call on the folded sequence at k / 2 (R4). At k == 1 there is no
// call, and R3 is needed twice: tree(s, 1) unfolds by itself to tree(fold(s, 1), 0) and stops
// there, and peak of the one-entry fold(s, 1) unfolds to a peak of the empty rest and stops there.
proof fn w2_tree_top(s: Seq<nat>, k: nat)
    requires
        s.len() == 2 * k,
        k == 1 || k == 2 || k == 4 || k == 8,
    ensures
        tree(s, k)[0] == peak(s),
    decreases k,
{
    // ? assert(tree(s, k) == tree(fold(s, k as int), k / 2));
    w1_fold_keeps_peak(s, k as int);  // ◀ W2
    if k == 1 {
        // ? assert(tree(s, 1) == tree(fold(s, 1), 0));
        assert(tree(fold(s, 1), 0) == fold(s, 1));  // ◀ W2
        assert(peak(fold(s, 1).drop_last()) == 0);  // ◀ W2
    } else {
        w2_tree_top(fold(s, k as int), k / 2);  // ◀ W2
    }
}

} // verus!
