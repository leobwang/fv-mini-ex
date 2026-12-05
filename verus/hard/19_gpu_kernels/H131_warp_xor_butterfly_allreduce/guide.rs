/* Guide for H131 (XOR butterfly all-reduce).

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
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H131_warp_xor_butterfly_allreduce/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H131` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a table of 8
status codes indexed through flag bits set with `|`, and a framebuffer row of 24 pixels: no
warps, no XOR, no lanes).
Part W: the entries combined, on the same objects.
Assumed: Verus basics (spec fn with decreases, proof fn, requires/ensures, assert, a lemma call),
Seq and Seq::new, s.drop_first() and s.subrange(a, b), `assert(F) by (bit_vector);` (E137).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------

// A status code is 3 bits, 0..7. flag(f): f is one of the three flag bits.
pub open spec fn flag(f: int) -> bool {
    f == 1 || f == 2 || f == 4
}

// set_flag(x, f): status x with flag f set (bitwise or, on u32).
pub open spec fn set_flag(x: int, f: int) -> int {
    ((x as u32) | (f as u32)) as int
}

// all_le(w, b): the first 8 entries of the table w are at most b.
pub open spec fn all_le(w: Seq<int>, b: int) -> bool {
    forall|i: int| 0 <= i < 8 ==> #[trigger] w[i] <= b
}

// spread(w, f): entry i of the new table is w's entry at status i with flag f set.
pub open spec fn spread(w: Seq<int>, f: int) -> Seq<int> {
    Seq::new(8, |i: int| w[set_flag(i, f)])
}

// spread_from(w, f): spread at f, then at f / 2, ..., down to 1.
pub open spec fn spread_from(w: Seq<int>, f: int) -> Seq<int>
    decreases f,
{
    if f <= 0 { w } else { spread_from(spread(w, f), f / 2) }
}

// fill(x, f): x + f + f / 2 + ... + 1.
pub open spec fn fill(x: int, f: int) -> int
    decreases f,
{
    if f <= 0 { x } else { fill(x + f, f / 2) }
}

// A framebuffer row of 24 pixels px. col(px, i, h) = px[i] + px[i + h] + px[i + 2h] + ...,
// over the pixels below 24. The measure 24 + h - i is >= 0 at the call and drops by h.
pub open spec fn col(px: Seq<int>, i: int, h: int) -> int
    decreases 24 + h - i,
{
    if i >= 24 || h <= 0 { 0 } else { px[i] + col(px, i + h, h) }
}

// lit(s): how many entries of s are positive. It peels the FRONT.
pub open spec fn lit(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] > 0 { 1int } else { 0int }) + lit(s.drop_first()) }
}

// ==== Part R ==================================================================================

// R1 · `assert(F) by (bit_vector) requires A;` on u32 copies of int arguments adds the requires A
// to the GOAL LIST, then F to the CONTEXT. The ordinary solver knows nothing about `|`. The
// bit-vector solver knows it exactly, but it sees only A: the fn's requires are invisible to it.
// It works on fixed-width values, so give it u32 copies (`let xu = x as u32;`). Since x is known
// to fit, `x as u32` equals x, and the fact about xu is a fact about x.
proof fn r1_flag_bound(x: int, f: int)
    requires
        0 <= x < 8,
        flag(f),
    ensures
        0 <= set_flag(x, f) < 8,
{
    let xu = x as u32;
    let fu = f as u32;
    // ? assert(xu | fu < 8);
    // ? assert(xu | fu < 8) by (bit_vector);
    assert(xu | fu < 8) by (bit_vector) requires xu < 8, fu == 1 || fu == 2 || fu == 4;  // ◀ R1
}

// R2 · a bit-vector fact about `%` by a variable changes the CONTEXT with an int fact. On u32
// copies, `xu % tu` is the int `x % (2 * f)` once tu is known to be 2 * f, so the fact needs no
// translating back. A copy of a computed value (tu, the copy of 2 * f) is just another variable
// to the bit-vector solver: say in the requires how it is made from the others.
proof fn r2_flag_add(x: int, f: int)
    requires
        0 <= x < 8,
        flag(f),
    ensures
        x % (2 * f) < f ==> set_flag(x, f) == x + f,
{
    let xu = x as u32;
    let fu = f as u32;
    let tu = (2 * f) as u32;
    // ? assert(xu % tu == x % (2 * f));
    // ? assert(xu % tu < fu ==> (xu | fu) == xu + fu) by (bit_vector) requires xu < 8, fu == 1 || fu == 2 || fu == 4;
    assert(xu % tu < fu ==> (xu | fu) == xu + fu) by (bit_vector) requires xu < 8, fu == 1 || fu == 2 || fu == 4, tu == fu + fu;  // ◀ R2
}

// R3 · an induction that steps an index by a stride changes the CONTEXT: the recursive call at
// i + h adds the fact for the rest of the column. `decreases 24 + h - i` allows it (the measure is
// >= 0 at the call, since i < 24 there, and drops by h > 0). The verifier unfolds col(px, i, h)
// one level by itself, so the rest of the column is all it lacks.
proof fn r3_col_nonneg(px: Seq<int>, i: int, h: int)
    requires
        0 <= i,
        h > 0,
        forall|k: int| 0 <= k < 24 ==> #[trigger] px[k] >= 0,
    ensures
        col(px, i, h) >= 0,
    decreases 24 + h - i,
{
    if i < 24 {
        // ? assert(col(px, i + h, h) >= 0);
        r3_col_nonneg(px, i + h, h);  // ◀ R3
    }
}

// R4 · `assert forall|i| R(i) implies Q(i) by { … }` changes the CONTEXT: it proves Q for an
// arbitrary i, with lemma calls at that i inside the block. Here Q is the body of all_le for a
// table built by Seq::new. Entry i reads w at set_flag(i, f); that read matches the trigger
// w[i] of the requires all_le(w, b), so the requires at that index comes by itself, once the
// index is known to be in range (R1's lemma, called at i).
proof fn r4_spread(w: Seq<int>, b: int, f: int)
    requires
        flag(f),
        all_le(w, b),
    ensures
        all_le(spread(w, f), b),
{
    assert forall|i: int| 0 <= i < 8 implies #[trigger] spread(w, f)[i] <= b by {
        // ? assert(w[set_flag(i, f)] <= b);
        r1_flag_bound(i, f);  // ◀ R4
    }
}

// R5 · recursion on f / 2 over a fixed set of powers of two changes the CONTEXT as R3 does. The
// call at f / 2 needs flag(f / 2): for f in {2, 4} that is division by a literal, known by itself.
// At the last value the recursive spec fn stops at fill(·, 0), but the verifier unfolds each
// call one level only, so fill(x + 1, 0) stays folded until a line mentions it.
proof fn r5_fill(x: int, f: int)
    requires
        flag(f),
    ensures
        fill(x, f) == x + 2 * f - 1,
    decreases f,
{
    if f > 1 {
        // ? assert(flag(f / 2));
        r5_fill(x + f, f / 2);  // ◀ R5
    } else {
        assert(fill(x + f, 0) == x + f);  // ◀ R5
    }
}

// R6 · `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));` changes the CONTEXT.
// lit peels the FRONT, so unfolding lit(s.subrange(i, n)) needs "the subrange without its first
// entry is the next subrange". The verifier does not see that by itself; =~= compares the two
// element by element, and afterwards the unfolding reaches lit(s.subrange(i + 1, n)).
proof fn r6_lit_step(s: Seq<int>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        lit(s.subrange(i, s.len() as int)) == (if s[i] > 0 { 1int } else { 0int }) + lit(s.subrange(i + 1, s.len() as int)),
{
    assert(s.subrange(i, s.len() as int).drop_first() =~= s.subrange(i + 1, s.len() as int));  // ◀ R6
}

// R7 · mentioning a folded call changes the CONTEXT: col(px, i, 24) unfolds one level, to
// px[i] + col(px, i + 24, 24), and the new call stays folded. An assert that mentions it unfolds
// it too: here it is 0, since i + 24 >= 24.
proof fn r7_one_pixel(px: Seq<int>, i: int)
    requires
        0 <= i < 24,
    ensures
        col(px, i, 24) == px[i],
{
    // ? assert(col(px, i, 24) == px[i] + col(px, i + 24, 24));
    assert(col(px, i + 24, 24) == 0);  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4: in the identity table (w[i] == i), adding each entry to its entry with flag
// f set gives 2 * i + f wherever flag f is clear (i % (2 * f) < f). Per entry: the index is in
// range (R1) and equals i + f (R2), inside an assert forall (R4).
proof fn w1_pair_sums(w: Seq<int>, f: int)
    requires
        flag(f),
        forall|i: int| 0 <= i < 8 ==> #[trigger] w[i] == i,
    ensures
        forall|i: int| 0 <= i < 8 && i % (2 * f) < f ==> w[i] + #[trigger] w[set_flag(i, f)] == 2 * i + f,
{
    assert forall|i: int| 0 <= i < 8 && i % (2 * f) < f implies w[i] + #[trigger] w[set_flag(i, f)] == 2 * i + f by {
        r1_flag_bound(i, f);  // ◀ W1
        r2_flag_add(i, f);  // ◀ W1
    }
}

// W2 · R4 + R5: a fact kept by every pass is kept by spread_from. The one-pass lemma (R4) first:
// it gives the recursive call's requires for the next table. Then the call at f / 2, and at
// f == 1 the mention of spread_from(·, 0).
proof fn w2_spread_from(w: Seq<int>, b: int, f: int)
    requires
        flag(f),
        all_le(w, b),
    ensures
        all_le(spread_from(w, f), b),
    decreases f,
{
    r4_spread(w, b, f);  // ◀ W2
    if f > 1 {
        w2_spread_from(spread(w, f), b, f / 2);  // ◀ W2
    } else {
        assert(spread_from(spread(w, f), 0) == spread(w, f));  // ◀ W2
    }
}

} // verus!
