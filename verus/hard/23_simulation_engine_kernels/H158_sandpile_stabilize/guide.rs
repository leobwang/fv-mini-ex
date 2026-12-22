/* Guide for H158 (Abelian sandpile: stabilization conserves grains and terminates).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H158_sandpile_stabilize/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H158` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no grid, no toppling).
Assumed: Verus basics, loops with invariants, overflow goals (M037), recursive proof fns,
`by (nonlinear_arith) requires` (E147).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Lockers are numbered along corridors with w places each: locker k is in corridor k / w, at place
// k % w.

// lit(s) = the number of candles in the row s that burn. s[i] is the height of flame i; 0 is out.
spec fn lit(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { lit(s.drop_last()) + if s.last() > 0 { 1int } else { 0int } }
}

// peak(s) = the highest flame, 0 for an empty row.
spec fn peak(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last() > peak(s.drop_last()) {
        s.last() as int
    } else {
        peak(s.drop_last())
    }
}

// spot(m) = where a robot that starts at 0 stands after the moves m.
spec fn spot(m: Seq<int>) -> int
    decreases m.len(),
{
    if m.len() == 0 { 0 } else { spot(m.drop_last()) + m.last() }
}

// frame(x) = the number of tiles in a frame, one tile wide, around an x by x square.
spec fn frame(x: int) -> int {
    (x + 2) * (x + 2) - x * x
}

// ==== Part R ==================================================================================

// R1 · `/` and `%` by a VARIABLE: the solver knows 0 <= k % w < w, but not how k / w and k % w fit
// together. lemma_fundamental_div_mod(k, w) changes the CONTEXT: k == w * (k / w) + k % w.
proof fn r1_split(k: int, w: int)
    requires
        0 < w,
        0 <= k,
    ensures
        k == w * (k / w) + k % w,
{
    // ? assert(0 <= k % w < w);
    lemma_fundamental_div_mod(k, w);  // ◀ R1
}

// R2 · the way back. From a corridor c and a place p to c * w + p, and then `/` and `%` again:
// lemma_fundamental_div_mod_converse(x, w, c, p) changes the CONTEXT: x / w == c and x % w == p,
// when x == c * w + p and 0 <= p < w.
proof fn r2_back(c: int, p: int, w: int)
    requires
        0 <= p < w,
    ensures
        (c * w + p) / w == c,
        (c * w + p) % w == p,
{
    lemma_fundamental_div_mod_converse(c * w + p, w, c, p);  // ◀ R2
}

// R3 · multiplying a known equation by p. The solver treats a * p, b * p and c * p as unrelated
// numbers. `by (nonlinear_arith) requires` changes the CONTEXT by the multiplied equation, but its
// proof sees only the facts listed after `requires`.
proof fn r3_multiply(a: int, b: int, c: int, p: int)
    requires
        a + b == 3 * c - 1,
    ensures
        a * p + b * p == 3 * (c * p) - p,
{
    // ? assert(a * p + b * p == 3 * (c * p) - p) by (nonlinear_arith);
    assert(a * p + b * p == 3 * (c * p) - p) by (nonlinear_arith) requires a + b == 3 * c - 1;  // ◀ R3
}

// R4 · a spec fn inside `by (nonlinear_arith)`: the function's requires are invisible there, but the
// bodies of spec fns are not. So an identity between values of a quadratic spec fn is one assert.
proof fn r4_unfolds(x: int)
    ensures
        frame(x + 1) == frame(x) + 4,
{
    assert(frame(x + 1) == frame(x) + 4) by (nonlinear_arith);  // ◀ R4
}

// R5 · one entry changes: what happens to a fold over the whole sequence? The spec fn peels off the
// LAST entry, so the induction asks where j is. Each `=~=` changes the CONTEXT: it says what the
// changed sequence is without its last entry, so that the two unfoldings can be compared.
proof fn r5_put_out(s: Seq<u8>, j: int)
    requires
        0 <= j < s.len(),
        s[j] > 0,
    ensures
        lit(s.update(j, 0)) == lit(s) - 1,
    decreases s.len(),
{
    if j == s.len() - 1 {
        assert(s.update(j, 0).drop_last() =~= s.drop_last());  // ◀ R5
    } else {
        assert(s.update(j, 0).drop_last() =~= s.drop_last().update(j, 0));  // ◀ R5
        r5_put_out(s.drop_last(), j);  // ◀ R5
    }
}

// R6 · one entry against a fold over all entries. For the last entry, one unfolding is enough. For any
// other entry, the call on the shorter sequence changes the CONTEXT: s[k] <= peak(s.drop_last()).
proof fn r6_below_peak(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        s[k] <= peak(s),
    decreases s.len(),
{
    if k < s.len() - 1 {
        // ? assert(s[k] <= peak(s.drop_last()));
        r6_below_peak(s.drop_last(), k);  // ◀ R6
    }
}

// R6 for every entry at once. The lemma above speaks about one k, and the verifier does not call it by
// itself. `assert forall|k| A(k) implies B(k) by { … }` takes an arbitrary k with A(k) and proves B(k) in
// the block. It changes the CONTEXT: afterwards forall|k| A(k) ==> B(k) is known.
proof fn r6_all_below(s: Seq<u8>)
    ensures
        forall|k: int| 0 <= k < s.len() ==> s[k] <= peak(s),
{
    // ? assert(forall|k: int| 0 <= k < s.len() ==> s[k] <= peak(s));
    assert forall|k: int| 0 <= k < s.len() implies s[k] <= peak(s) by { r6_below_peak(s, k); }  // ◀ R6
}

// R7 · a ghost trace. `tr` exists only for the proof: a `proof` block extends it, and `Ghost(tr)`
// returns it. A spec fn that peels off the last entry unfolds on `tr.push(x)` only when the verifier
// knows that `tr.push(x)` without its last entry is `tr`: the `=~=` puts that into the CONTEXT.
fn r7_walk(n: u32) -> (r: (u64, Ghost<Seq<int>>))
    ensures
        r.0 == spot(r.1@),
        r.1@.len() == n,
{
    let mut at: u64 = 0;
    let ghost mut tr: Seq<int> = Seq::empty();
    for i in 0..n
        invariant
            at == spot(tr),
            at <= i * 9,
            tr.len() == i,
    {
        at = at + 9;
        proof {
            assert(tr.push(9).drop_last() =~= tr);  // ◀ R7
            tr = tr.push(9);
        }
    }
    (at, Ghost(tr))
}

// A helper for R8: lit is an int, so the solver has to be told that it is not negative.
proof fn lit_nonneg(s: Seq<u8>)
    ensures
        0 <= lit(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lit_nonneg(s.drop_last());
    }
}

// Another helper for R8: the index of a burning candle, or v.len() when there is none.
fn first_lit(v: &Vec<u8>) -> (k: usize)
    ensures
        k <= v.len(),
        k < v.len() ==> v[k as int] > 0,
        k == v.len() ==> forall|j: int| 0 <= j < v.len() ==> v[j] == 0,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] == 0,
    {
        if v[i] > 0 {
            return i;
        }
    }
    v.len()
}

// R8 · `loop` with `decreases e` where e is a spec expression that no variable of the program holds.
// It changes the GOAL LIST: at the end of each pass, e is smaller than at its start, and e >= 0. A pass
// that returns has no such goal.
fn r8_all_out(v: &mut Vec<u8>)
    ensures
        final(v).len() == old(v).len(),
        forall|j: int| 0 <= j < final(v).len() ==> final(v)[j] == 0,
{
    loop
        invariant
            v.len() == old(v).len(),
        decreases lit(v@),
    {
        let k = first_lit(v);
        if k == v.len() {
            return;
        }
        proof {
            r5_put_out(v@, k as int);  // ◀ R8
        }
        v.set(k, 0);
        // ? assert(lit(v@) >= 0);
        proof {
            lit_nonneg(v@);  // ◀ R8
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R3: is there a locker straight across, at the same place in the next corridor? In a flat
// Vec it is w entries further on. The test is on the corridor number, the goal is about the flat index.
fn w1_across(v: &Vec<u8>, rows: usize, w: usize, k: usize) -> (r: u8)
    requires
        v.len() == rows * w,
        k < v.len(),
        0 < w,
{
    if k / w + 1 < rows {
        proof {
            lemma_fundamental_div_mod(k as int, w as int);  // ◀ W1
            let (c, p) = (k as int / w as int, k as int % w as int);
            // ? assert(k + w < rows * w);
            assert(w * c + p + w < rows * w) by (nonlinear_arith) requires c + 1 < rows, 0 <= p < w;  // ◀ W1
        }
        v[k + w]
    } else {
        0
    }
}

// W2 · R7 + a conserved total: pour water from a into b, at most 5 units at a time. Nothing bounds b
// by itself. What keeps `b + x` in range is the conserved total: a + b never changes, and it fitted at
// the start.
fn w2_pour(a0: u32, b0: u32) -> (r: (u32, Ghost<Seq<int>>))
    requires
        a0 + b0 <= 0xFFFF_FFFF,
    ensures
        r.0 == a0 + b0,
        r.0 == b0 + spot(r.1@),
{
    let mut a = a0;
    let mut b = b0;
    let ghost mut tr: Seq<int> = Seq::empty();
    loop
        invariant
            a0 + b0 <= 0xFFFF_FFFF,  // ◀ W2
            a + b == a0 + b0,  // ◀ W2
            b == b0 + spot(tr),  // ◀ W2
        decreases a,
    {
        if a == 0 {
            return (b, Ghost(tr));
        }
        let x = if a < 5 { a } else { 5 };
        a = a - x;
        b = b + x;
        proof {
            assert(tr.push(x as int).drop_last() =~= tr);
            tr = tr.push(x as int);
        }
    }
}

} // verus!
