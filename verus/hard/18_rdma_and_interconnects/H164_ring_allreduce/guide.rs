/* Guide for H164 (Ring all-reduce for every n).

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
  - From a terminal: `tools/check-file verus/hard/18_rdma_and_interconnects/H164_ring_allreduce/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H164` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a dial, a table of stamps and
counts of odd numbers: no nodes, chunks, messages or column sums).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, int and nat, Seq, forall, a lemma call,
a recursive proof fn with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A dial has m marks, 0 .. m - 1. turn(p, k, m) is the mark k places after p, going round once at
// most: one `if`, no `%`.
spec fn turn(p: int, k: int, m: int) -> int {
    if p + k < m { p + k } else { p + k - m }
}

// A w x w table: w rows, each of length w.
spec fn table(g: Seq<Seq<int>>, w: int) -> bool {
    g.len() == w && forall|r: int| 0 <= r < w ==> (#[trigger] g[r]).len() == w
}

// Round k of stamping: every row r gets one more stamp, in column turn(r, k, w).
spec fn stamp(g: Seq<Seq<int>>, w: int, k: int) -> Seq<Seq<int>> {
    Seq::new(w as nat, |r: int| Seq::new(w as nat, |c: int| g[r][c] + if c == turn(r, k, w) { 1int } else { 0int }))
}

// The table after rounds 0 .. k - 1.
spec fn stamps(g: Seq<Seq<int>>, w: int, k: nat) -> Seq<Seq<int>>
    decreases k,
{
    if k == 0 { g } else { stamp(stamps(g, w, (k - 1) as nat), w, k - 1) }
}

spec fn odd(x: int) -> int {
    if x % 2 == 0 { 0 } else { 1 }
}

// How many of s[0] .. s[e - 1] are odd.
spec fn odds_below(s: Seq<int>, e: nat) -> int
    decreases e,
{
    if e == 0 { 0 } else { odds_below(s, (e - 1) as nat) + odd(s[e - 1]) }
}

// How many of the k + 1 entries s[a], s[a + 1], ..., s[a + k] are odd.
spec fn odds_from(s: Seq<int>, a: int, k: nat) -> int
    decreases k,
{
    if k == 0 { odd(s[a]) } else { odd(s[a]) + odds_from(s, a + 1, (k - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · a nested `Seq::new(w, |r| Seq::new(w, |c| e))` changes the CONTEXT: its entry [r][c] is e
// at r and c, but only for 0 <= r < w and 0 <= c < w. No step is needed; outside the range nothing
// is known.
proof fn r1_nested_new(g: Seq<Seq<int>>, w: int, k: int, r: int, c: int)
    requires
        0 <= r < w,
        0 <= k < w,
        c != turn(r, k, w),
        0 <= c < w,  // ◀ R1
    ensures
        stamp(g, w, k)[r][c] == g[r][c],
{
    // ? assert(stamp(g, w, k)[r][turn(r, k, w)] == g[r][turn(r, k, w)] + 1);
    // ? assert(stamp(g, w, k)[r][w] == g[r][w]);
}

// R2 · a wrapped index written with one `if` keeps every GOAL about it linear: the verifier splits
// the cases by itself, as long as nothing goes round twice.
proof fn r2_turn(p: int, k: int, m: int)
    requires
        0 <= p < m,
        0 <= k < m,
{
    // ? assert(turn(turn(p, 1, m), k, m) == turn(p, k + 1, m));
    // ? assert(turn(turn(p, m - 1, m), 1, m) == p);
    // ? assert(turn(p, 2 * m, m) == p);
}

// R3 · a `forall` whose trigger is a computed index, `s[#[trigger] turn(p, k, m)]`, changes the
// CONTEXT only at terms of the form turn(p, _, m). To use it at a plain index q, find the k that
// leads to q and assert the equation: the assert mentions the trigger term and ties it to q.
proof fn r3_name_the_index(s: Seq<int>, m: int, p: int, q: int)
    requires
        0 <= p < m,
        0 <= q < m,
        forall|k: int| 0 <= k < m ==> s[#[trigger] turn(p, k, m)] == 7,
    ensures
        s[q] == 7,
{
    let k = if q >= p { q - p } else { q - p + m };
    assert(turn(p, k, m) == q);  // ◀ R3
    // ? assert(s[q] == 7);
}

// R4 · a call of a recursive spec fn is unfolded ONE level where it appears. The value at the base
// case appears only after that unfolding, so nobody has unfolded it yet: assert it.
proof fn r4_base_case(s: Seq<int>)
    ensures
        odds_below(s, 1) == odd(s[0]),
{
    assert(odds_below(s, 0) == 0);  // ◀ R4
}

// R5 · induction on a nat count: the recursive call adds the ensures at k - 1 to the CONTEXT. The
// start `a` moves in the call, which is allowed: only `decreases k` must go down.
proof fn r5_range_count(s: Seq<int>, a: int, k: nat)
    requires
        0 <= a,
    ensures
        odds_from(s, a, k) == odds_below(s, (a + k + 1) as nat) - odds_below(s, a as nat),
    decreases k,
{
    if k > 0 {
        r5_range_count(s, a + 1, (k - 1) as nat);  // ◀ R5
        // ? r5_range_count(s, a + 1, k);
    }
}

// R6 · `assert forall|a| R(a) implies Q(a) by { ... }` turns a lemma about one `a` into a `forall`
// in the CONTEXT. A callee whose `requires` is a `forall` needs exactly that before the call.
proof fn evens_only(v: Seq<int>, e: nat)
    requires
        e <= v.len(),
        forall|a: int| 0 <= a < v.len() ==> #[trigger] v[a] == 0,
    ensures
        odds_below(v, e) == 0,
    decreases e,
{
    if e > 0 {
        evens_only(v, (e - 1) as nat);
    }
}

proof fn r6_for_all(s: Seq<int>, v: Seq<int>)
    requires
        v.len() == 9,
        forall|a: int| 0 <= a < v.len() ==>
            #[trigger] v[a] == odds_from(s, a, 2) - odds_below(s, (a + 3) as nat) + odds_below(s, a as nat),
    ensures
        odds_below(v, 9) == 0,
{
    assert forall|a: int| 0 <= a < v.len() implies #[trigger] v[a] == 0 by {
        r5_range_count(s, a, 2);  // ◀ R6
    }
    evens_only(v, 9);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R5: what the table looks like after k rounds, by induction on k. Two clauses: the
// columns already stamped, and the columns still to come, which are unchanged. The second one is
// what round k - 1 reads, so the induction needs it even if the caller does not.
proof fn w1_after_k_rounds(g: Seq<Seq<int>>, w: int, k: nat)
    requires
        table(g, w),
        k <= w,
    ensures
        table(stamps(g, w, k), w),
        forall|r: int, t: int| 0 <= r < w && 0 <= t < k ==>
            stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)] + 1,
        forall|r: int, t: int| 0 <= r < w && k <= t < w ==> stamps(g, w, k)[r][#[trigger] turn(r, t, w)] == g[r][turn(r, t, w)],  // ◀ W1
    decreases k,
{
    if k > 0 {
        w1_after_k_rounds(g, w, (k - 1) as nat);  // ◀ W1
    }
}

// W2 · R3 + R6 + W1: after w rounds every entry has exactly one stamp more. W1 speaks about the
// columns turn(r, t, w); for a plain column c, name the round t that stamped it.
proof fn w2_every_entry(g: Seq<Seq<int>>, w: int)
    requires
        0 < w,
        table(g, w),
    ensures
        forall|r: int, c: int| 0 <= r < w && 0 <= c < w ==> #[trigger] stamps(g, w, w as nat)[r][c] == g[r][c] + 1,
{
    w1_after_k_rounds(g, w, w as nat);  // ◀ W2
    assert forall|r: int, c: int| 0 <= r < w && 0 <= c < w implies
        #[trigger] stamps(g, w, w as nat)[r][c] == g[r][c] + 1 by {
        let t = if c >= r { c - r } else { c - r + w };
        assert(turn(r, t, w) == c);  // ◀ W2
    }
}

} // verus!
