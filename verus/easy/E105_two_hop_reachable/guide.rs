/* Guide for E105 (Reachability by an explicit walk).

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
  - From a terminal: `tools/check-file verus/easy/E105_two_hop_reachable/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E105` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Verus basics (proof fn, requires/ensures, spec fn, Seq<T> with s.len(), s[i], s.last(),
forall and exists in spec code).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A graph given as an adjacency MATRIX m: Seq<Seq<bool>>, where m[u][v] says whether u -> v is an
// edge. A trail is a sequence of vertices, at least one, with an edge from each entry to the next.
// connected(m, s, t) says that some trail starts at s and ends at t.
spec fn linked(m: Seq<Seq<bool>>, u: int, v: int) -> bool {
    0 <= u < m.len() && 0 <= v < m[u].len() && m[u][v]
}

spec fn trail(m: Seq<Seq<bool>>, p: Seq<int>) -> bool {
    p.len() >= 1 && forall|i: int| 0 <= i < p.len() - 1 ==> linked(m, #[trigger] p[i], p[i + 1])
}

spec fn trail_from_to(m: Seq<Seq<bool>>, p: Seq<int>, s: int, t: int) -> bool {
    trail(m, p) && p[0] == s && p.last() == t
}

spec fn connected(m: Seq<Seq<bool>>, s: int, t: int) -> bool {
    exists|p: Seq<int>| #[trigger] trail_from_to(m, p, s, t)
}

// ==== Part R ==================================================================================

// R1 · `assert(P(w));` changes the GOAL `exists|p| P(p)` into one the verifier can prove. It never
// searches for a witness: it proves the exists only when P holds at a term it has already seen.
// Asserting P at a concrete w puts that term in front of it, and the exists follows. Here the
// witness is the trail with one vertex and no edge.
proof fn r1_stay(m: Seq<Seq<bool>>, s: int)
    ensures
        connected(m, s, s),
{
    // ? assert(connected(m, s, s));
    assert(trail_from_to(m, seq![s], s, s));  // ◀ R1
}

// R2 · `seq![u, v, w]` changes the CONTEXT: its length (3), every entry (p[0] == u, p[1] == v,
// p[2] == w) and p.last() == w are known. So a forall over its consecutive pairs comes down to
// one fact per pair, here linked(m, u, v) and linked(m, v, w), each needed.
proof fn r2_literal(m: Seq<Seq<bool>>, u: int, v: int, w: int)
    requires
        linked(m, u, v),
        linked(m, v, w),  // ◀ R2
    ensures
        trail(m, seq![u, v, w]),
{
    let p = seq![u, v, w];
    // ? assert(p.len() == 3 && p[1] == v && p.last() == w);
    // ? assert(trail(m, seq![u, w]));
}

// R3 · the TRIGGER of an exists decides which assert counts as a witness. connected's exists is
// marked `#[trigger] trail_from_to(m, p, s, t)`, so the assert must contain that very term. The
// first assert below proves trail_from_to's body for p, but never mentions trail_from_to(m, p, u, v),
// so it gives no witness; the R3 line does.
proof fn r3_one_edge(m: Seq<Seq<bool>>, u: int, v: int)
    requires
        linked(m, u, v),
    ensures
        connected(m, u, v),
{
    let p = seq![u, v];
    assert(trail(m, p) && p[0] == u && p.last() == v);
    assert(trail_from_to(m, p, u, v));  // ◀ R3
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R1: three edges a -> b -> c -> d, so d is connected to a. The witness is the
// four-vertex literal (R2), named through the trigger term (R3) in one assert (R1).
proof fn w1_three_hops(m: Seq<Seq<bool>>, a: int, b: int, c: int, d: int)
    requires
        linked(m, a, b),
        linked(m, b, c),
        linked(m, c, d),
    ensures
        connected(m, a, d),
{
    let p = seq![a, b, c, d];
    assert(trail_from_to(m, p, a, d));  // ◀ W1
}

} // verus!
