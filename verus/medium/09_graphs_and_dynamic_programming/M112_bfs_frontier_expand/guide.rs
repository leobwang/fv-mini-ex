/* Guide for M112 (Expand one BFS frontier).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M112_bfs_frontier_expand/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M112` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint on the exercise itself: edit problem.rs in place, save, run
    `./check -v verus M112` (the whole output; plain `./check` shows only the last 25 lines), then
    undo. tools/check-file accepts only the problem's own files, not a scratch copy.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (W1 scans every row of a table
and marks only its even entries; W2 marks the values of a flat list).
This guide has NO `broadcast use` at file level, so that R4 can show what it adds.
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, usize, Vec and v@,
Vec::new, push and set, old(v)/final(v) on a `&mut` parameter, spec fn, proof fn), nested
views t[r]@, t[r][k] and t.deep_view() (E104, M109), and loop isolation (M109 R2).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table t is a list of rows of numbers (t[r] is row r; rows may have different lengths).
// below(t, b) = every entry of every row of t is below b. Its trigger is t[x][k].
pub open spec fn below(t: Seq<Seq<usize>>, b: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < b
}

// in_row(t, r, a) = r is a row of t, and a occurs in row r.
pub open spec fn in_row(t: Seq<Seq<usize>>, r: int, a: int) -> bool {
    0 <= r < t.len() && t[r].contains(a as usize)
}

// ==== Part R ==================================================================================

// R1 · an INNER loop is isolated too (review of M110 R2). It changes the CONTEXT of the inner body: the outer
// loop's invariant is not known there, and neither is any fact about a local computed in the
// outer body before the inner loop (here r == rs[i], so r < t.len()). Restate what the inner
// body needs, `r < t.len()`, in the inner invariant. After the inner loop those facts are known
// again.
fn r1_inner(t: &Vec<Vec<usize>>, rs: &Vec<usize>) -> (z: bool)
    requires
        forall|j: int| 0 <= j < rs.len() ==> #[trigger] rs[j] < t.len(),
{
    let mut z = false;
    for i in 0..rs.len()
        invariant
            forall|j: int| 0 <= j < rs.len() ==> #[trigger] rs[j] < t.len(),
    {
        let r = rs[i];
        for k in 0..t[r].len()
            invariant
                r < t.len(),  // ◀ R1
        {
            // ? assert(r == rs[i as int]);
            z = z || t[r][k] == 0;
        }
        // ? assert(r == rs[i as int] && r < t.len());
    }
    z
}

// R2 · `assert(t.deep_view()[r as int][k as int] == a);` after the exec read `a = t[r][k]`
// changes the CONTEXT (review of M110 R3 and M111 R4). The read gives a == t[r][k] (the plain view), which fires nothing. A
// property of t.deep_view() such as below(t.deep_view(), m.len()) is a forall whose trigger is
// a deep_view entry, so naming that term makes a < m.len() known, and m[a] can be read.
fn r2_bridge(t: &Vec<Vec<usize>>, m: &Vec<bool>, r: usize, k: usize) -> (b: bool)
    requires
        below(t.deep_view(), m.len() as int),
        r < t.len(),
        k < t[r as int].len(),
{
    let a = t[r][k];
    // ? assert(t[r as int][k as int] == a);
    assert(t.deep_view()[r as int][k as int] == a);  // ◀ R2
    m[a]
}

// R3 · `assert(!w@.contains(a));` before `w.push(a)` changes the CONTEXT. w@.push(a) has no
// duplicates when w@ has none and a is not in w@. Here "a is not in w@" follows from a
// `forall|x| #[trigger] w@.contains(x) ==> …`, which fires only on a term w@.contains(..):
// the assert names it at a.
fn r3_push_new(w: &mut Vec<u32>, a: u32)
    requires
        old(w)@.no_duplicates(),
        forall|x: u32| #[trigger] old(w)@.contains(x) ==> x < 10,
        a >= 10,
    ensures
        final(w)@.no_duplicates(),
{
    assert(!w@.contains(a));  // ◀ R3
    w.push(a);
}

// R4 · `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` changes the CONTEXT:
// for every term s.push(a).contains(x) it adds s.push(a).contains(x) <==> (a == x ||
// s.contains(x)). Without it, after a push not even w@.contains(a) is known: contains is an
// exists, and nothing names its witness. Inside a fn body it holds from its line to the end of
// the block (the probes above the line do not see it); at file level it holds everywhere (the
// exercise puts it there).
fn r4_push_keeps(w: &mut Vec<u32>, a: u32)
    ensures
        forall|x: u32| #[trigger] final(w)@.contains(x) <==> (x == a || old(w)@.contains(x)),
{
    w.push(a);
    // ? assert(w@.contains(a));
    // ? assert(forall|x: u32| old(w)@.contains(x) ==> w@.contains(x));
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;  // ◀ R4
}

// R5 · `assert forall|a| P(a) implies Q(a) by { assert(T(a)); }` changes the CONTEXT: Q(a) for
// every a with P(a) (M111 R5 used it for contains; here it grows an exists over j < i + 1). Here Q is an exists over j < i + 1 whose trigger is in_row(t, rs[j], a).
// The verifier never invents a witness; T(a) = in_row(t, rs[i], a) names the trigger term at
// j = i, for each a separately, inside the by block.
proof fn r5_witness(t: Seq<Seq<usize>>, rs: Seq<int>, i: int)
    requires
        0 <= i < rs.len(),
        0 <= rs[i] < t.len(),
    ensures
        forall|a: int| #[trigger] t[rs[i]].contains(a as usize) ==> exists|j: int| 0 <= j < i + 1 && #[trigger] in_row(t, rs[j], a),
{
    assert forall|a: int| #[trigger] t[rs[i]].contains(a as usize) implies exists|j: int| 0 <= j < i + 1 && #[trigger] in_row(t, rs[j], a) by {
        // ? assert(exists|j: int| 0 <= j < i + 1 && #[trigger] in_row(t, rs[j], a));
        assert(in_row(t, rs[i], a));  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R5: mark in m the EVEN entries of every row of the table t (odd entries are
//   read and skipped).
//   outer invariant: m[a] is old(m)[a], or a is even and in one of the rows 0..i;
//   inner invariant: the same, with "a is one of the first k entries of row i" as a second way
//   to be found, and i < t.len() restated (R1); body: the bridge assert (R2), then mark a if it
//   is even; after the inner loop: turn "a is in row i" into the term in_row(.., i, a) (R5).
fn w1_mark_even(t: &Vec<Vec<usize>>, m: &mut Vec<bool>)
    requires
        below(t.deep_view(), old(m).len() as int),
    ensures
        final(m).len() == old(m).len(),
        forall|a: int| 0 <= a < old(m).len() ==> #[trigger] final(m)[a] == (old(m)[a]
            || (a % 2 == 0 && exists|x: int| 0 <= x < t.len() && #[trigger] in_row(t.deep_view(), x, a))),
{
    for i in 0..t.len()
        invariant
            below(t.deep_view(), old(m).len() as int),
            m.len() == old(m).len(),
            forall|a: int| 0 <= a < m.len() ==> #[trigger] m[a] == (old(m)[a] || (a % 2 == 0 && exists|x: int| 0 <= x < i && #[trigger] in_row(t.deep_view(), x, a))),  // ◀ W1
    {
        for k in 0..t[i].len()
            invariant
                i < t.len(),  // ◀ W1
                below(t.deep_view(), old(m).len() as int),
                m.len() == old(m).len(),
                forall|a: int| 0 <= a < m.len() ==> #[trigger] m[a] == (old(m)[a] || (a % 2 == 0 && ((exists|x: int| 0 <= x < i && #[trigger] in_row(t.deep_view(), x, a)) || (exists|y: int| 0 <= y < k && #[trigger] t.deep_view()[i as int][y] == a)))),  // ◀ W1
        {
            let a = t[i][k];
            assert(t.deep_view()[i as int][k as int] == a);  // ◀ W1
            if a % 2 == 0 {
                m.set(a, true);
            }
        }
        assert forall|a: int| 0 <= a < m.len() implies #[trigger] m[a] == (old(m)[a]
            || (a % 2 == 0 && exists|x: int| 0 <= x < i + 1 && #[trigger] in_row(t.deep_view(), x, a))) by {
            if t.deep_view()[i as int].contains(a as usize) {
                assert(in_row(t.deep_view(), i as int, a));  // ◀ W1
            }
        }
    }
}

// W2 · R3 + R4: mark every value a = v[i] in m, and list in w the values this marks that were
//   unmarked before, each once. invariants: marks are never removed; w has no duplicates; w
//   contains exactly the new marks so far. body: R4 at the top (it must be inside the loop
//   body to reach it), R3 before the push.
fn w2_new_marks(v: &Vec<usize>, m: &mut Vec<bool>) -> (w: Vec<usize>)
    requires
        forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < old(m).len(),
    ensures
        final(m).len() == old(m).len(),
        w@.no_duplicates(),
        forall|a: usize| #[trigger] w@.contains(a) <==> (a < old(m).len() && final(m)[a as int] && !old(m)[a as int]),
{
    let mut w: Vec<usize> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < old(m).len(),
            m.len() == old(m).len(),
            forall|a: int| 0 <= a < m.len() && old(m)[a] ==> #[trigger] m[a],  // ◀ W2
            w@.no_duplicates(),  // ◀ W2
            forall|a: usize| #[trigger] w@.contains(a) <==> (a < m.len() && m[a as int] && !old(m)[a as int]),  // ◀ W2
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;  // ◀ W2
        let a = v[i];
        if !m[a] {
            assert(!w@.contains(a));  // ◀ W2
            m.set(a, true);
            w.push(a);
        }
    }
    w
}

} // verus!
