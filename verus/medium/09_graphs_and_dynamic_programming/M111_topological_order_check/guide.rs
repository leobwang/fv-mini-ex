/* Guide for M111 (Check a topological order).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M111_topological_order_check/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M111` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it (tools/check-file runs
    only the problem, solution, guide and cheatsheet paths, not a scratch copy).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no graph, no order of vertices).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/usize, Vec and v@,
Vec::new, push, vec![x; n] and set, spec fn), M109's nested views t[x][k] and t.deep_view(), and
M010's #[verifier::loop_isolation(false)] (R1 shows its new use: later loops that only read).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// step(s, i, j): entry j of s is exactly one more than entry i.
pub open spec fn step(s: Seq<u32>, i: int, j: int) -> bool {
    s[j] == s[i] + 1
}

// steps_forward(s): whenever entry j is one more than entry i, j comes after i. Its trigger is
// step(s, i, j), a term that names both positions.
pub open spec fn steps_forward(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && #[trigger] step(s, i, j) ==> i < j
}

// below(t, b) = every entry of every row of the table t is below b. Its trigger is t[x][k].
pub open spec fn below(t: Seq<Seq<u32>>, b: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < b
}

// all_seated(s, n) = every seat 0..n-1 is taken: each x < n occurs in the seat list s.
pub open spec fn all_seated(s: Seq<usize>, n: usize) -> bool {
    forall|x: usize| x < n ==> #[trigger] s.contains(x)
}

// rows_rise(t, lo) = every entry of row x of t is above lo[x]. Its trigger is t[x][k].
pub open spec fn rows_rise(t: Seq<Seq<u32>>, lo: Seq<u32>) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> lo[x] < #[trigger] t[x][k]
}

// ==== Part R ==================================================================================

// R1 · `#[verifier::loop_isolation(false)]` above a fn changes the CONTEXT inside its loops: a
// loop also sees every fact that held before it about variables it does not modify. Here the
// first loop builds w (so its invariant must describe w), and the second loop only reads w: with
// the attribute it knows w.len() == n from the first loop's exit, with nothing restated.
#[verifier::loop_isolation(false)]  // ◀ R1
fn r1_read_after_build(n: usize) -> (c: usize)
    ensures
        c <= n,
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..n
        invariant
            w.len() == i,
    {
        w.push(1);
    }
    let mut c: usize = 0;
    for i in 0..n
        invariant
            c <= i,
    {
        // ? assert(w.len() == n);
        if w[i] == 1 {
            c = c + 1;
        }
    }
    c
}

// R2 · a position array changes the GOAL LIST. who = vec![m; n] starts every slot at m, a value
// no position can have (m = s.len()), so who[x] == m means "nobody sits in x yet". The loop
// writes who[s[i]] = i and keeps both directions of "who is the inverse of s":
//   every guest placed so far is found:     forall j < i:  who[s[j]] == j
//   every slot is empty or right:           forall x < n:  who[x] == m || (who[x] < i && s[who[x]] == x)
#[verifier::loop_isolation(false)]
fn r2_seats(s: &Vec<usize>, n: usize) -> (who: Vec<usize>)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] < n,
        s@.no_duplicates(),
    ensures
        who.len() == n,
        forall|j: int| 0 <= j < s.len() ==> #[trigger] who[s[j] as int] == j,
        forall|x: int| 0 <= x < n ==> #[trigger] who[x] == s.len() || (who[x] < s.len() && s[who[x] as int] == x),
{
    let m = s.len();
    let mut who: Vec<usize> = vec![m; n];
    for i in 0..m
        invariant
            who.len() == n,
            forall|j: int| 0 <= j < i ==> #[trigger] who[s[j] as int] == j,  // ◀ R2
            forall|x: int| 0 <= x < n ==> #[trigger] who[x] == m || (who[x] < i && s[who[x] as int] == x),  // ◀ R2
    {
        let v = s[i];
        who.set(v, i);
    }
    who
}

// R3 · `return false` under `ensures r <==> P`, where P is a forall, changes the GOAL: it needs
// !P, a counterexample. The verifier does not search for one: it refutes the forall only at a
// term matching its trigger. Assert the trigger term at the counterexample (here step(s, a, b));
// the assert both proves it and puts the term in the context.
fn r3_counterexample(s: &Vec<u32>, a: usize, b: usize) -> (r: bool)
    requires
        a < s.len(),
        b <= a,
        s[b as int] == s[a as int] + 1,
    ensures
        r <==> steps_forward(s@),
{
    // ? assert(!steps_forward(s@));
    assert(step(s@, a as int, b as int));  // ◀ R3
    false
}

// R4 · `assert(t.deep_view()[r as int][k as int] == x);` after an exec read `let x = t[r][k];`
// changes the CONTEXT. The read gives a fact about t[r][k] (the plain view), but a forall stated
// on t.deep_view(), like below(t.deep_view(), b), fires only on a deep_view term. The bridge
// assert names that term, so below's instance at (r, k) gives x < w.len(). The same term is the
// witness for t.deep_view()[r].contains(x).
fn r4_bridge(t: &Vec<Vec<u32>>, w: &Vec<u32>, r: usize, k: usize) -> (y: u32)
    requires
        below(t.deep_view(), w.len() as int),
        r < t.len(),
        k < t[r as int].len(),
{
    let x = t[r][k];
    // ? assert(t[r as int][k as int] == x);
    assert(t.deep_view()[r as int][k as int] == x);  // ◀ R4
    // ? assert(t.deep_view()[r as int].contains(x));
    w[x as usize]
}

// R5 · `assert forall|x| R(x) implies s.contains(x) by { assert(s[e] == x); }` changes the
// CONTEXT: afterwards "every x with R(x) occurs in s" is known. s.contains(x) is an exists over
// positions, and the verifier does not search for the position: inside the block, assert the
// entry at the position e where x sits (here who[x]).
fn r5_all_seated(s: &Vec<usize>, who: &Vec<usize>)
    requires
        forall|x: int| 0 <= x < who.len() ==> #[trigger] who[x] < s.len() && s[who[x] as int] == x,
    ensures
        all_seated(s@, who.len()),
{
    assert forall|x: usize| x < who.len() implies s@.contains(x) by {
        // ? assert(s@.contains(x));
        assert(s@[who[x as int] as int] == x);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R4 + R3 on nested loops: check that every entry of row x of t is above lo[x].
//   The attribute (R1) lets the inner loop see the outer loop's invariant and lo.len() == t.len().
//   Outer invariant: the rows before x are done; inner invariant: the entries before i of row x
//   are done. A bad entry is the counterexample: its bridge assert (R4) is the trigger term (R3).
#[verifier::loop_isolation(false)]
fn w1_rows_rise(t: &Vec<Vec<u32>>, lo: &Vec<u32>) -> (r: bool)
    requires
        lo.len() == t.len(),
    ensures
        r <==> rows_rise(t.deep_view(), lo@),
{
    for x in 0..t.len()
        invariant
            forall|y: int, k: int| 0 <= y < x && 0 <= k < t[y].len() ==> lo[y] < #[trigger] t[y][k],  // ◀ W1
    {
        for i in 0..t[x].len()
            invariant
                forall|k: int| 0 <= k < i ==> lo[x as int] < #[trigger] t[x as int][k],  // ◀ W1
        {
            let e = t[x][i];
            if e <= lo[x] {
                assert(t.deep_view()[x as int][i as int] == e);  // ◀ W1
                return false;
            }
        }
    }
    true
}

// W2 · R2's array + R3 + R5: who is the inverse of the seat list s (as R2 builds it); check that
//   every seat is taken. An empty seat x is the counterexample: the trigger of all_seated is
//   s.contains(x), so assert !s.contains(x) (R3). After the loop every seat is taken, and R5
//   supplies each seat's position.
#[verifier::loop_isolation(false)]
fn w2_check_seated(s: &Vec<usize>, who: &Vec<usize>) -> (r: bool)
    requires
        forall|j: int| 0 <= j < s.len() ==> #[trigger] who[s[j] as int] == j,
        forall|x: int| 0 <= x < who.len() ==> #[trigger] who[x] == s.len() || (who[x] < s.len() && s[who[x] as int] == x),
    ensures
        r <==> all_seated(s@, who.len()),
{
    for x in 0..who.len()
        invariant
            forall|y: int| 0 <= y < x ==> #[trigger] who[y] < s.len(),  // ◀ W2
    {
        if who[x] == s.len() {
            assert(!s@.contains(x));  // ◀ W2
            return false;
        }
    }
    assert forall|x: usize| x < who.len() implies s@.contains(x) by {
        assert(s@[who[x as int] as int] == x);  // ◀ W2
    }
    true
}

} // verus!
