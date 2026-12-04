/* Guide for M109 (Adjacency lists from an edge list).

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
  - From a terminal: `tools/check-file verus/medium/09_graphs_and_dynamic_programming/M109_adjacency_from_edge_list/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M109` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no edges, no targets).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32/u64/usize, Vec and v@,
Vec::new and push, spec fn, proof fn, recursive spec fns on Seq).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(s) = the even elements of s, in order, with repeats. Like most recursive spec fns on
// sequences it peels off the LAST element: evens(s) is defined from evens(s.drop_last()).
pub open spec fn evens(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![]
    } else if s.last() % 2 == 0 {
        evens(s.drop_last()).push(s.last())
    } else {
        evens(s.drop_last())
    }
}

// below(t, b) = every entry of every row of the table t is below b. Its trigger is t[x][k].
pub open spec fn below(t: Seq<Seq<u32>>, b: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < b
}

// ==== Part R ==================================================================================

// R1 · a loop that pushes `Vec::new()` n times keeps the invariant "every row pushed so far is
// empty", `forall|x: int| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<u32>::empty()`, beside
// `t.len() == i`. It changes the GOAL LIST: one more invariant to prove, and in exchange the code
// after the loop knows all n rows, not only the last one pushed.
fn r1_rows(n: usize) -> (t: Vec<Vec<u32>>)
    ensures
        t.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] t[x]@ == Seq::<u32>::empty(),
{
    let mut t: Vec<Vec<u32>> = Vec::new();
    for i in 0..n
        invariant
            t.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<u32>::empty(),  // ◀ R1
    {
        t.push(Vec::new());
        // ? assert(t[i as int]@ == Seq::<u32>::empty());
    }
    t
}

// R2 · inside a loop, the function's `requires` are NOT known (loop isolation): the body and the
// invariant see only the invariant and the loop's own facts. A precondition the loop needs, here
// "every v[j] is an index of t", is restated in the invariant; it then holds trivially at the start.
fn r2_restate(t: &Vec<u32>, v: &Vec<usize>) -> (c: usize)
    requires
        forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < t.len(),
    ensures
        c <= v.len(),
{
    let mut c: usize = 0;
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < t.len(),  // ◀ R2
            c <= i,
    {
        if t[v[i]] == 0 {
            c = c + 1;
        }
    }
    c
}

// R3 · `t[r].push(p)` on `t: &mut Vec<Vec<u32>>` changes the CONTEXT: the outer Vec hands out row
// r for writing, and afterwards t[r]@ is the old row with p appended. It needs r < t.len(). The
// number of rows and every other row are unchanged, and the verifier knows that by itself.
fn r3_nested_push(t: &mut Vec<Vec<u32>>, r: usize, p: u32)
    requires
        r < old(t).len(),
    ensures
        final(t).len() == old(t).len(),
        final(t)[r as int]@ == old(t)[r as int]@.push(p),
        forall|x: int| 0 <= x < old(t).len() && x != r ==> final(t)[x] == old(t)[x],
{
    t[r].push(p);  // ◀ R3
    // ? assert(t[r as int].len() == old(t)[r as int].len() + 1);
}

// R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT. To
// unfold evens(s.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without its
// last element is the shorter prefix". It does not see that by itself: `=~=` makes it compare the
// two sequences element by element (extensionality), and afterwards the unfolding works.
proof fn r4_unfold(s: Seq<u32>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        evens(s.subrange(0, k + 1)) == if s[k] % 2 == 0 { evens(s.subrange(0, k)).push(s[k]) } else { evens(s.subrange(0, k)) },
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R4
}

// R5 · a two-variable invariant `forall|x: int, k: int| … ==> #[trigger] t[x][k] < 100` changes the
// GOAL LIST: "every entry of every row is below 100", kept across pushes into one row. The trigger
// t[x][k] is also the term that t.deep_view()[x][k] becomes (the deep view of a Vec<Vec<u32>> is
// the Seq<Seq<u32>> of its rows' views), so a property of t.deep_view() stated with that trigger,
// such as below(t.deep_view(), 100), follows from the invariant with no extra step.
fn r5_below(t: &mut Vec<Vec<u32>>, r: usize, v: &Vec<u32>)
    requires
        r < old(t).len(),
        forall|x: int, k: int| 0 <= x < old(t).len() && 0 <= k < old(t)[x].len() ==> #[trigger] old(t)[x][k] < 100,
        forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < 100,
    ensures
        below(final(t).deep_view(), 100),
{
    for i in 0..v.len()
        invariant
            r < t.len(),
            forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < 100,
            forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] < 100,  // ◀ R5
    {
        t[r].push(v[i]);
    }
    // ? assert(below(t.deep_view(), 100));
}

// ==== Part W ==================================================================================

// W1 · R4 on a loop: keep the even elements of v, in order, in a new Vec w.
//   invariant: w is evens of the scanned prefix; body: unfold evens one element (R4);
//   after the loop: the scanned prefix is all of v (one more =~=).
fn w1_evens(v: &Vec<u32>) -> (w: Vec<u32>)
    ensures
        w@ == evens(v@),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..v.len()
        invariant
            w@ == evens(v@.subrange(0, i as int)),  // ◀ W1
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));  // ◀ W1
        if v[i] % 2 == 0 {
            w.push(v[i]);
        }
    }
    // ? assert(w@ == evens(v@));
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    w
}

// W2 · R1 + R2 + R3 + R5: n empty rows (R1), then push every value x = v[i] onto row x (R3).
//   invariants of the second loop: the restated `requires` (R2), t.len() == n, and the
//   two-variable "every entry of row x is x" (R5's shape).
fn w2_sort_into_rows(n: usize, v: &Vec<usize>) -> (t: Vec<Vec<usize>>)
    requires
        forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < n,
    ensures
        t.len() == n,
        forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] == x,
{
    let mut t: Vec<Vec<usize>> = Vec::new();
    for i in 0..n
        invariant
            t.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] t[x]@ == Seq::<usize>::empty(),  // ◀ W2
    {
        t.push(Vec::new());
    }
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < v.len() ==> #[trigger] v[j] < n,  // ◀ W2
            t.len() == n,  // ◀ W2
            forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==> #[trigger] t[x][k] == x,  // ◀ W2
    {
        let x = v[i];
        t[x].push(x);
    }
    t
}

} // verus!
