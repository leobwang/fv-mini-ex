/* Guide for H060 (BFS shortest distances).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H060_bfs_shortest_distances/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H060` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not a graph).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), the M037 constructs (Vec::new/push, for loops, loop isolation), the deep_view
bridge assert (E104, M112), and induction over a sequence by drop_last (E106).
*/
use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// succ(a, b): from the number a one step reaches a + 1 or 2 * a.
pub open spec fn succ(a: int, b: int) -> bool {
    b == a + 1 || b == 2 * a
}

// ladder(c): a nonempty sequence of numbers, each one step from the one before. It takes
// c.len() - 1 steps. climbs(c, a, b): the ladder c runs from a to b.
pub open spec fn ladder(c: Seq<int>) -> bool {
    &&& c.len() >= 1
    &&& forall|i: int| 0 <= i < c.len() - 1 ==> #[trigger] succ(c[i], c[i + 1])
}

pub open spec fn climbs(c: Seq<int>, a: int, b: int) -> bool {
    ladder(c) && c[0] == a && c.last() == b
}

// ==== Part R ==================================================================================

// R1 · `lemma_len_subset(a, set_int_range(lo, hi))` (use vstd::set_lib::{…}) changes the
// CONTEXT: a set whose members all lie in lo .. hi - 1 has at most hi - lo of them. Verus never
// compares set sizes by itself; the subset fact is automatic, the size bound comes from the call.
proof fn r1_few(seen: Set<int>, lo: int, hi: int)
    requires
        lo <= hi,
        forall|v: int| #[trigger] seen.contains(v) ==> lo <= v < hi,
    ensures
        seen.len() <= hi - lo,
{
    // ? assert(seen.subset_of(set_int_range(lo, hi)));
    lemma_len_subset(seen, set_int_range(lo, hi));  // ◀ R1
}

// R2 · a lower bound by induction over a ladder. If lab[1] == 0 and no step raises lab by more
// than one, a ladder from 1 to b takes at least lab[b] steps. Name i = c.len() - 2 and assert
// the last step's term succ(c[i], c[i + 1]): it fires ladder's forall and the step hypothesis
// (a CONTEXT change). The call on c.drop_last(), a ladder from 1 to c[i], adds its bound.
proof fn r2_lower(lab: Seq<int>, c: Seq<int>, b: int)
    requires
        lab.len() >= 2,
        lab[1] == 0,
        forall|x: int, y: int| #[trigger] succ(x, y) && 0 <= x < lab.len() && 0 <= y < lab.len() ==>
            lab[y] <= lab[x] + 1,
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < lab.len(),
        climbs(c, 1, b),
    ensures
        lab[b] <= c.len() - 1,
    decreases c.len(),
{
    if c.len() > 1 {
        let i: int = c.len() - 2;
        assert(succ(c[i], c[i + 1]));  // ◀ R2
        r2_lower(lab, c.drop_last(), c[i]);  // ◀ R2
    }
}

// R3 · a `while c < w.len()` loop whose body may push onto w (a worklist), with
// `decreases cap - c`. The measure cannot be w.len() - c, since w grows. A fixed bound minus the
// cursor works, and it adds to the GOAL LIST: at the end of every pass, cap - c is smaller and
// still >= 0. That needs c < w.len() <= cap, so the bound on w is an invariant.
fn r3_worklist(cap: usize) -> (w: Vec<usize>)
    requires
        cap >= 1,
    ensures
        w.len() <= cap,
{
    let mut w: Vec<usize> = Vec::new();
    w.push(0);
    let mut c: usize = 0;
    while c < w.len()
        invariant
            w.len() <= cap,  // ◀ R3
        decreases cap - c,
    {
        // ? assert(c < cap);
        if w.len() < cap {
            w.push(c + 1);
        }
        c = c + 1;
    }
    w
}

// R4 · a ghost Set that mirrors exec marks: `let ghost mut seen: Set<int>` and
// `proof { seen = seen.insert(x); }`. Inserting changes the CONTEXT: seen.insert(x).len() is
// seen.len() + 1 exactly when x was not in seen. The invariant "seen holds exactly the marked
// values" is what says a newly marked x is new to seen, so `seen.len() == cnt` survives cnt += 1.
fn r4_count_marks(xs: &Vec<usize>, n: usize) -> (cnt: usize)
    requires
        forall|j: int| 0 <= j < xs.len() ==> xs[j] < n,
    ensures
        cnt <= xs.len(),
{
    let mut mark: Vec<bool> = vec![false; n];
    let mut cnt: usize = 0;
    let ghost mut seen: Set<int> = Set::empty();
    for i in 0..xs.len()
        invariant
            forall|j: int| 0 <= j < xs.len() ==> xs[j] < n,
            mark.len() == n,
            cnt <= i,
            seen.len() == cnt,
            forall|v: int| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),  // ◀ R4
    {
        let x = xs[i];
        if !mark[x] {
            // ? assert(!seen.contains(x as int));
            mark.set(x, true);
            cnt = cnt + 1;
            proof { seen = seen.insert(x as int); }
        }
    }
    cnt
}

// R5 · `let c = choose|c| P(c);` takes the witness of a known `exists|c| P(c)` into the CONTEXT.
// A new exists GOAL needs its trigger term at a concrete witness: here the old ladder with one
// more step, `climbs(c.push(2 * a), 1, 2 * a)`. Without that term Verus has no candidate.
proof fn r5_extend(a: int, r: int)
    requires
        exists|c: Seq<int>| #[trigger] climbs(c, 1, a) && c.len() == r + 1,
    ensures
        exists|c: Seq<int>| #[trigger] climbs(c, 1, 2 * a) && c.len() == r + 2,
{
    // ? assert(exists|d: Seq<int>| #[trigger] climbs(d, 1, 1) && d.len() == 1);
    let c = choose|c: Seq<int>| #[trigger] climbs(c, 1, a) && c.len() == r + 1;
    // ? assert(climbs(c, 1, a));
    assert(climbs(c.push(2 * a), 1, 2 * a));  // ◀ R5
}

// R6 · an invariant "every marked value sits in the list",
// `forall|v| … ==> exists|a| … && #[trigger] q[a] == v`, after `q.push(x)`. Each v needs a
// witness index again, which is a GOAL per v: one `assert forall … implies … by { }` names it.
// For x it is the new last index; for every other v, the old index taken by `choose` from a
// ghost snapshot of q (push leaves it unchanged).
fn r6_enqueue(q: &mut Vec<usize>, mark: &mut Vec<bool>, x: usize)
    requires
        x < old(mark).len(),
        forall|v: int| 0 <= v < old(mark).len() && #[trigger] old(mark)[v] ==>
            exists|a: int| 0 <= a < old(q).len() && #[trigger] old(q)[a] == v,
    ensures
        final(mark).len() == old(mark).len(),
        forall|v: int| 0 <= v < final(mark).len() && #[trigger] final(mark)[v] ==>
            exists|a: int| 0 <= a < final(q).len() && #[trigger] final(q)[a] == v,
{
    let ghost q1 = q@;
    mark.set(x, true);
    q.push(x);
    assert forall|w: int| 0 <= w < mark.len() && #[trigger] mark[w] implies
        exists|a: int| 0 <= a < q.len() && #[trigger] q[a] == w by {
        if w == x {
            assert(q[q.len() - 1] == w);  // ◀ R6
        } else {
            let a = choose|a: int| 0 <= a < q1.len() && #[trigger] q1[a] == w;
            assert(q[a] == w);  // ◀ R6
        }
    }
}

// R7 · "sorted" as a pair invariant, `forall|a, b| #![trigger q[a], q[b]] a <= b ==> q[a] <= q[b]`,
// kept by pushing a value at least as large as every entry. Both lines change the GOAL LIST: the
// bound "every entry <= top" is what makes the push keep "sorted". `#![trigger q[a], q[b]]`
// fires the pair on two reads of q. Here Verus would pick that trigger silently; in the exercise,
// over dist[q[a] as int], it picks the same one with a "low confidence" note, which naming it
// silences.
fn r7_running_max(xs: &Vec<u64>) -> (q: Vec<u64>)
    ensures
        q.len() == xs.len(),
        forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b],
{
    let mut q: Vec<u64> = Vec::new();
    let mut top: u64 = 0;
    for i in 0..xs.len()
        invariant
            q.len() == i,
            forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] <= top,  // ◀ R7
            forall|a: int, b: int| #![trigger q[a], q[b]] 0 <= a <= b < q.len() ==> q[a] <= q[b],  // ◀ R7
    {
        if xs[i] > top {
            top = xs[i];
        }
        q.push(top);
    }
    q
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: discover the numbers below n that 1 reaches by succ, with a mark per number
// and a queue q with a cursor head. The loop pushes onto q, so it ends by counting: the ghost
// Set seen holds the marked numbers (R4), one per queue entry, and R1 bounds it by n at the top
// of each pass, so head < q.len() <= n keeps `decreases n - head` (R3) >= 0.
fn w1_discover(n: usize) -> (mark: Vec<bool>)
    requires
        2 <= n <= 1000,
    ensures
        mark.len() == n,
        mark[1],
{
    let mut mark: Vec<bool> = vec![false; n];
    mark.set(1, true);
    let mut q: Vec<usize> = Vec::new();
    q.push(1);
    let ghost mut seen: Set<int> = Set::empty().insert(1);
    let mut head: usize = 0;
    while head < q.len()
        invariant
            n <= 1000,
            mark.len() == n,
            mark[1],
            forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n,
            seen.len() == q.len(),
            forall|v: int| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),  // ◀ W1
        decreases n - head,
    {
        proof { r1_few(seen, 0, n as int); }  // ◀ W1
        let u = q[head];
        if u + 1 < n && !mark[u + 1] {
            mark.set(u + 1, true);
            q.push(u + 1);
            proof { seen = seen.insert(u + 1); }
        }
        if 2 * u < n && !mark[2 * u] {
            mark.set(2 * u, true);
            q.push(2 * u);
            proof { seen = seen.insert(2 * u); }
        }
        head = head + 1;
    }
    mark
}

// W2 · W1 with an inner loop: the pass scans u's two successors with `for k in 0..2`. The inner
// loop changes mark, q and seen, and loop isolation hides everything it does not restate, so its
// invariant list is W1's list copied, plus the facts about the pass's own locals (u < n). Drop a
// copied line and W1's invariant fails at the end of the outer body; drop u < n and u + 1 may
// overflow. The function's requires (2 <= n) is not known inside either.
fn w2_discover(n: usize) -> (mark: Vec<bool>)
    requires
        2 <= n <= 1000,
    ensures
        mark.len() == n,
        mark[1],
{
    let mut mark: Vec<bool> = vec![false; n];
    mark.set(1, true);
    let mut q: Vec<usize> = Vec::new();
    q.push(1);
    let ghost mut seen: Set<int> = Set::empty().insert(1);
    let mut head: usize = 0;
    while head < q.len()
        invariant
            n <= 1000,
            mark.len() == n,
            mark[1],
            forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n,
            seen.len() == q.len(),
            forall|v: int| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),
        decreases n - head,
    {
        proof { r1_few(seen, 0, n as int); }
        let u = q[head];
        for k in 0..2
            invariant
                n <= 1000,
                mark.len() == n,
                mark[1],
                forall|a: int| 0 <= a < q.len() ==> #[trigger] q[a] < n,
                seen.len() == q.len(),  // ◀ W2
                forall|v: int| #[trigger] seen.contains(v) <==> (0 <= v < n && mark[v]),
                u < n,  // ◀ W2
        {
            // ? assert(2 <= n);
            let w = if k == 0 { u + 1 } else { 2 * u };
            if w < n && !mark[w] {
                mark.set(w, true);
                q.push(w);
                proof { seen = seen.insert(w as int); }
            }
        }
        head = head + 1;
    }
    mark
}

} // verus!
