/* Guide for H062 (Dijkstra with a linear minimum scan, O(n^2 + m)).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H062_dijkstra_dense/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H062` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a train line, not a graph).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), and the earlier constructs of this topic: deep_view, the bridge assert for an
exec read, a walk witness asserted at its trigger term, for loops, loop isolation, =~=.
*/
use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A table t of (slot, amount) pairs: t[x][k] = (a, c). fits(t, m): every slot is < m and every
// amount is <= 1000.
pub open spec fn fits(t: Seq<Seq<(usize, u32)>>, m: int) -> bool {
    forall|x: int, k: int| 0 <= x < t.len() && 0 <= k < t[x].len() ==>
        (#[trigger] t[x][k]).0 < m && t[x][k].1 <= 1000
}

// A train line with stops 0, 1, ..., fares.len(). The leg from stop a to stop a + 1 can be taken
// in several classes: fares[a][c] is the price of class c. A tour is a stop sequence p (at least
// one stop) with a class sequence cs, one class per leg: p[i + 1] == p[i] + 1 and cs[i] is a class
// of leg p[i]. cost adds the prices; it peels off the LAST leg, from both sequences at once.
pub open spec fn tour(fares: Seq<Seq<u64>>, p: Seq<int>, cs: Seq<int>) -> bool {
    &&& p.len() >= 1
    &&& cs.len() == p.len() - 1
    &&& forall|i: int| 0 <= i < p.len() ==> 0 <= #[trigger] p[i] <= fares.len()
    &&& forall|i: int| 0 <= i < cs.len() ==>
            0 <= #[trigger] cs[i] < fares[p[i]].len() && p[i + 1] == p[i] + 1
}

pub open spec fn cost(fares: Seq<Seq<u64>>, p: Seq<int>, cs: Seq<int>) -> int
    decreases cs.len(),
{
    if cs.len() == 0 {
        0
    } else {
        cost(fares, p.drop_last(), cs.drop_last()) + fares[p[cs.len() - 1]][cs.last()]
    }
}

pub open spec fn tour_from_to(fares: Seq<Seq<u64>>, p: Seq<int>, cs: Seq<int>, a: int, b: int) -> bool {
    tour(fares, p, cs) && p[0] == a && p.last() == b
}

// payable(fares, a, b, x): some tour from stop a to stop b costs exactly x.
pub open spec fn payable(fares: Seq<Seq<u64>>, a: int, b: int, x: int) -> bool {
    exists|p: Seq<int>, cs: Seq<int>| #[trigger] tour_from_to(fares, p, cs, a, b) && cost(fares, p, cs) == x
}

// ==== Part R ==================================================================================

// R1 · induction along a tour: a proof fn with `decreases cs.len()` calls itself on
// p.drop_last() and cs.drop_last(), the tour without its last leg (that is still a tour, by
// itself). The call adds its `ensures` at the shorter tour to the CONTEXT; the last leg i is then
// handled by naming its term cs[i], which fires the leg clause of tour.
proof fn r1_stops(fares: Seq<Seq<u64>>, p: Seq<int>, cs: Seq<int>, a: int, b: int)
    requires
        tour_from_to(fares, p, cs, a, b),
    ensures
        b == a + cs.len(),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let i: int = cs.len() - 1;
        r1_stops(fares, p.drop_last(), cs.drop_last(), a, p[i]);  // ◀ R1
        assert(0 <= cs[i]);  // ◀ R1
    }
}

// R2 · an argmin scan with a sentinel: best == n means "none yet". The invariant ties best to
// the value bp it stands for, and bounds every candidate scanned so far from below by bp. It
// changes the GOAL LIST (each must hold before the loop and be kept).
fn r2_cheapest(price: &Vec<u32>, sold: &Vec<bool>) -> (j: usize)
    requires
        price.len() == sold.len(),
    ensures
        j <= price.len(),
        j < price.len() ==> !sold[j as int]
            && forall|y: int| 0 <= y < price.len() && !#[trigger] sold[y] ==> price[j as int] <= price[y],
        j == price.len() ==> forall|y: int| 0 <= y < price.len() ==> #[trigger] sold[y],
{
    let n = price.len();
    let mut best: usize = n;
    let mut bp: u32 = 0;
    for i in 0..n
        invariant
            n == price.len(), n == sold.len(),
            best <= n,
            best < n ==> !sold[best as int] && price[best as int] == bp,  // ◀ R2
            best == n ==> forall|y: int| 0 <= y < i ==> #[trigger] sold[y],  // ◀ R2
            best < n ==> forall|y: int| 0 <= y < i && !#[trigger] sold[y] ==> bp <= price[y],  // ◀ R2
    {
        if !sold[i] && (best == n || price[i] < bp) {
            best = i;
            bp = price[i];
        }
    }
    best
}

// R3 · `let (a, c) = t[x][k];` reads a pair out of a nested Vec and names both halves. Like any
// exec read of t[x][k], it does not fire a forall stated over t.deep_view(); the bridge assert
// names the term t.deep_view()[x][k], which does. It changes the CONTEXT: a < m and c <= 1000.
fn r3_pair(t: &Vec<Vec<(usize, u32)>>, marks: &Vec<bool>, x: usize, k: usize) -> (r: u32)
    requires
        fits(t.deep_view(), marks.len() as int),
        x < t.len(),
        k < t[x as int].len(),
    ensures
        r <= 1001,
{
    let (a, c) = t[x][k];
    assert(t.deep_view()[x as int][k as int] == (a, c));  // ◀ R3
    // ? assert(t[x as int][k as int] == (a, c));
    if marks[a] { c + 1 } else { c }
}

// R4 · `let (p, cs) = choose|p: Seq<int>, cs: Seq<int>| P(p, cs);` names a witness of an exists
// with two bound variables: the result is a pair. It changes the CONTEXT: P(p, cs) is known (the
// exists is known here, from `requires`). A new witness built from p and cs then proves a new
// exists, once its trigger term is asserted (the R4 step).
proof fn r4_choose(fares: Seq<Seq<u64>>, a: int, b: int, c: int)
    requires
        exists|p: Seq<int>, cs: Seq<int>| #[trigger] tour_from_to(fares, p, cs, a, b),
        0 <= b < fares.len(),
        0 <= c < fares[b].len(),
    ensures
        exists|p: Seq<int>, cs: Seq<int>| #[trigger] tour_from_to(fares, p, cs, a, b + 1),
{
    let (p, cs) = choose|p: Seq<int>, cs: Seq<int>| #[trigger] tour_from_to(fares, p, cs, a, b);
    // ? assert(p.last() == b && cs.len() == p.len() - 1);
    assert(tour_from_to(fares, p.push(b + 1), cs.push(c), a, b + 1));  // ◀ R4
}

// R5 · extending a witness of a recursive spec over two sequences: cost(p2, cs2) unfolds through
// p2.drop_last() and cs2.drop_last(), and the verifier must see that these ARE p and cs. One
// `=~=` per sequence changes the CONTEXT (extensionality); without either, cost stays folded.
proof fn r5_extend(fares: Seq<Seq<u64>>, a: int, b: int, x: int, c: int)
    requires
        payable(fares, a, b, x),
        0 <= b < fares.len(),
        0 <= c < fares[b].len(),
    ensures
        payable(fares, a, b + 1, x + fares[b][c]),
{
    let (p, cs) = choose|p: Seq<int>, cs: Seq<int>|
        #[trigger] tour_from_to(fares, p, cs, a, b) && cost(fares, p, cs) == x;
    let p2 = p.push(b + 1);
    let cs2 = cs.push(c);
    assert(p2.drop_last() =~= p);  // ◀ R5
    assert(cs2.drop_last() =~= cs);  // ◀ R5
    assert(tour_from_to(fares, p2, cs2, a, b + 1));
    // ? assert(cost(fares, p2, cs2) == x + fares[b][c]);
}

// R6 · `loop` with `ensures E` and a `break`: E must hold at each break (with the invariant), and
// after the loop E is known. It changes the GOAL LIST at the break and the CONTEXT after the loop.
// A fact known only at the break (here, the branch condition) survives the loop only through E.
fn r6_first_zero(v: &Vec<u32>) -> (i: usize)
    ensures
        i <= v.len(),
        i < v.len() ==> v[i as int] == 0,
{
    let mut i: usize = 0;
    loop
        invariant
            i <= v.len(),
        ensures
            i < v.len() ==> v[i as int] == 0,  // ◀ R6
        decreases v.len() - i,
    {
        if i == v.len() || v[i] == 0 {
            break;
        }
        i = i + 1;
    }
    i
}

// pick(m) is a helper for R7 (not an entry): an unmarked index, or m.len() if all are marked.
fn pick(m: &Vec<bool>) -> (j: usize)
    ensures
        j <= m.len(),
        j < m.len() ==> !m[j as int],
        j == m.len() ==> forall|x: int| 0 <= x < m.len() ==> #[trigger] m[x],
{
    for i in 0..m.len()
        invariant
            forall|x: int| 0 <= x < i ==> #[trigger] m[x],
    {
        if !m[i] {
            return i;
        }
    }
    m.len()
}

// R7 · a ghost Set as a termination measure. `decreases n - seen.len()` needs seen.len() < n
// whenever a new element goes in. Set sizes are never compared by themselves:
// lemma_len_subset(a, b) (requires a.subset_of(b)) gives a.len() <= b.len(). Applied to
// seen.insert(j) inside set_int_range(0, n), it changes the CONTEXT: seen.len() + 1 <= n.
fn r7_mark_all(n: usize) -> (m: Vec<bool>)
    ensures
        m.len() == n,
        forall|x: int| 0 <= x < n ==> #[trigger] m[x],
{
    let mut m: Vec<bool> = vec![false; n];
    let ghost mut seen: Set<int> = Set::empty();
    loop
        invariant
            m.len() == n,
            forall|x: int| 0 <= x < n ==> (#[trigger] m[x] <==> seen.contains(x)),
            seen.subset_of(set_int_range(0, n as int)),
        ensures
            forall|x: int| 0 <= x < n ==> #[trigger] m[x],
        decreases n - seen.len(),
    {
        let j = pick(&m);
        if j == n {
            break;
        }
        // ? assert(seen.len() < n);
        proof {
            lemma_len_subset(seen.insert(j as int), set_int_range(0, n as int));  // ◀ R7
        }
        m.set(j, true);
        proof {
            seen = seen.insert(j as int);
        }
    }
    m
}

// R8 · `assert forall|p, cs, b| A implies B by { lemma(p, cs, b); }` turns a lemma into a forall:
// inside the block p, cs, b are arbitrary and A is known, the lemma call proves B there. It
// changes the CONTEXT: the whole forall is known afterwards.
proof fn r8_all_tours(fares: Seq<Seq<u64>>)
    ensures
        forall|p: Seq<int>, cs: Seq<int>, b: int|
            #[trigger] tour_from_to(fares, p, cs, 0, b) ==> b == cs.len(),
{
    assert forall|p: Seq<int>, cs: Seq<int>, b: int|
        #[trigger] tour_from_to(fares, p, cs, 0, b) implies b == cs.len() by {
        r1_stops(fares, p, cs, 0, b);  // ◀ R8
    }
}

// R9 · a forall in the context fires only at its trigger term. Here both facts in `requires`
// are triggered by m[y]; the goal mentions only d[x]. Asserting m[x] puts the term in front of
// the verifier, and both foralls fire at x: if m[x] is false, d[x] == 0 contradicts d[x] != 0.
proof fn r9_fire(m: Seq<bool>, d: Seq<u64>)
    requires
        m.len() == d.len(),
        forall|y: int| 0 <= y < m.len() && !#[trigger] m[y] ==> d[y] == 0,
        forall|y: int| 0 <= y < m.len() && #[trigger] m[y] ==> d[y] >= 5,
    ensures
        forall|x: int| 0 <= x < d.len() && #[trigger] d[x] != 0 ==> d[x] >= 5,
{
    assert forall|x: int| 0 <= x < d.len() && #[trigger] d[x] != 0 implies d[x] >= 5 by {
        assert(m[x]);  // ◀ R9
    }
}


// ==== Part W ==================================================================================

// W1 · R3 + R4 + R5: "every stop so far has a priced tour" as a forall-of-exists invariant. Each
// pass takes class 0 of the next leg: choose stop i's tour (R4), extend it (R5), push the price.
fn w1_class_zero(fares: &Vec<Vec<u64>>) -> (best: Vec<u64>)
    requires
        fares.len() <= 1000,
        forall|a: int| 0 <= a < fares.len() ==> fares[a].len() >= 1,
        forall|a: int, c: int| 0 <= a < fares.len() && 0 <= c < fares[a].len() ==>
            #[trigger] fares.deep_view()[a][c] <= 1000,
    ensures
        best.len() == fares.len() + 1,
        forall|b: int| 0 <= b <= fares.len() ==> payable(fares.deep_view(), 0, b, #[trigger] best[b] as int),
{
    let ghost fv = fares.deep_view();
    let mut best: Vec<u64> = Vec::new();
    best.push(0);
    assert(tour_from_to(fv, seq![0int], Seq::<int>::empty(), 0, 0));  // ◀ W1
    for i in 0..fares.len()
        invariant
            fv == fares.deep_view(), fares.len() <= 1000,
            forall|a: int| 0 <= a < fares.len() ==> fares[a].len() >= 1,
            forall|a: int, c: int| 0 <= a < fares.len() && 0 <= c < fares[a].len() ==>
                #[trigger] fv[a][c] <= 1000,
            best.len() == i + 1,
            forall|b: int| 0 <= b <= i ==> best[b] <= b * 1000,
            forall|b: int| 0 <= b <= i ==> payable(fv, 0, b, #[trigger] best[b] as int),
    {
        let f = fares[i][0];
        assert(fv[i as int][0] == f);  // ◀ W1
        let last = best[i];
        proof {
            let (p, cs) = choose|p: Seq<int>, cs: Seq<int>|
                #[trigger] tour_from_to(fv, p, cs, 0, i as int) && cost(fv, p, cs) == last;
            assert(p.push(i + 1).drop_last() =~= p);  // ◀ W1
            assert(cs.push(0).drop_last() =~= cs);  // ◀ W1
            assert(tour_from_to(fv, p.push(i + 1), cs.push(0), 0, i + 1));  // ◀ W1
        }
        best.push(last + f);
    }
    best
}

// W2 · R1 + R8: a potential on the stops. If lo[0] == 0 and no leg in any class costs less than
// the rise of lo along it, every tour from stop 0 costs at least lo at its end (induction on the
// tour, R1), and then for all tours at once (R8).
proof fn w2_potential(fares: Seq<Seq<u64>>, lo: Seq<int>, p: Seq<int>, cs: Seq<int>, b: int)
    requires
        lo.len() == fares.len() + 1,
        lo[0] == 0,
        forall|a: int, c: int| 0 <= a < fares.len() && 0 <= c < fares[a].len() ==>
            lo[a + 1] <= lo[a] + #[trigger] fares[a][c],
        tour_from_to(fares, p, cs, 0, b),
    ensures
        lo[b] <= cost(fares, p, cs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let i: int = cs.len() - 1;
        w2_potential(fares, lo, p.drop_last(), cs.drop_last(), p[i]);  // ◀ W2
    }
}

proof fn w2_all(fares: Seq<Seq<u64>>, lo: Seq<int>)
    requires
        lo.len() == fares.len() + 1,
        lo[0] == 0,
        forall|a: int, c: int| 0 <= a < fares.len() && 0 <= c < fares[a].len() ==>
            lo[a + 1] <= lo[a] + #[trigger] fares[a][c],
    ensures
        forall|p: Seq<int>, cs: Seq<int>, b: int|
            #[trigger] tour_from_to(fares, p, cs, 0, b) ==> lo[b] <= cost(fares, p, cs),
{
    assert forall|p: Seq<int>, cs: Seq<int>, b: int|
        #[trigger] tour_from_to(fares, p, cs, 0, b) implies lo[b] <= cost(fares, p, cs) by {
        w2_potential(fares, lo, p, cs, b);  // ◀ W2
    }
}

} // verus!
