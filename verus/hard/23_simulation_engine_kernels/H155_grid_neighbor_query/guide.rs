/* Guide for H155 (Grid neighbour query is sound and complete).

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
  - From a terminal: `tools/check-file verus/hard/23_simulation_engine_kernels/H155_grid_neighbor_query/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H155` runs every experiment and
    prints what it says. For your own scratch files and for the SKELETON's checkpoints:
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no points, no cells, no grid).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn, proof fn,
proof blocks, forall with #[trigger]).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// The module depot holds a row of crates with secret weights. Outside the module a Depot can only be
// asked, one crate at a time, and every question is counted.
//   d.kg()        its weights, a Seq<u32> (closed: outside, only a name)
//   d.asked()     how many questions so far (closed, ghost: it costs nothing at run time)
//   d.weigh(k)    the weight of crate k; counts one question
pub mod depot {
    use vstd::prelude::*;

    pub struct Depot {
        crates: Vec<u32>,
        count: Ghost<int>,
    }

    impl Depot {
        pub closed spec fn kg(&self) -> Seq<u32> {
            self.crates@
        }

        pub closed spec fn asked(&self) -> int {
            self.count@
        }

        pub fn weigh(&mut self, k: usize) -> (g: u32)
            requires
                k < old(self).kg().len(),
            ensures
                g == old(self).kg()[k as int],
                final(self).kg() == old(self).kg(),
                final(self).asked() == old(self).asked() + 1,
        {
            proof {
                self.count@ = self.count@ + 1;
            }
            self.crates[k]
        }
    }
}

use depot::Depot;

// plays(song, day): the radio plan has this song on this day.
pub open spec fn plays(plan: Seq<int>, song: int, day: int) -> bool {
    plan[day] % 10 == song
}

// The rain of the first n days.
pub open spec fn rain(mm: Seq<nat>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { rain(mm, n - 1) + mm[n - 1] }
}

// ==== Part R ==================================================================================

// R1 · a `pub closed spec fn` changes the CONTEXT outside its module: d.kg() is only a name there,
// and the field behind it is private. After d.weigh(k) you know what weigh's `ensures` say about
// final(d), nothing else. A loop that calls it changes d, so the invariant must say that d still
// has the old weights.
fn r1_frame(d: &mut Depot, lo: usize, hi: usize) -> (heavy: bool)
    requires
        lo <= hi <= old(d).kg().len(),
    ensures
        final(d).kg() == old(d).kg(),
{
    let mut heavy = false;
    for k in lo..hi
        invariant
            hi <= old(d).kg().len(),
            d.kg() == old(d).kg(),  // ◀ R1
    {
        // ? let raw = d.crates[k];
        let g = d.weigh(k);
        if g > 500 {
            heavy = true;
        }
    }
    heavy
}

// R2 · a COST invariant changes the GOAL LIST: the count now, minus the count at the start, is at
// most the number of passes so far. At the end of `for k in lo..hi` that number is hi - lo.
// `old(d)` is d at the start of the function.
fn r2_cost(d: &mut Depot, lo: usize, hi: usize)
    requires
        lo <= hi <= old(d).kg().len(),
    ensures
        final(d).asked() <= old(d).asked() + (hi - lo),
{
    for k in lo..hi
        invariant
            hi <= old(d).kg().len(),
            d.kg() == old(d).kg(),
            d.asked() <= old(d).asked() + (k - lo),  // ◀ R2
    {
        if k % 2 == 0 {
            let g = d.weigh(k);
        }
        // ? let again = d.weigh(k); let more = d.weigh(k);
    }
}

// R3 · two proof lines beside a push change the CONTEXT. `broadcast use …group_seq_properties` makes
// `s.push(x).contains(y) <==> y == x || s.contains(y)` known. `no_duplicates` after the push needs
// "x is not in the list yet", asserted before the push.
fn r3_push(w: &mut Vec<u32>, x: u32)
    requires
        old(w)@.no_duplicates(),
        forall|y: u32| #[trigger] old(w)@.contains(y) ==> y < x,
    ensures
        final(w)@.no_duplicates(),
        forall|y: u32| #[trigger] final(w)@.contains(y) <==> old(w)@.contains(y) || y == x,
{
    broadcast use vstd::seq_lib::group_seq_properties;  // ◀ R3
    assert(!w@.contains(x));  // ◀ R3
    w.push(x);
}

// R4 · s.index_of(x) changes the CONTEXT: it names a position of x in s. It is a position of x only
// when s contains x, and the verifier uses that only once `s.contains(x)` is written down.
proof fn r4_index_of(queue: Seq<u64>, n: u64, x: u64)
    requires
        forall|y: u64| #[trigger] queue.contains(y) <==> y < n,
        x < n,
    ensures
        0 <= queue.index_of(x) < queue.len(),
        queue[queue.index_of(x)] == x,
{
    // ? assert(queue[queue.index_of(x)] == x);
    assert(queue.contains(x));  // ◀ R4
}

// The other way round: when no entry occurs twice, the entry at k stands at position k.
proof fn r4_back(queue: Seq<u64>, k: int)
    requires
        0 <= k < queue.len(),
        queue.no_duplicates(),
{
    // ? assert(queue.index_of(queue[k]) == k);
}

// R5 · a `forall` whose trigger is a named predicate changes the CONTEXT only where that predicate is
// written down. The goal below speaks about plan[9], not about `plays`, so nothing fires by itself.
proof fn r5_named(plan: Seq<int>)
    requires
        plan.len() == 28,
        forall|song: int, day: int| 0 <= song < 4 && 7 * song <= day < 7 * song + 7
            ==> #[trigger] plays(plan, song, day),
    ensures
        plan[9] % 10 == 1,
{
    assert(plays(plan, 1, 9));  // ◀ R5
}

// R6 · a `proof fn` that RETURNS a value changes the CONTEXT of its caller: `let d = l(x);` gives a d
// with l's `ensures`. That is how a lemma hands over a witness. Here it finds a day with rain, by
// looking at the last day and, if that was dry, at the days before it (recursion, `decreases n`).
proof fn r6_find(mm: Seq<nat>, n: int) -> (d: int)
    requires
        0 <= n <= mm.len(),
        rain(mm, n) > 0,
    ensures
        0 <= d < n,
        mm[d] > 0,
    decreases n,
{
    if mm[n - 1] > 0 {
        n - 1
    } else {
        // ? assert(rain(mm, n - 1) > 0);
        r6_find(mm, n - 1)
    }
}

proof fn r6_use(mm: Seq<nat>)
    requires
        rain(mm, mm.len() as int) > 0,
    ensures
        exists|d: int| 0 <= d < mm.len() && #[trigger] mm[d] > 0,
{
    let d = r6_find(mm, mm.len() as int);  // ◀ R6
}

// R7 · `by (nonlinear_arith) requires …` changes the GOAL: a bound on a square gives a bound on the
// number, which the verifier does not see otherwise. Division by a literal needs no such help.
proof fn r7_square(t: int, s: int)
    requires
        t * t <= s * s,
        0 <= s,
    ensures
        -s <= t <= s,
{
    assert(-s <= t <= s) by (nonlinear_arith) requires t * t <= s * s, 0 <= s;  // ◀ R7
}

proof fn r7_weeks(a: int, b: int)
    requires
        a <= b <= a + 14,
{
    // ? assert(b / 7 <= a / 7 + 2);
    // ? assert(b / 7 <= a / 7 + 1);
}

// R8 · `assert forall|y| (A(y) <==> B(y)) by { … }` changes the CONTEXT: the block proves both
// directions for one arbitrary y. When only one direction needs a lemma, call it under an `if` with
// that direction's hypothesis; the lemma's `requires` is then known.
proof fn r8_iff(w: Seq<int>)
    requires
        forall|y: int| #[trigger] w.contains(y) <==> -9 <= y <= 9 && y * y <= 9 * 9,
    ensures
        forall|y: int| #[trigger] w.contains(y) <==> y * y <= 9 * 9,
{
    assert forall|y: int| #[trigger] w.contains(y) <==> y * y <= 9 * 9 by {
        if y * y <= 9 * 9 {
            r7_square(y, 9);  // ◀ R8
        }
    }
}

// The same block with `implies`, for a fact about every x < n: inside the block x < n is known, and what
// works for one x (here R4's assert) goes there. #[trigger] marks the term that brings the fact back later.
proof fn r8_every(queue: Seq<u64>, n: u64)
    requires
        forall|y: u64| #[trigger] queue.contains(y) <==> y < n,
    ensures
        forall|x: u64| x < n ==> 0 <= #[trigger] queue.index_of(x) < queue.len(),
{
    assert forall|x: u64| x < n implies 0 <= #[trigger] queue.index_of(x) < queue.len() by {
        // ? assert(queue.index_of(x) < queue.len());
        assert(queue.contains(x));  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R3 in a helper that APPENDS to a list it is given: add the multiples of 3 in lo..hi to out.
// The contract speaks about the old list, so that several calls can be chained: new list = old list
// plus this range's hits. "No duplicates" needs the old list to hold only numbers below lo.
fn w1_threes(lo: u32, hi: u32, out: &mut Vec<u32>)
    requires
        lo <= hi,
        old(out)@.no_duplicates(),
        forall|y: u32| #[trigger] old(out)@.contains(y) ==> y < lo,
    ensures
        final(out)@.no_duplicates(),
        forall|y: u32| #[trigger]
            final(out)@.contains(y) <==> old(out)@.contains(y) || (lo <= y < hi && y % 3 == 0),
{
    for k in lo..hi
        invariant
            out@.no_duplicates(),
            forall|y: u32| #[trigger] old(out)@.contains(y) ==> y < lo,  // ◀ W1
            forall|y: u32| #[trigger] out@.contains(y) <==> old(out)@.contains(y) || (lo <= y < k && y % 3 == 0),  // ◀ W1
    {
        if k % 3 == 0 {
            broadcast use vstd::seq_lib::group_seq_properties;
            assert(!out@.contains(k));
            out.push(k);
        }
    }
}

// W2 · W1 + R7 + R8: all multiples of 3 whose distance to c is at most 5, the distance given by its
// square. Look only at a small range, cut off at 0, and prove that nothing outside it qualifies.
fn w2_around(c: u32) -> (out: Vec<u32>)
    requires
        c <= 1000,
    ensures
        forall|y: u32| #[trigger] out@.contains(y) <==> y % 3 == 0 && (y - c) * (y - c) <= 5 * 5,
{
    let mut out: Vec<u32> = Vec::new();
    let lo = if c >= 5 { c - 5 } else { 0 };
    w1_threes(lo, c, &mut out);
    w1_threes(c, c + 6, &mut out);
    proof {
        assert forall|y: u32| #[trigger] out@.contains(y) <==> y % 3 == 0 && (y - c) * (y - c) <= 5 * 5 by {
            if (y - c) * (y - c) <= 5 * 5 {
                r7_square(y - c, 5);  // ◀ W2
            }
            if -5 <= y - c <= 5 {
                assert((y - c) * (y - c) <= 5 * 5) by (nonlinear_arith) requires -5 <= y - c <= 5;  // ◀ W2
            }
        }
    }
    out
}

} // verus!
