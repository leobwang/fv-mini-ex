/* Guide for H055 (Treiber stack without address reuse).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - Some steps are not asserts but clauses of a `spec fn` (an invariant) or of a `requires`:
    comment out the whole line, and see which lemma needed it.
  - When a postcondition or precondition check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/08_concurrency/H055_treiber_stack_model_no_reuse/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H055` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a road map and a depot of bins,
no stack and no linked list of values).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, structs, enums, `matches`), forall and
exists with triggers, Seq (len, indexing, update, drop_first), Map (insert, indexing, dom), recursive
spec fns and recursive proof fns with decreases.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A road map: from stop p the road leads to stop m[p].to, and that leg is m[p].km long.
struct Stop {
    km: int,
    to: nat,
}

// a is one of the first n stops of the trip that starts at p
spec fn passes(m: Map<nat, Stop>, p: nat, n: nat, a: nat) -> bool
    decreases n,
{
    n > 0 && (a == p || passes(m, m[p].to, (n - 1) as nat, a))
}

// the length of the first n legs of the trip that starts at p
spec fn trip(m: Map<nat, Stop>, p: nat, n: nat) -> int
    decreases n,
{
    if n == 0 { 0 } else { m[p].km + trip(m, m[p].to, (n - 1) as nat) }
}

// the sum of a sequence, peeled off at the FIRST element
spec fn sum(q: Seq<int>) -> int
    decreases q.len(),
{
    if q.len() == 0 { 0 } else { q[0] + sum(q.drop_first()) }
}

// A depot: a crew of workers and numbered bins. A worker takes a new bin, fills it (as often as it
// likes), and ships it. Another worker can then check a shipped bin: it notes what it saw.
enum Crew {
    Free,
    Fills { bin: nat },
    Checks { bin: nat, saw: int },
}

struct Depot {
    bins: Map<nat, int>,   // bin number -> content
    next: nat,             // the number of the next new bin
    out: Set<nat>,         // the shipped bins
    crew: Seq<Crew>,       // what each worker is doing
}

// the bin that this worker is filling; 0 = none
spec fn held(c: Crew) -> nat {
    match c {
        Crew::Fills { bin } => bin,
        _ => 0,
    }
}

spec fn take(d: Depot, e: Depot, i: int) -> bool {
    d.crew[i] == Crew::Free && e == Depot {
        bins: d.bins.insert(d.next, 0),
        next: d.next + 1,
        crew: d.crew.update(i, Crew::Fills { bin: d.next }),
        ..d
    }
}

spec fn fill(d: Depot, e: Depot, i: int, x: int) -> bool {
    d.crew[i] matches Crew::Fills { bin } && e == Depot { bins: d.bins.insert(bin, x), ..d }
}

spec fn ship(d: Depot, e: Depot, i: int) -> bool {
    d.crew[i] matches Crew::Fills { bin } && e == Depot {
        out: d.out.insert(bin),
        crew: d.crew.update(i, Crew::Free),
        ..d
    }
}

spec fn look(d: Depot, e: Depot, i: int, b: nat) -> bool {
    d.crew[i] == Crew::Free && d.out.contains(b) && e == Depot {
        crew: d.crew.update(i, Crew::Checks { bin: b, saw: d.bins[b] }),
        ..d
    }
}

// worker i takes the depot from d to e in one step
spec fn moves(d: Depot, e: Depot, i: int) -> bool {
    &&& 0 <= i < d.crew.len()
    &&& take(d, e, i) || (exists|x: int| fill(d, e, i, x)) || ship(d, e, i) || (exists|b: nat| look(d, e, i, b))
}

// the claim: what a checker noted is still in the bin
spec fn notes_right(d: Depot) -> bool {
    forall|j: int| 0 <= j < d.crew.len() ==>
        (#[trigger] d.crew[j] matches Crew::Checks { bin, saw } ==> d.bins[bin] == saw)
}

// ==== Part R ==================================================================================

// R1 · a clause of an invariant changes the GOAL LIST and the CONTEXT of "every step keeps the
// invariant": it is known before the step and has to be proved after it. A claim that is true in
// every run may still not be kept by a step, because the lemma starts from ANY state that satisfies
// the invariant, also one that no run reaches. Here: a cell is written only while it is open, and
// read only when it is closed. The claim is "what was read is still there".
struct Cell {
    val: int,
    open: bool,
    saw: Option<int>,
}

spec fn cell_ok(c: Cell) -> bool {
    &&& c.saw is Some ==> c.saw->0 == c.val
    &&& c.saw is Some ==> !c.open  // ◀ R1
}

proof fn r1_step_keeps(c: Cell, d: Cell, x: int)
    requires
        cell_ok(c),
        ({
            ||| c.open && d == Cell { val: x, ..c }
            ||| c.open && d == Cell { open: false, ..c }
            ||| !c.open && d == Cell { saw: Some(c.val), ..c }
        }),
    ensures
        cell_ok(d),
{
}

// R2 · "no two workers hold the same bin" in the CONTEXT: a write to worker i's bin leaves worker
// j's bin alone. The clause speaks of held(crew[j]), a function of ONE worker's state, with the
// trigger crew[j]. That term occurs in every goal about worker j, so the clause is used by itself.
proof fn r2_other_bin(bins: Map<nat, int>, crew: Seq<Crew>, i: int, j: int, x: int)
    requires
        0 <= i < crew.len(),
        0 <= j < crew.len(),
        i != j,
        held(crew[j]) != 0,
        forall|j: int, k: int| 0 <= j < k < crew.len() && held(#[trigger] crew[j]) == held(#[trigger] crew[k]) ==> held(crew[j]) == 0,  // ◀ R2
    ensures
        bins.insert(held(crew[i]), x)[held(crew[j])] == bins[held(crew[j])],
{
    // ? assert(held(crew[i]) != held(crew[j]));
    // ? assert(held(crew.update(i, Crew::Free)[j]) == held(crew[j]));
    // ? assert(held(crew.update(i, Crew::Free)[i]) == 0);
}

// R3 · a write to a Map, `m.insert(a, x)`, in the CONTEXT: the entry at a is x, and the entry at
// every b KNOWN to be different from a is unchanged. `Stop { to: q, ..m[a] }` changes one field.
proof fn r3_map_write(m: Map<nat, Stop>, a: nat, b: nat, q: nat)
    requires
        m.dom().contains(b),
        a != b,  // ◀ R3
    ensures
        m.insert(a, Stop { to: q, ..m[a] })[b] == m[b],
{
    // ? assert(m.insert(a, Stop { to: q, ..m[a] }).dom().contains(b));
    // ? assert(m.insert(a, Stop { to: q, ..m[a] })[a].km == m[a].km);
}

// R4 · `assert(passes(m, p, n, p));` changes the CONTEXT: it MENTIONS a term. The hypothesis is a
// forall with the trigger passes(m, p, n, a), so it says nothing about the stop p until the term
// passes(m, p, n, p) appears. The assert itself is proved by unfolding passes once.
proof fn r4_first_stop(m: Map<nat, Stop>, m2: Map<nat, Stop>, p: nat, n: nat)
    requires
        n > 0,
        forall|a: nat| #[trigger] passes(m, p, n, a) ==> m2[a] == m[a],
    ensures
        m2[p] == m[p],
{
    // ? assert(m2[p] == m[p]);
    assert(passes(m, p, n, p));  // ◀ R4
}

// R5 · `assert forall|a| A(a) implies B(a) by { … }` changes the GOAL: prove B(a) for one arbitrary
// a with A(a) known. Here A(a) is about the trip that starts one stop later, and the hypothesis is
// about the whole trip. The assert inside mentions the hypothesis's trigger for this a; unfolding
// passes once proves it.
proof fn r5_rest_of_trip(m: Map<nat, Stop>, m2: Map<nat, Stop>, p: nat, n: nat)
    requires
        n > 0,
        forall|a: nat| #[trigger] passes(m, p, n, a) ==> m2[a] == m[a],
    ensures
        forall|a: nat| #[trigger] passes(m, m[p].to, (n - 1) as nat, a) ==> m2[a] == m[a],
{
    assert forall|a: nat| #[trigger] passes(m, m[p].to, (n - 1) as nat, a) implies m2[a] == m[a] by {
        // ? assert(m2[a] == m[a]);
        assert(passes(m, p, n, a));  // ◀ R5
    }
}

// R6 · `assert((seq![x] + q).drop_first() =~= q);` changes the CONTEXT. A spec fn that peels off the
// first element, unfolded on seq![x] + q, leaves the same fn on (seq![x] + q).drop_first(). The
// verifier does not see by itself that this is q. `=~=` compares the two entry by entry.
proof fn r6_add_in_front(q: Seq<int>, x: int)
    ensures
        sum(seq![x] + q) == x + sum(q),
{
    // ? assert(sum(seq![x] + q) == x + sum((seq![x] + q).drop_first()));
    assert((seq![x] + q).drop_first() =~= q);  // ◀ R6
}

// R7 · a run is a Seq with `forall|k| … #[trigger] hop(t[k], t[k + 1])`. To use it for the LAST hop,
// from t[k - 1] to t[k], write the term exactly as the trigger builds it: with t[k - 1 + 1]. The
// trigger matches the text of the index; the verifier knows afterwards that k - 1 + 1 is k.
spec fn hop(a: int, b: int) -> bool {
    a < b
}

proof fn r7_last_hop(t: Seq<int>, k: int)
    requires
        0 < k < t.len(),
        forall|k: int| 0 <= k < t.len() - 1 ==> #[trigger] hop(t[k], t[k + 1]),
    ensures
        hop(t[k - 1], t[k]),
{
    // ? assert(hop(t[k - 1], t[k]));
    assert(hop(t[k - 1], t[k - 1 + 1]));  // ◀ R7
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: an invariant for the depot. The claim alone is not kept: a fill could change a
// bin that somebody has noted. What rules this out is who may write a bin: only the worker that
// holds it. So the invariant says that a noted bin is shipped, that nobody holds a shipped bin, and
// (so that shipping a bin leaves it with no holder) that no two workers hold the same one.
spec fn kept(d: Depot) -> bool {
    &&& notes_right(d)
    &&& d.next >= 1  // ◀ W1
    &&& forall|b: nat| #[trigger] d.out.contains(b) ==> 0 < b < d.next  // ◀ W1
    &&& forall|j: int| 0 <= j < d.crew.len() ==> (#[trigger] d.crew[j] matches Crew::Fills { bin } ==> 0 < bin < d.next)  // ◀ W1
    &&& forall|j: int, k: int| 0 <= j < k < d.crew.len() && held(#[trigger] d.crew[j]) == held(#[trigger] d.crew[k]) ==> held(d.crew[j]) == 0  // ◀ W1
    &&& forall|j: int, b: nat| 0 <= j < d.crew.len() && #[trigger] d.out.contains(b) ==> held(#[trigger] d.crew[j]) != b  // ◀ W1
    &&& forall|j: int| 0 <= j < d.crew.len() ==> (#[trigger] d.crew[j] matches Crew::Checks { bin, .. } ==> d.out.contains(bin))  // ◀ W1
}

proof fn w1_kept(d: Depot, e: Depot, i: int)
    requires
        kept(d),
        moves(d, e, i),
    ensures
        kept(e),
{
}

// W2 · R4 + R5 and an induction: a trip has the same length on a new map that agrees with the old
// one on every stop the trip passes. This is a FRAME lemma: what I do not touch does not change.
proof fn w2_same_trip(m: Map<nat, Stop>, m2: Map<nat, Stop>, p: nat, n: nat)
    requires
        forall|a: nat| #[trigger] passes(m, p, n, a) ==> m2[a] == m[a],
    ensures
        trip(m2, p, n) == trip(m, p, n),
    decreases n,
{
    if n > 0 {
        assert(passes(m, p, n, p));  // ◀ W2
        assert forall|a: nat| #[trigger] passes(m, m[p].to, (n - 1) as nat, a) implies m2[a] == m[a] by {
            assert(passes(m, p, n, a));  // ◀ W2
        }
        w2_same_trip(m, m2, m[p].to, (n - 1) as nat);  // ◀ W2
    }
}

// W3 · R4 + R5 on two trips: a fact about every stop of a trip, after the start has moved. The new
// trip starts at q, and one leg later it is the old one. So a stop on it is q or was on the old trip.
proof fn w3_new_start(m: Map<nat, Stop>, paved: Set<nat>, p: nat, q: nat, n: nat)
    requires
        m[q].to == p,
        paved.contains(q),
        forall|a: nat| #[trigger] passes(m, p, n, a) ==> paved.contains(a),
    ensures
        forall|a: nat| #[trigger] passes(m, q, n + 1, a) ==> paved.contains(a),
{
    assert forall|a: nat| #[trigger] passes(m, q, n + 1, a) implies paved.contains(a) by {
        assert(a == q || passes(m, p, n, a));  // ◀ W3
    }
}

// W4 · R6 + R7 and an induction: a claim about every state of a run. Here a state is a queue, and one
// step puts a customer with x >= 0 items in front. The claim, sum >= 0, holds in t[0]. For a later
// state: the claim for the state before it, the step between the two, and the lemma for one step.
spec fn joins(q: Seq<int>, r: Seq<int>, x: int) -> bool {
    x >= 0 && r == seq![x] + q
}

proof fn w4_whole_run(t: Seq<Seq<int>>, xs: Seq<int>, k: int)
    requires
        t.len() == xs.len() + 1,
        t[0].len() == 0,
        forall|k: int| 0 <= k < xs.len() ==> #[trigger] joins(t[k], t[k + 1], xs[k]),
        0 <= k < t.len(),
    ensures
        sum(t[k]) >= 0,
    decreases k,
{
    if k > 0 {
        w4_whole_run(t, xs, k - 1);  // ◀ W4
        assert(joins(t[k - 1], t[k - 1 + 1], xs[k - 1]));  // ◀ W4
        r6_add_in_front(t[k - 1], xs[k - 1]);  // ◀ W4
    }
}

} // verus!
