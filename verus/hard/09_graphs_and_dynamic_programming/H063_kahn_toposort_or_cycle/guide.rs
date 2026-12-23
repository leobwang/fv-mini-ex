/* Guide for H063 (Kahn's algorithm with a cycle certificate).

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
  - From a terminal: `tools/check-file verus/hard/09_graphs_and_dynamic_programming/H063_kahn_toposort_or_cycle/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H063` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, copy your problem.rs (or solution.rs), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (switches and tickets, no graph).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), the M037 constructs (Vec::new/push, for loops, loop isolation),
#[verifier::loop_isolation(false)] (M111), the deep_view bridge assert (E103, M110), and
`assert forall … implies … by { … }` with `choose` (H060).
*/
use vstd::prelude::*;
use vstd::set_lib::set_int_range;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// a: Seq<bool> is a row of switches. marks(a, x) counts the switches that are on among a[0..x-1];
// it peels off the LAST index, x - 1. on(a, y) says switch y exists and is on.
pub open spec fn marks(a: Seq<bool>, x: int) -> nat
    decreases x,
{
    if x <= 0 { 0 } else { marks(a, x - 1) + if a[x - 1] { 1nat } else { 0nat } }
}

pub open spec fn on(a: Seq<bool>, y: int) -> bool {
    0 <= y < a.len() && a[y]
}

// hits(s, c) counts the entries of the ticket list s equal to c. It peels off the FIRST entry.
pub open spec fn hits(s: Seq<u32>, c: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] == c { 1nat } else { 0nat }) + hits(s.drop_first(), c) }
}

// ==== Part R ==================================================================================

// R1 · a lemma stated for EVERY prefix bound x, proved by a recursive call at x - 1, changes the
// CONTEXT. marks unfolds one level by itself (marks(a, x) from marks(a, x - 1)), but what that
// unfolding leaves, marks(a, x - 1) against marks(b, x - 1), is the same lemma one step down:
// the call supplies it. Stating it only at x = a.len() would leave no smaller case to call.
proof fn r1_flip(a: Seq<bool>, b: Seq<bool>, y: int, x: int)
    requires
        a.len() == b.len(),
        0 <= y < a.len(),
        a[y],
        !b[y],
        forall|z: int| 0 <= z < a.len() && z != y ==> a[z] == b[z],
        0 <= x <= a.len(),
    ensures
        marks(a, x) == marks(b, x) + if y < x { 1nat } else { 0nat },
    decreases x,
{
    if x > 0 {
        // ? assert(marks(a, x) == marks(a, x - 1) + if a[x - 1] { 1nat } else { 0nat });
        r1_flip(a, b, y, x - 1);  // ◀ R1
    }
}

// R2 · an `exists` on one side of `<==>` is a GOAL with no witness search: when the count is
// positive because of index x - 1 itself, assert the exists' trigger term at x - 1,
// on(a, x - 1). The unfolded marks mentions a[x - 1], which is not that term.
proof fn r2_some_on(a: Seq<bool>, x: int)
    requires
        0 <= x <= a.len(),
    ensures
        marks(a, x) > 0 <==> exists|y: int| 0 <= y < x && #[trigger] on(a, y),
    decreases x,
{
    if x > 0 {
        r2_some_on(a, x - 1);
        if a[x - 1] {
            // ? assert(exists|y: int| 0 <= y < x && #[trigger] on(a, y));
            assert(on(a, x - 1));  // ◀ R2
        }
    }
}

// R3 · counting the REST of a sequence: invariant m + hits(rest from k, c) == hits(all, c).
// hits peels the FIRST entry, so two `=~=` asserts change the CONTEXT: before the loop "the rest
// from 0 is all of v", and in the body "the rest from k without its first entry is the rest from
// k + 1". Then hits on the rest from k unfolds onto the rest from k + 1.
fn r3_rest(v: &Vec<u32>, c: u32) -> (m: u64)
    ensures
        m == hits(v@, c),
{
    let mut m: u64 = 0;
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ R3
    for k in 0..v.len()
        invariant
            m + hits(v@.subrange(k as int, v.len() as int), c) == hits(v@, c),
            m <= k,
    {
        assert(v@.subrange(k as int, v.len() as int).drop_first() =~= v@.subrange(k + 1, v.len() as int));  // ◀ R3
        // ? assert(hits(v@.subrange(k as int, v.len() as int), c) == (if v[k as int] == c { 1nat } else { 0nat }) + hits(v@.subrange(k + 1, v.len() as int), c));
        if v[k] == c {
            m = m + 1;
        }
    }
    m
}

// R4 · `broadcast use vstd::seq_lib::lemma_seq_contains_after_push;` changes the CONTEXT:
// s.push(x).contains(y) <==> s.contains(y) || y == x becomes known. Without it, `contains` after a
// push is an exists with no witness. Here it is inside the fn; at module level (a line among the
// items inside `verus! { }`) it covers every fn and every loop body in the file.
fn r4_push(w: &mut Vec<u32>, x: u32)
    ensures
        forall|y: u32| old(w)@.contains(y) ==> final(w)@.contains(y),
        final(w)@.contains(x),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;  // ◀ R4
    w.push(x);
}

// R4, its reach · inside a fn body, `broadcast use` covers the loop bodies after it only when
// the loops see the fn's context, as under #[verifier::loop_isolation(false)]. Loops are isolated
// by default: then the loop body starts from its invariant alone, without the broadcast fact.
#[verifier::loop_isolation(false)]  // ◀ R4
fn r4_push_all(n: u32) -> (w: Vec<u32>)
    ensures
        forall|y: u32| y < n ==> w@.contains(y),
{
    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    let mut w: Vec<u32> = Vec::new();
    for i in 0..n
        invariant
            forall|y: u32| y < i ==> #[trigger] w@.contains(y),
    {
        w.push(i);
    }
    w
}

// R5 · after `w.pop().unwrap()`, w@ is the old w@ without its last entry and the result is that
// entry. A fact `old.contains(y)` does not carry over by itself: choose y's old index i (not the
// last one, since y != top) and assert w@[i] == y, the witness of the new `contains`.
fn r5_pop(w: &mut Vec<u32>) -> (top: u32)
    requires
        old(w).len() > 0,
    ensures
        forall|y: u32| old(w)@.contains(y) && y != top ==> final(w)@.contains(y),
{
    let ghost w0 = w@;
    let top = w.pop().unwrap();
    // ? assert(w@ =~= w0.drop_last() && top == w0.last());
    assert forall|y: u32| #[trigger] w0.contains(y) && y != top implies w@.contains(y) by {
        let i = choose|i: int| 0 <= i < w0.len() && w0[i] == y;
        assert(w@[i] == y);  // ◀ R5
    }
    top
}

// R6 · `decreases left.len()` on a ghost Set changes the GOAL LIST: every pass must make the set
// smaller. `left.remove(x)` is one smaller exactly when left.contains(x) is known, so the
// invariant keeps "everything still to do is in left", and each pass removes the item it does.
fn r6_drain(n: usize) {
    let ghost mut left = set_int_range(0, n as int);
    let mut i: usize = 0;
    while i < n
        invariant
            forall|y: int| i <= y < n ==> #[trigger] left.contains(y),  // ◀ R6
        decreases left.len(),
    {
        // ? assert(left.contains(i as int));
        proof { left = left.remove(i as int); }  // ◀ R6
        i = i + 1;
    }
}

// R7 · `assert(a@ =~= Seq::new(n as nat, |i: int| true));` changes the CONTEXT. vec![true; n]
// gives a@ entry by entry; a spec fn applied to a@ and to Seq::new(…) are equal only once the two
// sequences are known equal, and an equality needed inside a function argument is not proved
// element by element unless `=~=` asks for it.
fn r7_all_on(n: usize) -> (a: Vec<bool>)
    ensures
        marks(a@, n as int) == marks(Seq::new(n as nat, |i: int| true), n as int),
{
    let a = vec![true; n];
    // ? assert(marks(a@, n as int) == marks(Seq::new(n as nat, |i: int| true), n as int));
    assert(a@ =~= Seq::new(n as nat, |i: int| true));  // ◀ R7
    a
}

// ==== Part W ==================================================================================

// W1 · R1 at every x at once: an `assert forall … implies … by { r1_flip(…, x); }` turns the
// one-x lemma into a forall fact (the shape a loop invariant over every bucket needs).
proof fn w1_flip_everywhere(a: Seq<bool>, y: int)
    requires
        0 <= y < a.len(),
        a[y],
    ensures
        forall|x: int| 0 <= x <= a.len() ==>
            #[trigger] marks(a, x) == marks(a.update(y, false), x) + if y < x { 1nat } else { 0nat },
{
    assert forall|x: int| 0 <= x <= a.len() implies
        #[trigger] marks(a, x) == marks(a.update(y, false), x) + if y < x { 1nat } else { 0nat } by {
        r1_flip(a, a.update(y, false), y, x);  // ◀ W1
    }
}

// W2 · R3 counting down: m starts at hits(v@, c) and drops by one at every ticket c. The invariant
// m == hits(rest from k, c) makes `m - 1` safe (the rest starts with a c, so m >= 1), and m hits 0
// exactly at the last c, where it is recorded with a push.
fn w2_count_down(v: &Vec<u32>, c: u32, m0: u64) -> (zero_at: Vec<usize>)
    requires
        m0 == hits(v@, c),
    ensures
        forall|j: int| 0 <= j < zero_at.len() ==> #[trigger] zero_at[j] < v.len(),
{
    let mut m = m0;
    let mut zero_at: Vec<usize> = Vec::new();
    assert(v@.subrange(0, v.len() as int) =~= v@);
    for k in 0..v.len()
        invariant
            m == hits(v@.subrange(k as int, v.len() as int), c),  // ◀ W2
            forall|j: int| 0 <= j < zero_at.len() ==> #[trigger] zero_at[j] < v.len(),
    {
        assert(v@.subrange(k as int, v.len() as int).drop_first() =~= v@.subrange(k + 1, v.len() as int));
        if v[k] == c {
            // ? assert(m >= 1);
            m = m - 1;
            if m == 0 {
                zero_at.push(k);
            }
        }
    }
    zero_at
}

} // verus!
