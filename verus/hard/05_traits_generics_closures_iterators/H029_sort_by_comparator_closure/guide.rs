/* Guide for H029 (Sort price levels with a comparator closure).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H029_sort_by_comparator_closure/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H029` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sort, no price levels).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, spec fn, proof
fn), E031 (a swap keeps the multiset), E091 (a closure literal with requires/ensures,
f.requires, f.ensures) and M070 (a comparator closure tied to a Ghost spec function, closure
facts restated in a loop invariant).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Task has a due date (an integer day) and an id. The generic entries take a closure f over
// two values of a type E, answering a bool, and a ghost relation r: spec_fn(E, E) -> bool, read
// "r(a, b): a may go before b".
#[derive(Clone, Copy)]
struct Task {
    due: u32,
    id: u8,
}

// ask2(f, x, y) calls f once on (x, y). Its contract is the one a direct call `f(x, y)` has: it
// needs f.requires((x, y)) and gives f.ensures((x, y), b). The entries call ask2(&f, x, y): when a
// toggle breaks the call's requirement, the error then reads "precondition not satisfied". A
// direct `f(x, y)` reports the same failure as "Call to non-static function fails to satisfy
// `callee.requires(args)`".
fn ask2<E, F: Fn(E, E) -> bool>(f: &F, x: E, y: E) -> (b: bool)
    requires
        f.requires((x, y)),
    ensures
        f.ensures((x, y), b),
{
    f(x, y)
}

// ==== Part R ==================================================================================

// R1 · a call `f(x, y)` of a two-argument closure `F: Fn(E, E) -> bool` changes the GOAL, then the
// CONTEXT: first f.requires((x, y)) must be known, afterwards f.ensures((x, y), b) is. The
// arguments go in as one PAIR, (x, y). A requires about every pair, with
// `#[trigger] f.requires((a, c))`, gives the first for any two values, in either order.
fn r1_both_ways<E: Copy, F: Fn(E, E) -> bool>(x: E, y: E, f: F) -> (p: (bool, bool))
    requires
        forall|a: E, c: E| #[trigger] f.requires((a, c)),  // ◀ R1
    ensures
        f.ensures((x, y), p.0),
        f.ensures((y, x), p.1),
{
    // ? assert(f.requires((y, x)));
    let b1 = ask2(&f, x, y);
    let b2 = ask2(&f, y, x);
    (b1, b2)
}

// R2 · the TIE `forall|a, c, o| #[trigger] f.ensures((a, c), o) ==> o == r(a, c)` changes the
// CONTEXT: after a call, the answer b is r(x, y). f.ensures is a relation, so the tie says that
// EVERY answer f may give is the right one; it never assumes f is deterministic.
fn r2_answer<E: Copy, F: Fn(E, E) -> bool>(x: E, y: E, f: F, Ghost(r): Ghost<spec_fn(E, E) -> bool>) -> (b: bool)
    requires
        forall|a: E, c: E| #[trigger] f.requires((a, c)),
        forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),  // ◀ R2
    ensures
        b == r(x, y),
{
    let b = ask2(&f, x, y);
    // ? assert(f.ensures((x, y), b));
    b
}

// R3 · a LAW as a quantified requires on the ghost relation changes the CONTEXT. Totality,
// `forall|a, c| #[trigger] r(a, c) || r(c, a)`, is what a false answer is worth: from !r(x, y) it
// gives r(y, x). At a == c it also gives r(x, x) (reflexivity).
fn r3_ordered<E: Copy, F: Fn(E, E) -> bool>(x: E, y: E, f: F, Ghost(r): Ghost<spec_fn(E, E) -> bool>) -> (p: (E, E))
    requires
        forall|a: E, c: E| #[trigger] f.requires((a, c)),
        forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),
        forall|a: E, c: E| #[trigger] r(a, c) || r(c, a),  // ◀ R3
    ensures
        r(p.0, p.1),
{
    // ? assert(r(x, x));
    if ask2(&f, x, y) {
        (x, y)
    } else {
        // ? assert(r(y, x));
        (y, x)
    }
}

// R4 · transitivity with a MULTI-TRIGGER, `#[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c)`,
// changes the CONTEXT: an instance fires when two terms r(x, y) and r(y, z) that share the middle
// value are both in the context, and then r(x, z) is known.
proof fn r4_chain<E>(r: spec_fn(E, E) -> bool, x: E, y: E, z: E)
    requires
        forall|a: E, b: E, c: E| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c),  // ◀ R4
        r(x, y),
        r(y, z),
    ensures
        r(x, z),
{
    // ? assert(r(z, x));
}

// R5 · loop isolation hides the closure facts too: inside a loop the requires are not known, so
// f.requires on every pair and the tie are restated in the invariant, each with its #[trigger].
// (The laws of R3 and R4 are restated the same way when the body needs them.)
fn r5_all_after<E: Copy, F: Fn(E, E) -> bool>(v: &Vec<E>, x: E, f: F, Ghost(r): Ghost<spec_fn(E, E) -> bool>) -> (b: bool)
    requires
        forall|a: E, c: E| #[trigger] f.requires((a, c)),
        forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),
    ensures
        b ==> forall|k: int| 0 <= k < v.len() ==> r(x, v[k]),
{
    for i in 0..v.len()
        invariant
            forall|a: E, c: E| #[trigger] f.requires((a, c)),  // ◀ R5
            forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),  // ◀ R5
            forall|k: int| 0 <= k < i ==> r(x, v[k]),
    {
        if !ask2(&f, x, v[i]) {
            return false;
        }
    }
    true
}

// R6 · a swap is two temporaries and two `v.set` calls (`v.swap` is not supported), and
// `broadcast use vstd::seq_lib::group_to_multiset_ensures;` changes the CONTEXT: it says how
// to_multiset changes under `update`, so the two sets keep the multiset (E031).
fn r6_swap_ends(w: &mut Vec<u8>)
    requires
        old(w).len() >= 2,
    ensures
        final(w)@.to_multiset() == old(w)@.to_multiset(),
        final(w)[0] == old(w)[old(w).len() - 1],
{
    let n = w.len();
    let a = w[0];
    let b = w[n - 1];
    w.set(0, b);
    w.set(n - 1, a);
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ R6
    }
}

// R7 · `assert(t.to_multiset().count(t[k]) > 0);` changes the CONTEXT. Equal multisets say
// nothing about positions until a count term appears: the group's lemma "s.contains(x) <==>
// s.to_multiset().count(x) > 0" fires on that term, for t and then for s.
proof fn r7_still_there<E>(s: Seq<E>, t: Seq<E>, k: int)
    requires
        s.to_multiset() == t.to_multiset(),
        0 <= k < t.len(),
    ensures
        s.contains(t[k]),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // ? assert(s.contains(t[k]));
    assert(t.to_multiset().count(t[k]) > 0);  // ◀ R7
}

// R8 · a two-parameter closure literal `|a: Task, b: Task| -> (ok: bool) ensures … { … }` and the
// matching ghost spec closure `Ghost(|a: Task, b: Task| a.due <= b.due)` change the CONTEXT where
// they are passed: the closure's ensures is the callee's tie, and the verifier applies the spec
// closure by itself, so the law (totality of <= on u32) is linear arithmetic and needs no proof.
// The first probe passes a spec closure that does not match by_due; the second passes a matching
// pair that is not total.
fn r8_earlier(t1: Task, t2: Task) -> (p: (Task, Task))
    ensures
        p.0.due <= p.1.due,
{
    let by_due = |a: Task, b: Task| -> (ok: bool)
        ensures ok == (a.due <= b.due),  // ◀ R8
        { a.due <= b.due };
    // ? let bad = r3_ordered(t1, t2, by_due, Ghost(|a: Task, b: Task| a.due < b.due));
    // ? let bad = r3_ordered(t1, t2, |a: Task, b: Task| -> (ok: bool) ensures ok == (a.due < b.due) { a.due < b.due }, Ghost(|a: Task, b: Task| a.due < b.due));
    r3_ordered(t1, t2, by_due, Ghost(|a: Task, b: Task| a.due <= b.due))
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R4 + R5: is v sorted by r? Check neighbours only; transitivity extends a sorted
// prefix by one element. invariant: the closure facts and the law, restated (R5), and "the prefix
// v[0..k) is sorted by r". In the body: ask f about v[k - 1], v[k] (R1, R2); a true answer and
// the prefix chain to every new pair (i, k) (R4).
fn w1_is_sorted<E: Copy, F: Fn(E, E) -> bool>(v: &Vec<E>, f: F, Ghost(r): Ghost<spec_fn(E, E) -> bool>) -> (b: bool)
    requires
        forall|a: E, c: E| #[trigger] f.requires((a, c)),
        forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),
        forall|a: E, b: E, c: E| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c),
    ensures
        b ==> forall|i: int, j: int| 0 <= i < j < v.len() ==> r(v[i], v[j]),
{
    if v.len() == 0 {
        return true;
    }
    for k in 1..v.len()
        invariant
            forall|a: E, c: E| #[trigger] f.requires((a, c)),
            forall|a: E, c: E, o: bool| #[trigger] f.ensures((a, c), o) ==> o == r(a, c),
            forall|a: E, b: E, c: E| #[trigger] r(a, b) && #[trigger] r(b, c) ==> r(a, c),  // ◀ W1
            forall|i: int, j: int| 0 <= i < j < k ==> r(v[i], v[j]),  // ◀ W1
    {
        if !ask2(&f, v[k - 1], v[k]) {
            return false;
        }
    }
    true
}

// W2 · R6 in a loop: reverse w in place. invariant: the length (the sets keep it, but the loop
// forgets it) and the multiset so far, against old(w), which is w at the start of the function.
// In the body: swap with two sets and switch on the multiset group (R6).
fn w2_reverse(w: &mut Vec<u8>)
    ensures
        final(w)@.to_multiset() == old(w)@.to_multiset(),
{
    let n = w.len();
    for i in 0..n / 2
        invariant
            w.len() == n,  // ◀ W2
            w@.to_multiset() == old(w)@.to_multiset(),  // ◀ W2
    {
        let a = w[i];
        let b = w[n - 1 - i];
        w.set(i, b);
        w.set(n - 1 - i, a);
        proof {
            broadcast use vstd::seq_lib::group_to_multiset_ensures;  // ◀ W2
        }
    }
}

} // verus!
