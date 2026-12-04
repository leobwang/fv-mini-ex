/* Guide for M070 (Binary search with a comparator closure).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M070_binary_search_by_key/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M070` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Order, no search window).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, spec fn), M042
(binary search on a sorted Vec), E091 (a closure literal with requires/ensures, f.requires,
f.ensures) and E092 (match on an Ordering).
*/
use vstd::prelude::*;
use core::cmp::Ordering;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// cmp3(m, n): how the number m compares with the number n, as an Ordering.
// A Parcel has a weight kg and a destination code dest. The generic entries take a closure f
// over &E and two ghost values: w, a spec function E -> int (a weight), and goal, an int.
spec fn cmp3(m: int, n: int) -> Ordering {
    if m == n {
        Ordering::Equal
    } else if m < n {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

struct Parcel {
    kg: u32,
    dest: u8,
}

// ask(f, x) calls f once on x. Its contract is the one a direct call `f(x)` has: it needs
// f.requires((x,)) and gives f.ensures((x,), c). The entries call ask(&f, x) instead of f(x): when a
// toggle breaks the call's requirement, the error then reads "precondition not satisfied". A direct
// `f(x)` reports the same failure as "Call to non-static function fails to satisfy
// `callee.requires(args)`".
fn ask<E, F: Fn(&E) -> Ordering>(f: &F, x: &E) -> (c: Ordering)
    requires
        f.requires((x,)),
    ensures
        f.ensures((x,), c),
{
    f(x)
}

// ==== Part R ==================================================================================

// R1 · a call `f(&v[k])` of a closure `F: Fn(&E) -> Ordering` changes the GOAL, then the
// CONTEXT: first f.requires((&v[k],)) must be known ("f may be called on &v[k]"), afterwards
// f.ensures((&v[k],), c) is. A requires about every element, with `#[trigger] f.requires(…)`,
// gives the first at each element the code reads, and at nothing else.
fn r1_ask_last<E, F: Fn(&E) -> Ordering>(v: &Vec<E>, f: F) -> (c: Ordering)
    requires
        v.len() > 0,
        forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),  // ◀ R1
    ensures
        f.ensures((&v[v.len() - 1],), c),
{
    // ? assert(f.requires((&v[0],)));
    // ? assert(forall|y: &E| f.requires((y,)));
    ask(&f, &v[v.len() - 1])
}

// R2 · a Ghost spec function and a TIE change the CONTEXT. `Ghost(w): Ghost<spec_fn(E) -> int>`
// is a parameter that exists only for the proof. The requires "every answer o that f may give on
// &y is cmp3(w(*y), goal)" turns the closure's answer into a fact about w: after `let c = ask(&f, x);`
// the verifier knows f.ensures((x,), c), and through the tie, c == cmp3(w(*x), goal).
fn r2_tie<E, F: Fn(&E) -> Ordering>(
    x: &E,
    f: F,
    Ghost(w): Ghost<spec_fn(E) -> int>,
    Ghost(goal): Ghost<int>,
) -> (c: Ordering)
    requires
        f.requires((x,)),
        forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),  // ◀ R2
    ensures
        c == cmp3(w(*x), goal),
{
    let c = ask(&f, x);
    // ? assert(f.ensures((x,), c));
    c
}

// R3 · `match ask(&f, x) { Ordering::Greater => …, _ => … }` changes the CONTEXT in each arm: the
// arm knows its variant, and the `_` arm knows that every earlier arm did not match. With the
// tie, that is a fact about w(*x). An exec `==` on Ordering gives nothing (E092).
fn r3_heavier<E, F: Fn(&E) -> Ordering>(
    x: &E,
    f: F,
    Ghost(w): Ghost<spec_fn(E) -> int>,
    Ghost(goal): Ghost<int>,
) -> (b: bool)
    requires
        f.requires((x,)),
        forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),
    ensures
        b == (w(*x) > goal),
{
    // ? if ask(&f, x) == Ordering::Greater { return true; }
    match ask(&f, x) {
        Ordering::Greater => true,  // ◀ R3
        _ => {
            // ? assert(w(*x) <= goal);
            false
        },
    }
}

// R4 · loop isolation hides the closure facts too: inside a loop the function's requires are
// not known, so f.requires on the elements and the tie are restated in the invariant, each with
// its #[trigger]. Without them the loop body may not call f, or learns nothing from its answer.
fn r4_none_heavier<E, F: Fn(&E) -> Ordering>(
    v: &Vec<E>,
    f: F,
    Ghost(w): Ghost<spec_fn(E) -> int>,
    Ghost(goal): Ghost<int>,
) -> (b: bool)
    requires
        forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),
        forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),
    ensures
        b ==> forall|k: int| 0 <= k < v.len() ==> w(v[k]) <= goal,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),  // ◀ R4
            forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),  // ◀ R4
            forall|k: int| 0 <= k < i ==> w(v[k]) <= goal,
    {
        match ask(&f, &v[i]) {
            Ordering::Greater => {
                return false;
            },
            _ => {},
        }
    }
    true
}

// R5 · a closure literal over a reference, `|q: &Parcel| -> (c: Ordering) ensures … { … }`,
// changes the CONTEXT where it is passed: q.kg reads the field through the reference, and its
// ensures gives `forall|y, o| by_kg.ensures((y,), o) ==> o == cmp3(y.kg as int, 20)`, which is
// the tie a generic fn asks for. It needs no requires: its body cannot fail.
fn r5_is_heavy(p: &Parcel) -> (b: bool)
    ensures
        b == (p.kg > 20),
{
    let by_kg = |q: &Parcel| -> (c: Ordering)
        ensures c == cmp3(q.kg as int, 20),  // ◀ R5
        {
            if q.kg == 20 {
                Ordering::Equal
            } else if q.kg < 20 {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        };
    // ? assert(forall|y: &Parcel, o: Ordering| by_kg.ensures((y,), o) ==> o == cmp3(y.kg as int, 20));
    r3_heavier(p, by_kg, Ghost(|q: Parcel| q.kg as int), Ghost(20))
}

// R6 · `Ghost(|q: Parcel| q.kg as int)` passes a SPEC closure as the ghost key: a spec_fn value,
// written in place. The verifier applies it by itself, so the callee's w(*y) becomes y.kg as int
// in the requires it must prove and in the ensures it gets back. A key that does not match the
// closure's ensures breaks the tie.
fn r6_light(p: &Parcel) -> (b: bool)
    ensures
        b == (p.kg <= 20),
{
    let by_kg = |q: &Parcel| -> (c: Ordering)
        ensures c == cmp3(q.kg as int, 20),
        {
            if q.kg == 20 {
                Ordering::Equal
            } else if q.kg < 20 {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        };
    // ? assert((|q: Parcel| q.kg as int)(*p) == p.kg);
    // ? let bad = r3_heavier(p, by_kg, Ghost(|q: Parcel| q.dest as int), Ghost(20));
    !r3_heavier(p, by_kg, Ghost(|q: Parcel| q.kg as int), Ghost(20))
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: the first position whose weight is not below goal, by a linear scan.
//   invariant: f.requires on the elements and the tie, restated (R4), and a LEFT REGION: every
//   position before i has weight below goal. In the body: ask f (R1) and match (R3): Less goes
//   on, anything else returns i.
fn w1_first_not_below<E, F: Fn(&E) -> Ordering>(
    v: &Vec<E>,
    f: F,
    Ghost(w): Ghost<spec_fn(E) -> int>,
    Ghost(goal): Ghost<int>,
) -> (p: usize)
    requires
        forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),
        forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),
    ensures
        p <= v.len(),
        forall|k: int| 0 <= k < p ==> w(v[k]) < goal,
        p < v.len() ==> w(v[p as int]) >= goal,
{
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> #[trigger] f.requires((&v[k],)),
            forall|y: &E, o: Ordering| #[trigger] f.ensures((y,), o) ==> o == cmp3(w(*y), goal),  // ◀ W1
            forall|k: int| 0 <= k < i ==> w(v[k]) < goal,  // ◀ W1
    {
        match ask(&f, &v[i]) {
            Ordering::Less => {},
            _ => {
                return i;
            },
        }
    }
    v.len()
}

// W2 · R5 + R6: a client of W1. The first parcel of at least 20 kg: a closure literal whose
// ensures is the tie (R5), and the key |q: Parcel| q.kg as int as a Ghost spec closure (R6).
fn w2_first_heavy(ps: &Vec<Parcel>) -> (p: usize)
    ensures
        p <= ps.len(),
        forall|k: int| 0 <= k < p ==> ps[k].kg < 20,
{
    let by_kg = |q: &Parcel| -> (c: Ordering)
        ensures c == cmp3(q.kg as int, 20),  // ◀ W2
        {
            if q.kg == 20 {
                Ordering::Equal
            } else if q.kg < 20 {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        };
    w1_first_not_below(ps, by_kg, Ghost(|q: Parcel| q.kg as int), Ghost(20))
}

} // verus!
