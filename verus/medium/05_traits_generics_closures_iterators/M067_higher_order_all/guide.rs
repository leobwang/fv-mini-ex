/* Guide for M067 (Higher-order all-satisfy).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M067_higher_order_all/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M067` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no "all elements" test, no
bool-valued predicate over a Vec).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u64, Vec and v@, forall),
Vec::new/push and the invariant "every entry pushed so far is right" (M037).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// apply(f, x) calls the closure f once on x. Its contract is exactly the one a direct call
// `f(x)` has: it needs f.requires((x,)) and gives f.ensures((x,), r). Some experiments below call
// apply instead of f(x): when a toggle breaks the call's requirement, the error then reads
// "precondition not satisfied". A direct `f(x)` reports the same failure as "Call to non-static
// function fails to satisfy `callee.requires(args)`".
fn apply<F: Fn(u64) -> u64>(f: &F, x: u64) -> (r: u64)
    requires
        f.requires((x,)),
    ensures
        f.ensures((x,), r),
{
    f(x)
}

// ==== Part R ==================================================================================

// R1 · a closure parameter `f: F` with `F: Fn(u64) -> u64` changes the GOAL LIST: every call
// f(x) adds the goal f.requires((x,)), "f may be called on x". f.requires is a spec predicate on
// the argument TUPLE `(x,)` (a one-element tuple needs the comma). The verifier knows nothing
// about an unknown f, so the fact must come from this fn's own `requires`.
fn r1_call<F: Fn(u64) -> u64>(f: &F, x: u64) -> (r: u64)
    requires
        f.requires((x,)),  // ◀ R1
{
    // ? assert(f.requires((0u64,)));
    let a = apply(f, x);
    let b = apply(f, x);
    // ? assert(a == b);
    a
}

// R2 · `let r = f(x);` changes the CONTEXT: afterwards f.ensures((x,), r) is known, "r is a
// result f may return on x", and nothing more. f.ensures is a RELATION: what it says about r is
// only what the caller knows about f.ensures, here the requirement that every result is > its
// argument. (Two calls on the same x need not agree: R1's second probe.)
fn r2_ensures<F: Fn(u64) -> u64>(f: F, x: u64) -> (r: u64)
    requires
        f.requires((x,)),
        forall|y: u64, z: u64| #[trigger] f.ensures((y,), z) ==> z > y,  // ◀ R2
    ensures
        r > x,
{
    let r = f(x);
    // ? assert(f.ensures((x,), r));
    r
}

// R3 · a quantified closure requirement `forall|y: u64| #[trigger] f.requires((y,))` must be
// restated in a loop's invariant (loop isolation: the function's `requires` are not known inside
// the loop). With it, each call in the body finds f.requires((v[i],)) by instantiating the forall
// at v[i]; `#[trigger] f.requires((y,))` names the term that makes that happen.
fn r3_restate<F: Fn(u64) -> u64>(f: &F, n: u64) -> (last: u64)
    requires
        forall|y: u64| #[trigger] f.requires((y,)),
{
    let mut last: u64 = 0;
    for i in 0..n
        invariant
            forall|y: u64| #[trigger] f.requires((y,)),  // ◀ R3
    {
        last = apply(f, i);
    }
    last
}

// R4 · a closure literal with a contract, `|y: u64| -> (z: u64) requires P ensures Q { body }`,
// changes the CONTEXT where it is used: g.requires((y,)) is P (no `requires` means it holds for
// every y) and g.ensures((y,), z) gives Q. The body is checked once, against P and Q. Without an
// `ensures`, nothing is known about what g returns.
fn r4_closure(x: u64) -> (r: u64)
    requires
        x < 100,
    ensures
        r == x + 1,
{
    let g = |y: u64| -> (z: u64)
        requires y < 100,  // ◀ R4
        ensures z == y + 1,  // ◀ R4
    { y + 1 };
    // ? assert(g.requires((x,)));
    // ? assert(g.requires((200u64,)));
    apply(&g, x)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: map a closure over a Vec, w[k] = f(v[k]). The invariant restates f's
// requirement (R3) and says "every entry pushed so far is a result f may return on its input"
// (R2); the call in the body needs f.requires((v[i],)) (R1).
fn w1_map<F: Fn(u64) -> u64>(v: &Vec<u64>, f: &F) -> (w: Vec<u64>)
    requires
        forall|y: u64| #[trigger] f.requires((y,)),
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> f.ensures((v[k],), w[k]),
{
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|y: u64| #[trigger] f.requires((y,)),  // ◀ W1
            w.len() == i,
            forall|k: int| 0 <= k < i ==> f.ensures((v[k],), #[trigger] w[k]),  // ◀ W1
    {
        let r = apply(f, v[i]);
        w.push(r);
    }
    w
}

// W2 · R4 on W1: halve every entry by passing w1_map a closure. It has no `requires`, so
// w1_map's "every y" requirement holds; its `ensures` turns f.ensures((v[k],), w[k]) into
// w[k] == v[k] / 2.
fn w2_halves(v: &Vec<u64>) -> (w: Vec<u64>)
    ensures
        w.len() == v.len(),
        forall|k: int| 0 <= k < v.len() ==> w[k] == v[k] / 2,
{
    let half = |y: u64| -> (z: u64)
        ensures z == y / 2,  // ◀ W2
    { y / 2 };
    // ? let bad = w1_map(v, &|y: u64| -> (z: u64) requires y < 100 ensures z == y / 2 { y / 2 });
    w1_map(v, &half)
}

} // verus!
