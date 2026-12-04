/* Guide for M068 (Fold with a caller-supplied invariant).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M068_fold_with_a_caller_invariant/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M068` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no fold over a Vec, no maxs).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, Vec and v@, forall,
proof fn), sequence extensionality and the drop_last step (M037), and closures with a contract,
f.requires / f.ensures on one argument (E091, M067).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// evens(s) = how many elements of s are even. Like most recursive spec fns on sequences it peels
// off the LAST element: evens(s) is defined from evens(s.drop_last()).
spec fn evens(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { evens(s.drop_last()) + if s.last() % 2 == 0 { 1nat } else { 0nat } }
}

// ==== Part R ==================================================================================

// R1 · a ghost predicate parameter `Ghost(p): Ghost<spec_fn(int) -> bool>` changes the CONTEXT
// on both sides. Inside the function p is an unknown predicate: the only facts about it are the
// ones in its requires. At a call the caller passes a spec closure, `Ghost(big)` with
// `let ghost big = |z: int| z > 2;`: the callee's requires and ensures are then read with
// p := big, and big(e) unfolds to e > 2 by itself.
fn r1_next(x: u32, Ghost(p): Ghost<spec_fn(int) -> bool>) -> (y: u32)
    requires
        x < 100,
        p(x as int),  // ◀ R1
    ensures
        p(y - 1),
{
    // ? assert(x > 3);
    x + 1
}

fn r1_client() -> (y: u32)
    ensures
        y > 3,
{
    let ghost big = |z: int| z > 2;
    // ? assert(big(5));
    // ? let bad = r1_next(2, Ghost(big));
    r1_next(5, Ghost(big))
}

// R2 · a two-argument closure, `F: Fn(u32, u32) -> u32`, changes the GOAL LIST at a call g(a, b):
// the goal is g.requires((a, b)), on the argument PAIR, and afterwards g.ensures((a, b), c) is
// known. call2 below has exactly that contract. R3, R4 and W1 call g through call2, so that
// a missing g.requires reads "precondition not satisfied"; a direct call g(a, b) reports the same
// failure as "Call to non-static function fails to satisfy `callee.requires(args)`".
fn call2<F: Fn(u32, u32) -> u32>(g: &F, a: u32, b: u32) -> (c: u32)
    requires
        g.requires((a, b)),
    ensures
        g.ensures((a, b), c),
{
    // ? assert(g.requires((b, a)));
    g(a, b)
}

fn r2_client() -> (s: u32)
    ensures
        s == 7,
{
    let add = |a: u32, b: u32| -> (c: u32)
        requires a <= 10 && b <= 10,
        ensures c == a + b,  // ◀ R2
        { a + b };
    // ? let bad = call2(&add, 30, 4);
    call2(&add, 3, 4)
}

// R3 · quantified closure obligations in `requires` change the CONTEXT: a forall whose
// #[trigger] is g.requires((a, k)) gives that fact at every call call2(g, x, k) whose other
// conditions are known, and a forall whose #[trigger] is g.ensures((a, k), c) turns the fact a
// call leaves behind into p(k + 1, c). Here p is indexed by the step k: "x is right after k
// steps". The caller states the two obligations once, for every step and every value.
fn r3_two_steps<F: Fn(u32, u32) -> u32>(g: &F, x: u32, Ghost(p): Ghost<spec_fn(int, u32) -> bool>) -> (z: u32)
    requires
        p(0, x),
        forall|k: u32, a: u32| k < 2 && p(k as int, a) ==> #[trigger] g.requires((a, k)),  // ◀ R3
        forall|k: u32, a: u32, c: u32| k < 2 && p(k as int, a) && #[trigger] g.ensures((a, k), c) ==> p(k + 1, c),  // ◀ R3
    ensures
        p(2, z),
{
    let y = call2(g, x, 0);
    // ? assert(p(1, y));
    // ? assert(g.requires((y, 5)));
    call2(g, y, 1)
}

// R4 · a loop that calls g changes the GOAL LIST as any loop does, and loop isolation hides the
// requires inside it. So the invariant restates the closure obligations as they are, and carries
// the caller's predicate for the current value, p(x). One pass then reads: R3's first forall
// gives the call's requires, its second turns the call's ensures into p of the new x.
fn r4_repeat<F: Fn(u32, u32) -> u32>(g: &F, n: u32, x0: u32, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (x: u32)
    requires
        p(x0),
        forall|a: u32, k: u32| p(a) ==> #[trigger] g.requires((a, k)),
        forall|a: u32, k: u32, c: u32| p(a) && #[trigger] g.ensures((a, k), c) ==> p(c),
    ensures
        p(x),
{
    let mut x = x0;
    for k in 0..n
        invariant
            p(x),  // ◀ R4
            forall|a: u32, k: u32| p(a) ==> #[trigger] g.requires((a, k)),  // ◀ R4
            forall|a: u32, k: u32, c: u32| p(a) && #[trigger] g.ensures((a, k), c) ==> p(c),  // ◀ R4
    {
        x = call2(g, x, k);
    }
    x
}

// R5 · `assert forall|k| A(k) implies B(k) by { … }` changes the CONTEXT: it proves B(k) for an
// arbitrary k with A(k) known inside the block, then `forall|k| A(k) ==> B(k)` is known. A
// quantified obligation (a forall in a callee's requires) is proved this way when each instance
// needs a step of its own, such as the drop_last step that unfolds evens one element.
proof fn r5_every_prefix(s: Seq<u32>)
    ensures
        forall|k: int| 0 <= k < s.len() ==> #[trigger] evens(s.subrange(0, k + 1)) <= evens(s.subrange(0, k)) + 1,
{
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] evens(s.subrange(0, k + 1)) <= evens(s.subrange(0, k)) + 1 by {
        // ? assert(k < s.len());
        assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R5
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R5: count the even elements of a two-element Vec with r3_two_steps.
//   1. bind a closure `step` with let: it adds 1 to a when s[k] is even (R2);
//   2. bind the caller's predicate with let ghost: a counts the evens of the first k elements,
//      and a <= k, which `step`'s requires needs against overflow (R1);
//   3. prove r3_two_steps's step obligation for them with assert forall (R5), unfolding evens
//      one element inside; the other two requires come by themselves;
//   4. call, then turn the prefix of length 2 into s@ with =~=.
fn w1_evens_of_two(s: &Vec<u32>) -> (n: u32)
    requires
        s.len() == 2,
    ensures
        n == evens(s@),
{
    let step = |a: u32, k: u32| -> (c: u32)
        requires k < s.len() && a <= k,
        ensures c == a + if s@[k as int] % 2 == 0 { 1int } else { 0int },
        { if s[k as usize] % 2 == 0 { a + 1 } else { a } };
    let ghost p = |k: int, a: u32| a == evens(s@.subrange(0, k)) && a <= k;
    assert forall|k: u32, a: u32, c: u32| k < 2 && p(k as int, a) && #[trigger] step.ensures((a, k), c) implies p(k + 1, c) by {
        assert(s@.subrange(0, k + 1).drop_last() =~= s@.subrange(0, k as int));  // ◀ W1
    }
    let n = r3_two_steps(&step, 0, Ghost(p));
    assert(s@.subrange(0, 2) =~= s@);  // ◀ W1
    n
}

} // verus!
