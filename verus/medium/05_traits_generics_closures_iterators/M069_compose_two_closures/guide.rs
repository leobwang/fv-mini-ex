/* Guide for M069 (Compose a fee and a tax closure).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M069_compose_two_closures/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M069` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no fee, no tax, no u64 prices).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, u32, Vec and v@, Vec::push,
proof fn), and E091: a closure literal with requires/ensures, f.requires((x,)), f.ensures((x,), r).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// run(f, a) calls the closure f once on a, for quantities in lots (u32). Its contract is exactly
// the one a direct call `f(a)` has: it needs f.requires((a,)) and gives f.ensures((a,), b). The
// entries call run(&f, a) instead of f(a): when a toggle breaks the call's requirement, the error
// then reads "precondition not satisfied". A direct `f(a)` reports the same failure as "Call to
// non-static function fails to satisfy `callee.requires(args)`".
fn run<F: Fn(u32) -> u32>(f: &F, a: u32) -> (b: u32)
    requires
        f.requires((a,)),
    ensures
        f.ensures((a,), b),
{
    f(a)
}

// ==== Part R ==================================================================================

// R1 · a fn that RETURNS a closure, `-> (h: impl Fn(u32) -> u32)`, changes the CONTEXT of its
// callers: `impl Fn` hides the closure's type, so a caller knows h.requires and h.ensures only
// through the fn's own `ensures` (here: callable on a <= 1000, though the closure itself accepts
// a <= 2000). Inside, the returned closure literal's `requires`/`ensures` are what proves those
// `ensures`: without the closure's `ensures`, nothing is known about its result. `move` moves the
// captured k into the closure (a u16 is copied), so the closure owns it and outlives r1_offset.
fn r1_offset(k: u16) -> (h: impl Fn(u32) -> u32)
    ensures
        forall|a: u32| a <= 1000 ==> #[trigger] h.requires((a,)),
        forall|a: u32, b: u32| #[trigger] h.ensures((a,), b) ==> b == a + k,
{
    move |a: u32| -> (b: u32)
        requires a <= 2000,
        ensures b == a + k,  // ◀ R1
    {
        a + k as u32
    }
}

fn r1_use() -> (b: u32)
    ensures
        b == 12,
{
    let h = r1_offset(7);
    // ? assert(h.requires((1500u32,)));
    // ? assert(forall|b: u32| h.ensures((5u32,), b) ==> b == 12);
    run(&h, 5)
}

// R2 · a closure that CALLS a captured closure f changes the GOAL LIST of its own body: the call
// needs f.requires((a,)). r2_clamp has no `requires` about f, so nothing outside the closure gives
// it: the closure asks for it in its own `requires`, `requires f.requires((a,))`. That clause is
// h.requires((a,)), so the fn's `ensures` promise h.requires only where f.requires holds.
fn r2_clamp<F: Fn(u32) -> u32>(f: F) -> (h: impl Fn(u32) -> u32)
    ensures
        forall|a: u32| f.requires((a,)) ==> #[trigger] h.requires((a,)),
        forall|a: u32, c: u32| #[trigger] h.ensures((a,), c) ==> c <= 1000,
{
    move |a: u32| -> (c: u32)
        requires f.requires((a,)),  // ◀ R2
        ensures c <= 1000,
    {
        let b = run(&f, a);
        if b > 1000 {
            1000
        } else {
            b
        }
    }
}

// R3 · a requirement on a closure's RESULT, `forall|b: u32| f.ensures((a,), b) ==> f.requires((b,))`,
// changes the GOAL LIST: it is what makes a second call on the first call's result possible. The
// first call's result b is unknown except for f.ensures((a,), b), so "f accepts b" must hold for
// every b that f may return on a: a forall over results, not a fact about one value.
fn r3_twice<F: Fn(u32) -> u32>(f: &F, a: u32) -> (c: u32)
    requires
        f.requires((a,)),
        forall|b: u32| f.ensures((a,), b) ==> f.requires((b,)),  // ◀ R3
    ensures
        exists|b: u32| f.ensures((a,), b) && f.ensures((b,), c),
{
    let b = run(f, a);
    // ? assert(f.requires((b,)));
    run(f, b)
}

// R4 · an `exists` about an intermediate result changes the CONTEXT where it is known: the
// verifier names the witness by itself (no `choose` needed), so the facts about f's results
// apply to it. Here "c came from a through some b" and "every result of f is twice its argument"
// give c == 4 * a. As a GOAL (r3_twice's `ensures`), the witness b is a variable already in the
// context, so that `exists` is proved by itself too.
proof fn r4_through<F: Fn(u32) -> u32>(f: F, a: u32, c: u32)
    requires
        exists|b: u32| f.ensures((a,), b) && f.ensures((b,), c),
        forall|x: u32, y: u32| #[trigger] f.ensures((x,), y) ==> y == 2 * x,  // ◀ R4
    ensures
        c == 4 * a,
{
}

// R5 · loop isolation applies to a fn's `requires` about a closure PARAMETER: f is any closure,
// so `f.requires((v[k],))` is known only from the `requires`, and the loop forgets it unless the
// invariant restates it.
fn r5_each<F: Fn(u32) -> u32>(f: &F, v: &Vec<u32>) -> (last: u32)
    requires
        forall|k: int| 0 <= k < v.len() ==> f.requires((v[k],)),
{
    let mut last: u32 = 0;
    for i in 0..v.len()
        invariant
            forall|k: int| 0 <= k < v.len() ==> f.requires((v[k],)),  // ◀ R5
    {
        last = run(f, v[i]);
    }
    last
}

// R6 · what an opaque closure RETURNED is forgotten in the loop as well, and the only fact a call
// leaves about its result b is f.ensures((a,), b). The invariant that keeps the results pushed so
// far is written with f.ensures, one per entry. Here the table w holds f's result on each index.
fn r6_table<F: Fn(u32) -> u32>(f: &F, n: u32) -> (w: Vec<u32>)
    requires
        forall|a: u32| a < n ==> #[trigger] f.requires((a,)),
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> f.ensures((k as u32,), #[trigger] w[k]),
{
    let mut w: Vec<u32> = Vec::new();
    for i in 0..n
        invariant
            forall|a: u32| a < n ==> #[trigger] f.requires((a,)),
            w.len() == i,
            forall|k: int| 0 <= k < i ==> f.ensures((k as u32,), #[trigger] w[k]),  // ◀ R6
    {
        let b = run(f, i);
        // ? assert(f.ensures((i,), b));
        // ? assert(b == i);
        w.push(b);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: a fn that returns a closure running a captured f and then adding k.
// The closure's `requires` lets it call f (R2) and keeps every result of f plus k in range, a
// forall over f's results (R3); its `ensures` names the intermediate result with an `exists`
// (R4), whose witness is the b of the body. Those two clauses are the fn's two `ensures` for a
// single a (R1).
fn w1_then_add<F: Fn(u32) -> u32>(f: F, k: u32) -> (h: impl Fn(u32) -> u32)
    ensures
        forall|a: u32|
            f.requires((a,)) && (forall|b: u32| f.ensures((a,), b) ==> b + k <= 0xffff_ffff)
                ==> #[trigger] h.requires((a,)),
        forall|a: u32, c: u32|
            #[trigger] h.ensures((a,), c) ==> exists|b: u32| f.ensures((a,), b) && c == b + k,
{
    move |a: u32| -> (c: u32)
        requires
            f.requires((a,)),  // ◀ W1
            forall|b: u32| f.ensures((a,), b) ==> b + k <= 0xffff_ffff,  // ◀ W1
        ensures exists|b: u32| f.ensures((a,), b) && c == b + k,  // ◀ W1
    {
        let b = run(&f, a);
        b + k
    }
}

// W2 · R1 + R3 + R4 at a call site: a table of 2 * a + 7 for a < n. Build dbl, a closure literal
// with a contract, then h = w1_then_add(dbl, 7), and pass &h to r6_table. At the call the
// verifier proves r6_table's `requires` by itself from w1_then_add's first `ensures` and dbl's
// contract: dbl accepts every a < n, and every result of dbl plus 7 stays in range (R3). After it,
// each f.ensures fact is h.ensures, and w1_then_add's `exists` is eliminated with dbl's
// `ensures` (R4).
fn w2_double_plus_table(n: u32) -> (w: Vec<u32>)
    requires
        n <= 1000,  // ◀ W2
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> w[k] == 2 * k + 7,
{
    let dbl = |a: u32| -> (b: u32)
        requires a <= 1000,
        ensures b == 2 * a,  // ◀ W2
    {
        2 * a
    };
    let h = w1_then_add(dbl, 7);
    // ? assert(forall|a: u32, c: u32| a <= 1000 && h.ensures((a,), c) ==> c == 2 * a + 7);
    r6_table(&h, n)
}

} // verus!
