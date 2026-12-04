// M069 | Compose a fee and a tax closure | 15-20 min | returning impl Fn, move closure capturing closures, nested-forall closure requires, exists in ensures, loop over an opaque closure
// GOAL
//   compose(f, g) returns a closure h that runs f, then g on f's result. Its contract speaks of
//   a closure c only through c.requires((x,)), "c may be called on x", and c.ensures((x,), r),
//   "r is a result c may return on x"; (x,) is the one-element argument tuple. It promises: h
//   may be called on x when f may be, and g may be called on every result of f on x; and every
//   result z of h on x is a result of g on some result y of f on x. Write h, a closure literal
//   with its own contract.
//   apply_all(h, xs) calls h on each element of xs, in order, and returns the results: out[i] is
//   a result of h on xs[i]. h is any closure (H is a type parameter), so the loop knows only
//   apply_all's `requires` about it.
//   fee_then_tax: prices are integer cents, each at most 1_000_000, and out[i] is prices[i] plus
//   a 50-cent fee, then plus 10% tax on that, rounded down (`/` on integers rounds down). Write
//   two closures fee and tax, then return apply_all(&compose(fee, tax), prices). A plain loop
//   computing (p + 50) + (p + 50) / 10 also passes fee_then_tax, and teaches nothing.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · compose
  1. The body is one closure literal, returned as h: move |x: u64| -> (z: u64) requires …
     ensures … { … }. `move` puts f and g inside the closure, which outlives compose.          R1
  2. Its `requires`, two clauses. f may be called on x, for the call f(x). And g may be called
     on every result of f on x, a forall over y, for the call g(y), whose y is f's result. That
     is the condition in compose's first `ensures`, so that clause holds by itself.         R2, R3
  3. Its `ensures`: the `exists` of compose's second `ensures`, with z for h's result.     R1, R4
  4. Body: let y = f(x); then g(y). The two calls leave f.ensures((x,), y) and
     g.ensures((y,), z) known, and y is the witness the `exists` needs: no assert.             R4
  Checkpoints. Without the f.requires clause: "Call to non-static function fails to satisfy
  `callee.requires(args)`" at f(x). Without the forall clause: the same at g(y). Without the
  `ensures` (both lines): "postcondition not satisfied" on compose's second `ensures`, with
  `✘ (exists |y| ClosureEns(old(f), (x), y) && ClosureEns(old(g), (y), z))` in the tree (the
  `ClosureReq(h, (x)) ✘` line on the first `ensures` comes with it; read the line after it).
  Without `move`: rustc error E0310, "the parameter type `F` may not live long enough".
*/
// BEGIN SPEC
fn compose<F: Fn(u64) -> u64, G: Fn(u64) -> u64>(f: F, g: G) -> (h: impl Fn(u64) -> u64)
    ensures
        forall|x: u64|
            f.requires((x,)) && (forall|y: u64| f.ensures((x,), y) ==> g.requires((y,)))
                ==> #[trigger] h.requires((x,)),
        forall|x: u64, z: u64|
            #[trigger] h.ensures((x,), z) ==> exists|y: u64| f.ensures((x,), y) && g.ensures((y,), z),
// END SPEC
{
    move |x: u64| -> (z: u64)
        requires
            f.requires((x,)),
            forall|y: u64| f.ensures((x,), y) ==> g.requires((y,)),  // WHY: g runs on f's result, unknown here
        ensures
            exists|y: u64| f.ensures((x,), y) && g.ensures((y,), z),
    {
        let y = f(x);
        g(y)
    }
}

/* SKELETON · apply_all
  1. A Vec out and one loop, for i in 0..xs.len(); body: let z = h(xs[i]); then push z. The
     call leaves h.ensures((xs[i],), z) known by itself, and nothing else about z.
  2. Invariants. The loop forgets apply_all's `requires` unless it is restated, so:
       h may be called on every element, restated from `requires`                             R5
       out.len() == i
       every entry pushed so far is a result of h on its element: a forall over k < i with
       h.ensures, the second `ensures` with xs.len() replaced by i (work out the formula)       R6
  3. Nothing else: after the loop the invariants are the `ensures`.
  Checkpoints. Without the restated `requires`: "Call to non-static function fails to satisfy
  `callee.requires(args)`" at h(xs[i]). Without the R6 invariant: "postcondition not satisfied"
  on the second `ensures`, with `ClosureEns(old(h), (old(xs).view().index(i)),
  out.view().index(i)) ✘`. Without out.len() == i: "invariant not satisfied at end of loop
  body" on the R6 invariant, and "postcondition not satisfied" on out.len() == xs.len().
*/
// BEGIN SPEC
fn apply_all<H: Fn(u64) -> u64>(h: &H, xs: &Vec<u64>) -> (out: Vec<u64>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> h.requires((xs[i],)),
    ensures
        out.len() == xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> h.ensures((xs[i],), out[i]),
// END SPEC
{
    let mut out: Vec<u64> = Vec::new();
    for i in 0..xs.len()
        invariant
            forall|k: int| 0 <= k < xs.len() ==> h.requires((xs[k],)),
            out.len() == i,
            forall|k: int| 0 <= k < i ==> h.ensures((xs[k],), out[k]),
    {
        let z = h(xs[i]);
        out.push(z);
    }
    out
}

/* SKELETON · fee_then_tax
  1. Two closure literals with contracts, |x: u64| -> (y: u64) requires … ensures … { … }.
     fee: x + 50, for x <= 1_000_000. tax: x + x / 10; its `requires` is a bound that keeps
     that body in range and that every result of fee meets (work out the number).         R1, R3
  2. let h = compose(fee, tax); then return apply_all(&h, prices).
  3. Nothing else. At the call the verifier proves apply_all's `requires` by itself, from
     compose's first `ensures` and the closures' contracts: every fee result meets tax's
     `requires` (R3). After it, each h.ensures((prices[i],), out[i]) meets compose's second
     `ensures`, and the `exists` is eliminated with fee's and tax's `ensures` (R4).            W2
  Checkpoints. With tax requiring x <= 1_000_000: "precondition not satisfied" at
  apply_all(&h, prices), pointing at its `requires` (a fee result can be 1_000_050). Without
  tax's `ensures` (the keyword and its line): "postcondition not satisfied" on the second
  `ensures`, with `✘ out.view().index(i) == old(prices).view().index(i) + 50 + …` in the tree.
*/
// BEGIN SPEC
fn fee_then_tax(prices: &Vec<u64>) -> (out: Vec<u64>)
    requires
        forall|i: int| 0 <= i < prices.len() ==> prices[i] <= 1_000_000,
    ensures
        out.len() == prices.len(),
        forall|i: int| 0 <= i < prices.len() ==> out[i] == (prices[i] + 50) + (prices[i] + 50) / 10,
// END SPEC
{
    let fee = |x: u64| -> (y: u64)
        requires
            x <= 1_000_000,
        ensures
            y == x + 50,
    {
        x + 50
    };
    let tax = |x: u64| -> (y: u64)
        requires
            x <= 1_000_050,  // WHY: every fee result must meet it, or h.requires is unknown
        ensures
            y == x + x / 10,
    {
        x + x / 10
    };
    let h = compose(fee, tax);
    apply_all(&h, prices)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. compose is one move closure whose contract is compose's two `ensures` for a single x: its
    requires is the first one's condition, its ensures the second one's `exists` (W1).
    apply_all is a loop whose invariant restates its `requires` and what h returned (R5, R6).
    fee_then_tax builds h = compose(fee, tax) and passes &h to apply_all (W2).
H2. The closure's requires: f.requires((x,)) and "g accepts every result of f on x" (R2, R3);
    its ensures: the `exists` (R4). apply_all's invariants: h.requires on every element (R5),
    out.len() == i, and h.ensures for each entry so far (R6). In the client, tax must accept
    every fee result, so its bound is 1_000_000 + 50.
H3. compose:  move |x: u64| -> (z: u64)
                  requires f.requires((x,)), forall|y: u64| f.ensures((x,), y) ==> g.requires((y,)),
                  ensures exists|y: u64| f.ensures((x,), y) && g.ensures((y,), z),
              { let y = f(x); g(y) }
    apply_all invariant:  forall|k: int| 0 <= k < i ==> h.ensures((xs[k],), out[k]),
    tax:  |x: u64| -> (y: u64) requires x <= 1_000_050, ensures y == x + x / 10, { x + x / 10 }
*/
