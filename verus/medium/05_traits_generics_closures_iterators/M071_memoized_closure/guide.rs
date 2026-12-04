/* Guide for M071 (Memoize a closure).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M071_memoized_closure/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Memo, no cache of Options).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn,
&mut parameters with old/final), and E091: a closure literal with requires/ensures, f.requires,
f.ensures.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Tab<G> keeps a closure g from u32 to u32 (quantities in lots) and the results it gave on
// 0, 1, 2, …: outs[k] is a result of g on k. total() says g may be called on every u32; ok()
// adds that every stored outs[k] is a result g may return on k. The methods r1_…, r2_…, r3_…,
// r4_… and w1_… and the free fns r5_…, r6_…, r7_… are entries of Part R and Part W.
struct Tab<G: Fn(u32) -> u32> {
    g: G,
    outs: Vec<u32>,
}

impl<G: Fn(u32) -> u32> Tab<G> {
    spec fn total(&self) -> bool {
        forall|x: u32| self.g.requires((x,))
    }

    spec fn ok(&self) -> bool {
        &&& self.total()
        &&& forall|k: int| 0 <= k < self.outs.len() ==> self.g.ensures((k as u32,), self.outs[k])
    }

    // ==== Part R ==============================================================================

    // R1 · a struct literal with a closure field, `Tab { g, outs: … }`, changes the CONTEXT: the
    // new value's field is g itself (t.g == g), so every fact known about g (here the requires,
    // "g may be called on every u32") is a fact about t.g, and total() holds. Nothing about g is
    // lost by moving it into the struct. With no stored results, the second half of ok() holds
    // by itself.
    fn r1_start(g: G) -> (t: Self)
        requires
            forall|x: u32| g.requires((x,)),  // ◀ R1
        ensures
            t.ok(),
            t.g == g,
            t.outs.len() == 0,
    {
        let t = Tab { g, outs: Vec::new() };
        // ? assert(t.g == g);
        // ? assert(t.total());
        t
    }

    // R2 · a call of a stored closure, `(self.g)(x)`, changes the GOAL LIST, then the CONTEXT,
    // like any closure call: the goal self.g.requires((x,)) (total() gives it), then
    // self.g.ensures((x,), y) is known. The parentheses matter: `self.g(x)` would look for a
    // METHOD named g. The call says y is A result g may return on x, not THE result: a second
    // value z with self.g.ensures((x,), z) need not equal y.
    fn r2_call(&self, x: u32) -> (y: u32)
        requires
            self.total(),
        ensures
            self.g.ensures((x,), y),
    {
        // ? assert(self.g.requires((x,)));
        let y = (self.g)(x);
        // ? assert(forall|z: u32| self.g.ensures((x,), z) ==> z == y);
        y
    }

    // R3 · a predicate that quantifies over stored results, ok(), changes the CONTEXT where it is
    // required: reading outs[k] gives a value of which g.ensures((k as u32,), …) is known, by
    // instantiating ok()'s forall at k. A stored number carries no fact by itself: without ok()
    // it is just some u32.
    fn r3_read(&self, k: usize) -> (y: u32)
        requires
            self.ok(),  // ◀ R3
            k < self.outs.len(),
        ensures
            self.g.ensures((k as u32,), y),
    {
        self.outs[k]
    }

    // R4 · a `&mut self` method that calls the stored closure and stores its result changes the
    // GOAL LIST: final(self).ok() and final(self).g == old(self).g are goals at the return. Both
    // come by themselves: the push does not touch g, the new entry is a result of g by the call's
    // ensures, and the old entries keep the fact ok() gave them at entry. What the push changes
    // (outs) must still be stated: a caller knows only the ensures.
    fn r4_append(&mut self) -> (y: u32)
        requires
            old(self).ok(),
            old(self).outs.len() < 0xffff_ffff,
        ensures
            final(self).ok(),
            final(self).g == old(self).g,
            final(self).outs@ == old(self).outs@.push(y),
            old(self).g.ensures((old(self).outs.len() as u32,), y),
    {
        let k = self.outs.len() as u32;
        let y = (self.g)(k);
        self.outs.push(y);  // ◀ R4
        // ? assert(self.ok());
        y
    }
}

// R5 · `ensures o matches Some(v) ==> r == v` changes the GOAL LIST per branch: on a Some(v) it is
// the goal r == v, and on a None it holds by itself, so that branch may return anything. (`is`
// tests the variant; `matches` also names the payload for the rest of the clause.)
fn r5_or_zero(o: Option<u32>) -> (r: u32)
    ensures
        o matches Some(v) ==> r == v,
{
    match o {
        Some(v) => {
            // ? return 5;
            v
        },
        None => {
            // ? return 7;
            0
        },
    }
}

// R6 · a loop over a `&mut` parameter that calls a `&mut self` method changes the CONTEXT: inside
// the loop and at the return, only the invariant describes t, and the function's requires is not
// known in the loop either. So the invariant restates the room bound and carries ok() and the
// length, which r4_append's requires and ensures talk about, and t.g == old(t).g: r4_append's
// ensures speak of the current t.g, and that line makes them facts about the caller's closure.
fn r6_fill<G: Fn(u32) -> u32>(t: &mut Tab<G>, n: u32) -> (w: Vec<u32>)
    requires
        t.ok(),
        t.outs.len() + n < 0xffff_ffff,
    ensures
        w.len() == n,
        forall|j: int| 0 <= j < n ==> old(t).g.ensures(((old(t).outs.len() + j) as u32,), w[j]),
{
    let mut w: Vec<u32> = Vec::new();
    for k in 0..n
        invariant
            old(t).outs.len() + n < 0xffff_ffff,
            t.ok(),  // ◀ R6
            t.g == old(t).g,  // ◀ R6
            t.outs.len() == old(t).outs.len() + k,  // ◀ R6
            w.len() == k,
            forall|j: int| 0 <= j < k ==> old(t).g.ensures(((old(t).outs.len() + j) as u32,), w[j]),
    {
        let y = t.r4_append();
        w.push(y);
    }
    w
}

// R7 · an invariant that ties each output to a stored entry changes the GOAL LIST: an ensures
// that the outputs ARE stored values. The tie is kept by itself as long as the method's ensures
// say exactly what happens to the old entries (here: push leaves them alone, the probe), and the
// new entry is the value just returned. A tied output carries every fact about stored entries.
fn r7_fill_tied<G: Fn(u32) -> u32>(t: &mut Tab<G>, n: u32) -> (w: Vec<u32>)
    requires
        t.ok(),
        t.outs.len() + n < 0xffff_ffff,
    ensures
        w.len() == n,
        final(t).outs.len() == old(t).outs.len() + n,
        forall|j: int| 0 <= j < n ==> final(t).outs[old(t).outs.len() + j] == w[j],
{
    let mut w: Vec<u32> = Vec::new();
    for k in 0..n
        invariant
            old(t).outs.len() + n < 0xffff_ffff,
            t.ok(),
            t.outs.len() == old(t).outs.len() + k,
            w.len() == k,
            forall|j: int| 0 <= j < k ==> t.outs[old(t).outs.len() + j] == w[j],  // ◀ R7
    {
        let y = t.r4_append();
        // ? assert(forall|j: int| 0 <= j < k ==> t.outs[old(t).outs.len() + j] == w[j]);
        // ? assert(t.outs[old(t).outs.len() + k] == y);
        w.push(y);
    }
    w
}

// ==== Part W ==================================================================================

impl<G: Fn(u32) -> u32> Tab<G> {
    // W1 · R2 + R3 + R4: the value at position k, read if stored, computed and appended if k is
    // the next position. One branch reads (ok() says what the value is, R3); the other calls g
    // through R4 (the call needs total(), R2), and either way ok() and g are kept.
    fn w1_value(&mut self, k: usize) -> (y: u32)
        requires
            old(self).ok(),
            k <= old(self).outs.len(),
            old(self).outs.len() < 0xffff_ffff,
        ensures
            final(self).ok(),
            final(self).g == old(self).g,
            old(self).g.ensures((k as u32,), y),
            k < old(self).outs.len() ==> y == old(self).outs[k as int],
    {
        if k < self.outs.len() {
            // ? assert(self.g.ensures((k as u32,), self.outs[k as int]));
            self.outs[k]
        } else {
            // ? assert(k == self.outs.len());
            self.r4_append()
        }
    }
}

} // verus!
