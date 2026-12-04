/* Guide for H032 (Iterator adapters with a ghost view).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H032_iterator_adapters_on_a_spec_trait/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H032` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Iter, no adapters).
Assumed: Verus basics (fn, requires/ensures, loops with invariants and decreases, Vec and v@,
spec fn, proof fn, Seq), and the topic so far: closures with requires/ensures (E091), a trait
with spec fns and method contracts and its impls (M061, M062), old/final of a &mut.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Gen: a generator of values of an associated type Out. todo() is what it will still
// emit, a Seq<Self::Out> read from the current state; wf() is its well-formedness. emit() hands
// out the front of todo(), or None when todo() is empty. Its ensures are written with `if`
// instead of two implications; they say the same.
trait Gen: Sized {
    type Out;

    spec fn wf(&self) -> bool;

    spec fn todo(&self) -> Seq<Self::Out>;

    fn emit(&mut self) -> (r: Option<Self::Out>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == (if old(self).todo().len() == 0 {
                None
            } else {
                Some(old(self).todo()[0])
            }),
            final(self).todo() == (if old(self).todo().len() == 0 {
                old(self).todo()
            } else {
                old(self).todo().drop_first()
            }),
    ;
}

// Repeat emits the value x, k more times.
struct Repeat {
    x: u32,
    k: usize,
}

// R1 · an impl with an ASSOCIATED TYPE changes the GOAL LIST: `type Out = u32;` fixes Out, and
// emit must prove Gen's ensures with Out = u32 and Repeat's spec fn bodies, which are known
// inside the impl (todo() is k copies of x). The impl restates no contract. The verifier sees by
// itself that k - 1 copies are the k copies' drop_first(): an `==` between sequences written in
// an ensures is checked element by element.
impl Gen for Repeat {
    type Out = u32;

    spec fn wf(&self) -> bool {
        true
    }

    spec fn todo(&self) -> Seq<u32> {
        Seq::new(self.k as nat, |i: int| self.x)
    }

    fn emit(&mut self) -> (r: Option<u32>) {
        // ? assert(self.todo().len() == self.k);
        if self.k == 0 {
            None
        } else {
            self.k = self.k - 1;  // ◀ R1
            Some(self.x)
        }
    }
}

// A rule: a closure f that answers yes or no about a byte (taken by reference), and its ghost
// value sf, a spec_fn: the same answer as a function value that specs can apply.
struct Rule<F: Fn(&u8) -> bool> {
    f: F,
    sf: Ghost<spec_fn(u8) -> bool>,
}

impl<F: Fn(&u8) -> bool> Rule<F> {
    // tied() says f can be called on every byte, and that its answer is sf's.
    spec fn tied(&self) -> bool {
        &&& forall|x: u8| #[trigger] self.f.requires((&x,))
        &&& forall|x: u8, b: bool| #[trigger] self.f.ensures((&x,), b) ==> b == (self.sf@)(x)  // ◀ R2
    }

    // ==== Part R ==============================================================================

    // R2 · a CLOSURE FIELD tied to a Ghost<spec_fn> changes the CONTEXT. A field that holds a
    // closure is called as (self.f)(&x): the call's goal is f.requires((&x,)), and afterwards
    // f.ensures((&x,), b) is known. tied() gives both: its first conjunct is the goal at every x
    // (without it the call fails with "Call to non-static function fails to satisfy
    // `callee.requires(args)`"); the second turns "f's result is b" into "b == sf(x)", a fact
    // about a function value that specs (a filter, a map) can use. (self.f(&x) is rustc error
    // E0599: f is a field, not a method.) A closure that takes its argument by value is called
    // as (self.f)(x), with goal f.requires((x,)).
    fn r2_test(&self, x: u8) -> (b: bool)
        requires
            self.tied(),
        ensures
            b == (self.sf@)(x),
    {
        (self.f)(&x)
    }
}

// R3 · BUILDING such a struct changes the GOAL LIST: the closure literal's ensures is what makes
// tied() true, and Ghost(|x: u8| …) is the spec value it must match. A closure with no
// requires accepts every argument.
fn r3_build() {
    let big = Rule {
        f: |x: &u8| -> (b: bool)
            ensures b == (*x > 9)  // ◀ R3
            { *x > 9 },
        sf: Ghost(|x: u8| x > 9),
    };
    let b = big.r2_test(12);
    assert(b);
}

// R4 · `reveal_with_fuel(Seq::filter, k);` changes the CONTEXT. s.filter(p) is opaque: nothing
// about it is known, not even for a literal. With fuel k it unfolds k levels, peeling the LAST
// element each time; a sequence of n elements needs n + 1 levels to reach the empty one. One
// fact needs no reveal: vstd's lemma_filter_len, on by default, gives s.filter(p).len() <=
// s.len(), so the probe (the filter of an empty sequence is empty) holds even with the step off.
proof fn r4_fuel(a: u8, b: u8, p: spec_fn(u8) -> bool)
    requires
        p(a),
        !p(b),
    ensures
        seq![a, b].filter(p) == seq![a],
{
    // ? assert(Seq::<u8>::empty().filter(p).len() == 0);
    reveal_with_fuel(Seq::filter, 3);  // ◀ R4
}

// R5 · `assert(s =~= t + u);` changes the CONTEXT: afterwards s == t + u is known, and the term
// (t + u).filter(p) matches the trigger of the library lemma filter_distributes_over_add, which
// is on by default: (t + u).filter(p) == t.filter(p) + u.filter(p). The probe shows the lemma
// alone; the step connects it to s.
proof fn r5_split(s: Seq<u8>, k: int, p: spec_fn(u8) -> bool)
    requires
        0 <= k <= s.len(),
    ensures
        s.filter(p) == s.subrange(0, k).filter(p) + s.subrange(k, s.len() as int).filter(p),
{
    // ? assert((s.subrange(0, k) + s.subrange(k, s.len() as int)).filter(p) == s.subrange(0, k).filter(p) + s.subrange(k, s.len() as int).filter(p));
    assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));  // ◀ R5
}

// R6 · a `loop` that pulls from a &mut generator changes the GOAL LIST. Inside the loop only the
// invariant describes g, so emit's requires is restated for the current g; decreases is the
// length of todo(), a spec value that each emit shortens. A `return` inside the loop ends it.
fn r6_skip_small<G: Gen<Out = u32>>(g: &mut G) -> (r: Option<u32>)
    requires
        old(g).wf(),
    ensures
        r is Some ==> r->0 > 9,
{
    loop
        invariant
            g.wf(),  // ◀ R6
        decreases g.todo().len(),
    {
        match g.emit() {
            None => {
                return None;
            },
            Some(x) => {
                if x > 9 {
                    return Some(x);
                }
            },
        }
    }
}

// R7 · `invariant n + g.todo().len() == old(g).todo().len()` changes the GOAL LIST: "what is done,
// plus what is left, is what there was at entry". old(g) is g at the start of the function, which
// the loop never changes. When todo() is empty, the invariant is the ensures.
fn r7_count<G: Gen<Out = u32>>(g: &mut G) -> (n: usize)
    requires
        old(g).wf(),
        old(g).todo().len() <= 1000,
    ensures
        n == old(g).todo().len(),
{
    let mut n: usize = 0;
    loop
        invariant
            g.wf(),
            old(g).todo().len() <= 1000,
            n + g.todo().len() == old(g).todo().len(),  // ◀ R7
        decreases g.todo().len(),
    {
        match g.emit() {
            None => {
                return n;
            },
            Some(x) => {
                n = n + 1;
            },
        }
    }
}

// ==== Part W ==================================================================================

// W1 · R4 + R5: the filter of a sequence whose first two elements are known to be kept and
// dropped. Split after two elements (R5), and unfold the two-element part (R4).
proof fn w1_first_two(s: Seq<u8>, p: spec_fn(u8) -> bool)
    requires
        s.len() >= 2,
        p(s[0]),
        !p(s[1]),
    ensures
        s.filter(p) == seq![s[0]] + s.subrange(2, s.len() as int).filter(p),
{
    r4_fuel(s[0], s[1], p);  // ◀ W1
    assert(s =~= seq![s[0], s[1]] + s.subrange(2, s.len() as int));  // ◀ W1
}

// first_hit(s, sp): the first element of s that sp accepts, if any. It peels the FIRST element,
// so the verifier unfolds it one level by itself.
spec fn first_hit(s: Seq<u8>, sp: spec_fn(u8) -> bool) -> Option<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if sp(s[0]) {
        Some(s[0])
    } else {
        first_hit(s.drop_first(), sp)
    }
}

// W2 · R2 + R6: pull from g until the rule accepts a byte. The invariant restates the requires
// for the current g and for the rule (R6), and says that skipping a rejected byte does not change
// the answer: first_hit of what is left is first_hit of what there was at entry.
fn w2_first_hit<G: Gen<Out = u8>, F: Fn(&u8) -> bool>(g: &mut G, rule: &Rule<F>) -> (r: Option<u8>)
    requires
        old(g).wf(),
        rule.tied(),
    ensures
        r == first_hit(old(g).todo(), rule.sf@),
{
    loop
        invariant
            g.wf(),
            rule.tied(),  // ◀ W2
            first_hit(g.todo(), rule.sf@) == first_hit(old(g).todo(), rule.sf@),  // ◀ W2
        decreases g.todo().len(),
    {
        match g.emit() {
            None => {
                return None;
            },
            Some(x) => {
                if rule.r2_test(x) {
                    return Some(x);
                }
            },
        }
    }
}

} // verus!
