/* Guide for M066 (Invoice total over trait objects).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M066_invoice_over_trait_objects/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M066` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no line items, no invoice).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u32/u64, Vec and v@, spec fn,
proof fn); M061 (a trait with spec fns and method contracts, impl Trait for S); M037 (a running
total, =~=); E093 (for x in it: v.iter() with the ghost position it.index@).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Parcel: things with an abstract weight grams() (a nat, no body in the trait), read in
// exec code by grams_exec() as a u32. Two impls: Letter (a fixed weight g) and Crate (n items of
// `each` grams). weight(s) is the sum of grams() over a sequence of trait objects
// Box<dyn Parcel>; like most recursive spec fns on sequences it peels off the LAST element.
trait Parcel {
    spec fn grams(&self) -> nat;

    fn grams_exec(&self) -> (g: u32)
        ensures
            g == self.grams(),
    ;
}

struct Letter {
    g: u16,
}

struct Crate {
    n: u16,
    each: u16,
}

impl Parcel for Letter {
    spec fn grams(&self) -> nat {
        self.g as nat
    }

    fn grams_exec(&self) -> (g: u32) {
        self.g as u32
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(x * y <= K) by (nonlinear_arith);` changes the GOAL LIST of the exec product after
// it. Exec `a * b` adds an overflow goal, and the solver proves no bound on a product of two
// variables by itself, even when the factors' types make it obvious (u16 * u16 < 2^32). The
// assert is proved by the nonlinear prover, from the type ranges of the fields; afterwards the
// bound is known and the overflow goal goes. (Letter's grams_exec above needs nothing: a
// widened field.)
impl Parcel for Crate {
    spec fn grams(&self) -> nat {
        self.n as nat * self.each as nat
    }

    fn grams_exec(&self) -> (g: u32) {
        // ? assert(self.n * self.each <= 0xffff_ffff);
        assert(self.n * self.each <= 0xffff_ffff) by (nonlinear_arith);  // ◀ R1
        self.n as u32 * self.each as u32
    }
}

spec fn weight(s: Seq<Box<dyn Parcel>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { weight(s.drop_last()) + s.last().grams() }
}

// R2 · a call through a trait object, `b.grams_exec()` with b: &Box<dyn Parcel>, changes the
// CONTEXT: it adds the trait's ensures, g == b.grams(), and nothing else. Which impl runs is
// decided at run time, so b.grams() has no body here: before the call nothing is known about
// it, and after it only what the trait's ensures gives (it fits a u32), not the bounds that
// Letter's or Crate's body would give. The step's result is never used: what the call adds is
// the fact alone. In spec code the Box is transparent: b.grams() is the grams() of the boxed
// value.
fn r2_fits(b: &Box<dyn Parcel>)
    ensures
        b.grams() <= 0xffff_ffff,
{
    // ? assert(b.grams() <= 0xffff_ffff);
    let _g = b.grams_exec();  // ◀ R2
    // ? assert(b.grams() <= 0xfffe_0001);
}

// R3 · `match x.checked_add(y) { Some(s) => …, None => … }` changes the CONTEXT of each arm: no
// overflow goal at all, s == x + y in the Some arm, and x + y > u64::MAX in the None arm (the
// sum as an int, in spec code). So an overflow becomes a value the function can return.
fn r3_sum3(a: u64, b: u64, c: u64) -> (r: Option<u64>)
    ensures
        r matches Some(s) ==> s == a + b + c,
        r is None ==> a + b + c > u64::MAX,
{
    // ? let bad: u64 = a + b;
    let mut s: u64 = a;
    match s.checked_add(b) {
        Some(t) => s = t,
        None => return None,
    }
    // ? assert(s == a + b);
    match s.checked_add(c) {
        Some(t) => s = t,
        None => {
            // ? assert(s + c > u64::MAX);
            return None;
        },
    }
    Some(s)
}

// R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` changes the CONTEXT: to
// unfold weight(s.subrange(0, k + 1)) one element, the verifier needs "the longer prefix without
// its last element is the shorter prefix", which it does not see by itself (M037's R6, here on a
// sequence of trait objects).
proof fn r4_unfold(s: Seq<Box<dyn Parcel>>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        weight(s.subrange(0, k + 1)) == weight(s.subrange(0, k)) + s[k].grams(),
{
    assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));  // ◀ R4
}

// R5 · a proof fn that calls itself changes the CONTEXT of its own body: the recursive call is
// the induction hypothesis, its ensures for the smaller argument. The `decreases` makes it a
// well-founded induction (every call must make the measure smaller). Here weight unfolds by
// itself once on s, and the call gives the fact for s.drop_last().
proof fn r5_at_least(s: Seq<Box<dyn Parcel>>)
    requires
        forall|i: int| 0 <= i < s.len() ==> s[i].grams() >= 1,
    ensures
        weight(s) >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        r5_at_least(s.drop_last());  // ◀ R5
    }
}

// R6 · a lemma call in a `proof { }` block before an early `return` changes the CONTEXT at that
// return: the lemma's ensures, for the arguments given, are known, and the function's ensures
// is proved there from them.
fn r6_three_heavy(v: &Vec<Box<dyn Parcel>>) -> (b: bool)
    requires
        forall|i: int| 0 <= i < v.len() ==> v@[i].grams() >= 1,
    ensures
        b ==> weight(v@) >= 3,
{
    if v.len() >= 3 {
        proof { r5_at_least(v@); }  // ◀ R6
        return true;
    }
    false
}

// ==== Part W ==================================================================================

// W1 · R2 + R4 in a for-iterator loop: the weight of v, capped at limit, with a running weight.
//   invariant: acc is the weight of the scanned prefix while that fits in limit, and limit once
//   it does not; in the body: unfold weight one element (R4), read the parcel through the box
//   (R2), and add it with the cap. After the loop the scanned prefix is all of v (M037).
fn w1_capped_weight(v: &Vec<Box<dyn Parcel>>, limit: u64) -> (c: u64)
    ensures
        weight(v@) <= limit ==> c == weight(v@),
        weight(v@) > limit ==> c == limit,
{
    let mut acc: u64 = 0;
    for p in it: v.iter()
        invariant
            weight(v@.subrange(0, it.index@)) <= limit ==> acc == weight(v@.subrange(0, it.index@)),  // ◀ W1
            weight(v@.subrange(0, it.index@)) > limit ==> acc == limit,  // ◀ W1
    {
        assert(v@.subrange(0, it.index@ + 1).drop_last() =~= v@.subrange(0, it.index@));  // ◀ W1
        let g = p.grams_exec() as u64;
        if g > limit - acc {
            acc = limit;
        } else {
            acc = acc + g;
        }
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);  // ◀ W1
    acc
}

// W2 · R4 + R5: a fact about every prefix, by induction on its length k, downward to 0. Each
// call unfolds the prefix of length k (R4) and calls itself on k - 1 (R5).
proof fn w2_prefix_at_least(s: Seq<Box<dyn Parcel>>, k: int)
    requires
        0 <= k <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> s[i].grams() >= 1,
    ensures
        weight(s.subrange(0, k)) >= k,
    decreases k,
{
    if k > 0 {
        assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));  // ◀ W2
        w2_prefix_at_least(s, k - 1);  // ◀ W2
    }
}

} // verus!
