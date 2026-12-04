/* Guide for H034 (Simplifier correct for every lawful algebra).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H034_law_parametric_simplifier/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H034` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Expr, no simplifier, no
Mod256, Bools or Prod).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, match, Box), M061 (a trait with
spec fns and method contracts, impl Trait for S, a generic client) and M063 (laws as proof fn
members of a trait, called generically).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Tree is a weight Leaf(w) or a Pair of two Boxed subtrees.
enum Tree {
    Leaf(u8),
    Pair(Box<Tree>, Box<Tree>),
}

// A Combine gives a Tree a value. W is its value type, an ASSOCIATED TYPE: each impl picks it.
// base(w) is the value of a leaf and join(a, b) combines two values; both are spec fns with no
// body here, and they take no self: they are called as C::base(w), C::join(a, b). The two laws
// are proof fns every impl must prove: base(0) is a LEFT unit of join, and join is commutative.
// base_e and join_e compute base and join in exec code.
trait Combine {
    type W;

    spec fn base(w: u8) -> Self::W;

    spec fn join(a: Self::W, b: Self::W) -> Self::W;

    proof fn zero_join(a: Self::W)
        ensures
            Self::join(Self::base(0), a) == a,
    ;

    proof fn join_comm(a: Self::W, b: Self::W)
        ensures
            Self::join(a, b) == Self::join(b, a),
    ;

    fn base_e(&self, w: u8) -> (r: Self::W)
        ensures
            r == Self::base(w),
    ;

    fn join_e(&self, a: Self::W, b: Self::W) -> (r: Self::W)
        ensures
            r == Self::join(a, b),
    ;
}

// total::<C>(t): the value of t under C. A generic spec fn: the turbofish ::<C> names the Combine,
// since nothing in the argument t says which one.
spec fn total<C: Combine>(t: Tree) -> C::W
    decreases t,
{
    match t {
        Tree::Leaf(w) => C::base(w),
        Tree::Pair(l, r) => C::join(total::<C>(*l), total::<C>(*r)),
    }
}

// mirror(t) swaps the two children of every Pair.
spec fn mirror(t: Tree) -> Tree
    decreases t,
{
    match t {
        Tree::Leaf(w) => Tree::Leaf(w),
        Tree::Pair(l, r) => Tree::Pair(Box::new(mirror(*r)), Box::new(mirror(*l))),
    }
}

// prune(l, r) builds Pair(l, r), except that a LEFT child Leaf(0) is dropped: then it is r.
spec fn prune(l: Tree, r: Tree) -> Tree {
    if l == Tree::Leaf(0) {
        r
    } else {
        Tree::Pair(Box::new(l), Box::new(r))
    }
}

// Highest: W = u8, a leaf is its weight, join is the larger of the two. Lawful: max(0, a) == a.
struct Highest;

impl Combine for Highest {
    type W = u8;

    spec fn base(w: u8) -> u8 {
        w
    }

    spec fn join(a: u8, b: u8) -> u8 {
        if a >= b { a } else { b }
    }

    proof fn zero_join(a: u8) {
    }

    proof fn join_comm(a: u8, b: u8) {
    }

    fn base_e(&self, w: u8) -> (r: u8) {
        w
    }

    fn join_e(&self, a: u8, b: u8) -> (r: u8) {
        if a >= b { a } else { b }
    }
}

// Headroom: W = u8, a leaf is 255 - w, join is the smaller of the two. Lawful: base(0) == 255,
// and min(255, a) == a.
struct Headroom;

impl Combine for Headroom {
    type W = u8;

    spec fn base(w: u8) -> u8 {
        (255 - w) as u8
    }

    spec fn join(a: u8, b: u8) -> u8 {
        if a <= b { a } else { b }
    }

    proof fn zero_join(a: u8) {
    }

    proof fn join_comm(a: u8, b: u8) {
    }

    fn base_e(&self, w: u8) -> (r: u8) {
        255 - w
    }

    fn join_e(&self, a: u8, b: u8) -> (r: u8) {
        if a <= b { a } else { b }
    }
}

// ==== Part R ==================================================================================

// R1 · a law, a proof fn member of the trait, called as `C::law(x)` in generic proof code,
// changes the CONTEXT: afterwards its ensures holds at x. Nothing else is known about base and
// join for an unknown C, so every rewrite needs its law. C::W is an unknown type here.
proof fn r1_chain<C: Combine>(a: C::W, b: C::W)
    ensures
        C::join(C::join(C::base(0), a), b) == C::join(b, a),
{
    // ? assert(C::join(C::base(0), a) == a);
    C::zero_join(a);  // ◀ R1
    C::join_comm(a, b);  // ◀ R1
}

// R2 · a law justifies one REWRITE: split on the rewrite's own condition, and in the rewritten
// case call the law at the right value. The generic spec fn total::<C> unfolds one level by
// itself on a known constructor, so total::<C>(Tree::Leaf(0)) is C::base(0) with no step.
proof fn r2_prune_ok<C: Combine>(l: Tree, r: Tree)
    ensures
        total::<C>(prune(l, r)) == C::join(total::<C>(l), total::<C>(r)),
{
    if l == Tree::Leaf(0) {
        // ? assert(total::<C>(l) == C::base(0));
        C::zero_join(total::<C>(r));  // ◀ R2
    }
}

// R3 · a proof by STRUCTURAL INDUCTION changes the GOAL LIST: `decreases t` and a match on t; in
// the Pair arm, the recursive calls on *l and *r are the induction hypotheses (each adds its
// ensures for that child to the CONTEXT), and the laws do the rest. A call on t itself is not
// smaller, so it is rejected. Each call names C with its turbofish.
proof fn r3_mirror_ok<C: Combine>(t: Tree)
    ensures
        total::<C>(mirror(t)) == total::<C>(t),
    decreases t,
{
    match t {
        Tree::Leaf(_) => {},
        Tree::Pair(l, r) => {
            // ? r3_mirror_ok::<C>(t);
            r3_mirror_ok::<C>(*l);  // ◀ R3
            r3_mirror_ok::<C>(*r);  // ◀ R3
            C::join_comm(total::<C>(*l), total::<C>(*r));  // ◀ R3
        },
    }
}

// R4 · an exec fn that recurses over a Box enum BY VALUE: `decreases t` (a field of t is
// smaller) adds a termination goal at each recursive call (GOAL LIST), as in a proof; a call on
// a tree as large as t, such as t rebuilt, is rejected. A match moves each child out of its Box
// with *l, and Box::new rebuilds. Each recursive call's ensures is known afterwards, so the
// results need no proof.
fn r4_mirror_e(t: Tree) -> (m: Tree)
    ensures
        m == mirror(t),
    decreases t,
{
    match t {
        Tree::Leaf(w) => {
            // ? let again = r4_mirror_e(Tree::Leaf(w));
            Tree::Leaf(w)
        },
        Tree::Pair(l, r) => {
            let ml = r4_mirror_e(*l);
            let mr = r4_mirror_e(*r);
            // ? assert(ml == mirror(*l));
            Tree::Pair(Box::new(mr), Box::new(ml))
        },
    }
}

// R5 · a LITERAL PATTERN in an exec match, Tree::Leaf(0), changes the CONTEXT: in its arm,
// l == Tree::Leaf(0) is known; in a later `_` arm, that it did not match.
fn r5_prune_e(l: Tree, r: Tree) -> (p: Tree)
    ensures
        p == prune(l, r),
{
    match l {
        Tree::Leaf(0) => r,  // ◀ R5
        _ => {
            // ? assert(l != Tree::Leaf(0));
            Tree::Pair(Box::new(l), Box::new(r))
        },
    }
}

// R6 · an exec fn generic over `c: &C` calls the exec methods c.base_e / c.join_e: each one's
// ensures ties its result to C's spec fn (CONTEXT). With t: &Tree, the children in a match are
// &Box<Tree>, and a recursive call takes them as they are; `decreases t` still compares the
// trees, so a call on t itself is rejected.
fn r6_total_e<C: Combine>(c: &C, t: &Tree) -> (v: C::W)
    ensures
        v == total::<C>(*t),
    decreases t,
{
    match t {
        Tree::Leaf(w) => c.base_e(*w),
        Tree::Pair(l, r) => {
            let x = r6_total_e(c, l);
            let y = r6_total_e(c, r);
            // ? let again = r6_total_e(c, t);
            // ? assert(x == total::<C>(**l));
            c.join_e(x, y)
        },
    }
}

// R7 · `x.wrapping_add(y)` (and wrapping_mul) has no overflow goal: its result is
// (x + y) % 2^bits. A plain `x + y` on a machine integer must stay in range (a GOAL).
fn r7_wrap(x: u16, y: u16) -> (z: u16)
    ensures
        z == (x + y) % 65536,
{
    // ? let bad: u16 = x + y;
    x.wrapping_add(y)
}

// R8 · a generic lemma used at a CONCRETE impl: r3_mirror_ok::<Highest>(t) gives its ensures
// with C := Highest (CONTEXT). At a concrete impl the spec fn bodies of base and join are known,
// but total still unfolds only one level by itself: a leaf computes, a Pair of leaves does not.
proof fn r8_at_highest(t: Tree)
    ensures
        total::<Highest>(mirror(t)) == total::<Highest>(t),
{
    // ? assert(total::<Highest>(Tree::Leaf(3)) == 3);
    // ? assert(total::<Highest>(Tree::Pair(Box::new(Tree::Leaf(3)), Box::new(Tree::Leaf(5)))) == 5);
    r3_mirror_ok::<Highest>(t);  // ◀ R8
}

// R9 · a GENERIC IMPL, `impl<C: Combine, D: Combine> Combine for Duo<C, D>`, changes the GOAL
// LIST: each law is one goal for every C and D, and C and D are unknown, so the only facts about
// their base and join are their laws. W is the pair (C::W, D::W), and base and join work on each
// component. A pair equation holds when each component's does: call one law per component.
struct Duo<C, D> {
    c: C,
    d: D,
}

impl<C: Combine, D: Combine> Combine for Duo<C, D> {
    type W = (C::W, D::W);

    spec fn base(w: u8) -> (C::W, D::W) {
        (C::base(w), D::base(w))
    }

    spec fn join(a: (C::W, D::W), b: (C::W, D::W)) -> (C::W, D::W) {
        (C::join(a.0, b.0), D::join(a.1, b.1))
    }

    proof fn zero_join(a: (C::W, D::W)) {
        // ? assert(C::join(C::base(0), a.0) == a.0);
        C::zero_join(a.0);  // ◀ R9
        D::zero_join(a.1);  // ◀ R9
    }

    proof fn join_comm(a: (C::W, D::W), b: (C::W, D::W)) {
        C::join_comm(a.0, b.0);  // ◀ R9
        D::join_comm(a.1, b.1);  // ◀ R9
    }

    fn base_e(&self, w: u8) -> (r: (C::W, D::W)) {
        (self.c.base_e(w), self.d.base_e(w))
    }

    fn join_e(&self, a: (C::W, D::W), b: (C::W, D::W)) -> (r: (C::W, D::W)) {
        (self.c.join_e(a.0, b.0), self.d.join_e(a.1, b.1))
    }
}

// ==== Part W ==================================================================================

// W1 · R6 + R8 with a Ghost parameter: m is the mirror of a tree t that exec code never sees
// (Ghost(t) is spec only). Compute m's value in two Combines with r6_total_e, then turn each into
// t's value with the one generic lemma, applied at each impl.
fn w1_both(m: &Tree, Ghost(t): Ghost<Tree>) -> (p: (u8, u8))
    requires
        *m == mirror(t),
    ensures
        p.0 == total::<Highest>(t),
        p.1 == total::<Headroom>(t),
{
    let hi = r6_total_e(&Highest, m);
    let room = r6_total_e(&Headroom, m);
    proof {
        r3_mirror_ok::<Highest>(t);  // ◀ W1
        r3_mirror_ok::<Headroom>(t);  // ◀ W1
    }
    (hi, room)
}

} // verus!
