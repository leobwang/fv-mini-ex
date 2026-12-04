// H034 | Simplifier correct for every lawful algebra | 1-1.5 h | trait with an associated type, static spec fns, proof fn laws, generic spec fn over a Box enum, generic structural induction, turbofish, exec recursion over Box with decreases, literal patterns, generic exec over &A, generic impl for a product of algebras, Ghost parameter, milestones
// GOAL
//   Expr is an expression over byte literals: Lit(n), Add(a, b), Mul(a, b), with Boxed children.
//   An Algebra gives it a meaning. V is the algebra's value type (an associated type); lit(n),
//   add(a, b) and mul(a, b) are spec fns with no body in the trait; lit_e, add_e and mul_e compute
//   them in exec code. Its three laws are proof fns that every impl must prove:
//   add(a, lit(0)) == a, mul(a, lit(1)) == a and mul(a, lit(0)) == lit(0). eval::<A>(e) is the
//   value of e in the algebra A. simp(e) simplifies bottom-up: both children first, then
//   smart_add / smart_mul rewrite the node when its RIGHT child has become Lit(0) or Lit(1)
//   (e + 0 to e, e * 1 to e, e * 0 to 0).
//   Prove simp_preserves once, generic in A: in every algebra that obeys the laws, simp keeps the
//   value. Write simplify (exec, computes simp) and eval_e (exec, computes eval in any algebra).
//   Three impls follow. Bools (lit(n) is n != 0, add is or, mul is and) is frozen whole. Mod256
//   is bytes with + and * mod 256: its spec fns and laws are frozen (the laws hold by the bodies,
//   with empty proofs); write its lit_e, add_e and mul_e. Prod<A, B> is the product of two
//   algebras A and B: V is the pair (A::V, B::V), and lit, add, mul and the exec methods (all
//   frozen) work on each component. Write Prod's three laws: for an unknown A and B, they follow
//   only from A's and B's laws.
//   Last, eval_both gets only the simplified expression s and the original e as a ghost: it
//   returns e's value in Prod<Mod256, Bools>, computed from s. (Evaluating s in Mod256 and in Bools
//   separately also works, but then a further induction must show that eval in Prod is the pair
//   of the two evals.)
//
// GUIDE
//   Entries R1–R9 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Expr {
    Lit(u8),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

trait Algebra {
    type V;

    spec fn lit(n: u8) -> Self::V;

    spec fn add(a: Self::V, b: Self::V) -> Self::V;

    spec fn mul(a: Self::V, b: Self::V) -> Self::V;

    proof fn add_zero(a: Self::V)
        ensures
            Self::add(a, Self::lit(0)) == a,
    ;

    proof fn mul_one(a: Self::V)
        ensures
            Self::mul(a, Self::lit(1)) == a,
    ;

    proof fn mul_zero(a: Self::V)
        ensures
            Self::mul(a, Self::lit(0)) == Self::lit(0),
    ;

    fn lit_e(&self, n: u8) -> (r: Self::V)
        ensures
            r == Self::lit(n),
    ;

    fn add_e(&self, a: Self::V, b: Self::V) -> (r: Self::V)
        ensures
            r == Self::add(a, b),
    ;

    fn mul_e(&self, a: Self::V, b: Self::V) -> (r: Self::V)
        ensures
            r == Self::mul(a, b),
    ;
}

spec fn eval<A: Algebra>(e: Expr) -> A::V
    decreases e,
{
    match e {
        Expr::Lit(n) => A::lit(n),
        Expr::Add(a, b) => A::add(eval::<A>(*a), eval::<A>(*b)),
        Expr::Mul(a, b) => A::mul(eval::<A>(*a), eval::<A>(*b)),
    }
}

spec fn smart_add(x: Expr, y: Expr) -> Expr {
    if y == Expr::Lit(0) {
        x
    } else {
        Expr::Add(Box::new(x), Box::new(y))
    }
}

spec fn smart_mul(x: Expr, y: Expr) -> Expr {
    if y == Expr::Lit(1) {
        x
    } else if y == Expr::Lit(0) {
        Expr::Lit(0)
    } else {
        Expr::Mul(Box::new(x), Box::new(y))
    }
}

spec fn simp(e: Expr) -> Expr
    decreases e,
{
    match e {
        Expr::Lit(n) => Expr::Lit(n),
        Expr::Add(a, b) => smart_add(simp(*a), simp(*b)),
        Expr::Mul(a, b) => smart_mul(simp(*a), simp(*b)),
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
// smart_add keeps the value: one rewrite, justified by one law.
proof fn smart_add_ok<A: Algebra>(x: Expr, y: Expr)
    ensures
        eval::<A>(smart_add(x, y)) == A::add(eval::<A>(x), eval::<A>(y)),
{
    if y == Expr::Lit(0) {
        A::add_zero(eval::<A>(x));
    }
}

// MILESTONE (optional: change or delete)
proof fn smart_mul_ok<A: Algebra>(x: Expr, y: Expr)
    ensures
        eval::<A>(smart_mul(x, y)) == A::mul(eval::<A>(x), eval::<A>(y)),
{
    if y == Expr::Lit(1) {
        A::mul_one(eval::<A>(x));
    } else if y == Expr::Lit(0) {
        A::mul_zero(eval::<A>(x));
    }
}

/* SKELETON · simp_preserves
  The proof is generic: A is any algebra. The only facts about lit, add and mul are A's three
  laws, called as A::add_zero(v) and so on (R1).
  1. First the two milestones. smart_add_ok: split on smart_add's own condition (is y Lit(0)?);
     in the rewritten case the value of Lit(0) is A::lit(0) by itself, and one law closes it.
     smart_mul_ok: the same with two rewritten cases, a different law in each.               R1, R2
  2. simp_preserves is an induction on e: add `decreases e` after END SPEC and match on e. A Lit
     needs nothing. For Add(a, b): the induction hypothesis on both children (recursive calls
     on *a and *b), then smart_add_ok on the simplified children. Mul is the same with
     smart_mul_ok. Write every call with its turbofish, ::<A>: a generic proof fn called with
     no value of type A cannot infer A.                                                          R3
  Checkpoints. Without A::add_zero in smart_add_ok: "postcondition not satisfied" on its
  ensures. Without the call on *b in the Add arm: "postcondition not satisfied" on
  simp_preserves's ensures, and the same without the smart_add_ok call. Without `decreases e`:
  "recursive function must have a decreases clause" (Verus stops before verifying). Without the
  turbofish on smart_add_ok: "type annotations needed" (E0283).
*/
// BEGIN SPEC
proof fn simp_preserves<A: Algebra>(e: Expr)
    ensures
        eval::<A>(simp(e)) == eval::<A>(e),
// END SPEC
    decreases e,
{
    match e {
        Expr::Lit(_) => {},
        Expr::Add(a, b) => {
            simp_preserves::<A>(*a);
            simp_preserves::<A>(*b);
            // WHY: the turbofish is needed: no argument has type A, so A cannot be inferred
            smart_add_ok::<A>(simp(*a), simp(*b));
        },
        Expr::Mul(a, b) => {
            simp_preserves::<A>(*a);
            simp_preserves::<A>(*b);
            smart_mul_ok::<A>(simp(*a), simp(*b));
        },
    }
}

// MILESTONE (optional: change or delete)
fn smart_add_e(x: Expr, y: Expr) -> (r: Expr)
    ensures
        r == smart_add(x, y),
{
    match y {
        Expr::Lit(0) => x,
        _ => Expr::Add(Box::new(x), Box::new(y)),
    }
}

// MILESTONE (optional: change or delete)
fn smart_mul_e(x: Expr, y: Expr) -> (r: Expr)
    ensures
        r == smart_mul(x, y),
{
    match y {
        Expr::Lit(1) => x,
        Expr::Lit(0) => Expr::Lit(0),
        _ => Expr::Mul(Box::new(x), Box::new(y)),
    }
}

/* SKELETON · simplify
  1. The milestones smart_add_e and smart_mul_e: match on y. A literal pattern, Expr::Lit(0),
     tells its arm that y == Expr::Lit(0), and a `_` arm knows that the earlier patterns did not
     match. Rebuild a node with Box::new.                                                        R5
  2. simplify: add `decreases e` after END SPEC and match on e by value. In the Add arm,
     simplify *a and *b (each child moves out of its Box), then call smart_add_e on the two
     results. Each recursive call gives its result == simp(child), so nothing is left to prove.
     Mul is the same with smart_mul_e.                                                           R4
  Checkpoints. In smart_add_e without the Expr::Lit(0) arm: "postcondition not satisfied" on its
  ensures (✘ `smart_add(old(x), old(y)) is Add`). In smart_mul_e with the Lit(0) arm returning x
  instead of Expr::Lit(0): "postcondition not satisfied" on its ensures, with three ✘ parts
  (✘ `r.0 == smart_mul(old(x), old(y)).0`, ✘ `smart_mul(old(x), old(y)) is Add`,
  ✘ `smart_mul(old(x), old(y)) is Mul`). Without `decreases e`: "recursive function must have a
  decreases clause".
*/
// BEGIN SPEC
fn simplify(e: Expr) -> (r: Expr)
    ensures
        r == simp(e),
// END SPEC
    decreases e,
{
    match e {
        Expr::Lit(n) => Expr::Lit(n),
        Expr::Add(a, b) => {
            let sa = simplify(*a);
            let sb = simplify(*b);
            smart_add_e(sa, sb)
        },
        Expr::Mul(a, b) => {
            let sa = simplify(*a);
            let sb = simplify(*b);
            smart_mul_e(sa, sb)
        },
    }
}

/* SKELETON · eval_e
  1. Add `decreases e` after END SPEC and match on e. e is a &Expr, so the children are
     &Box<Expr>, and a recursive call takes them as they are.                                    R6
  2. Lit(n): alg.lit_e(*n). Add(a, b): evaluate both children recursively, then alg.add_e on the
     two values. Mul: the same with mul_e. Each exec method's ensures ties its result to A's
     spec fn, and the recursive calls tie the children's values to eval::<A>.                    R6
  Checkpoints. With alg.mul_e in the Add arm: "postcondition not satisfied" on eval_e's ensures.
*/
// BEGIN SPEC
fn eval_e<A: Algebra>(alg: &A, e: &Expr) -> (r: A::V)
    ensures
        r == eval::<A>(*e),
// END SPEC
    decreases e,
{
    match e {
        Expr::Lit(n) => alg.lit_e(*n),
        Expr::Add(a, b) => {
            let x = eval_e(alg, a);
            let y = eval_e(alg, b);
            alg.add_e(x, y)
        },
        Expr::Mul(a, b) => {
            let x = eval_e(alg, a);
            let y = eval_e(alg, b);
            alg.mul_e(x, y)
        },
    }
}

// BEGIN SPEC
struct Mod256;

// Lawful, and frozen whole.
struct Bools;

impl Algebra for Bools {
    type V = bool;

    spec fn lit(n: u8) -> bool {
        n != 0
    }

    spec fn add(a: bool, b: bool) -> bool {
        a || b
    }

    spec fn mul(a: bool, b: bool) -> bool {
        a && b
    }

    proof fn add_zero(a: bool) {
    }

    proof fn mul_one(a: bool) {
    }

    proof fn mul_zero(a: bool) {
    }

    fn lit_e(&self, n: u8) -> (r: bool) {
        n != 0
    }

    fn add_e(&self, a: bool, b: bool) -> (r: bool) {
        a || b
    }

    fn mul_e(&self, a: bool, b: bool) -> (r: bool) {
        a && b
    }
}

// The product of two algebras: fst computes the first component, snd the second.
struct Prod<A, B> {
    fst: A,
    snd: B,
}
// END SPEC

/* SKELETON · Mod256's lit_e, add_e and mul_e
  The spec fns and the laws are frozen. Each exec method restates no contract: its goal is the
  trait's ensures, with Mod256's spec fn bodies known (as in M061; the frozen Bools above has the
  same shape).
  1. lit_e returns n. add_e and mul_e must not overflow, and a + b on u8 can. wrapping_add and
     wrapping_mul have no overflow goal, and their results are (a + b) % 256 and (a * b) % 256:
     add's and mul's bodies.                                                                     R7
  Checkpoints. add_e as `a + b`: "possible arithmetic underflow/overflow" (✘ `a + b < 256`). A
  body left as the stub: "postcondition not satisfied", pointing at that method's ensures in the
  trait (for lit_e, `r == Self::lit(n)`).
*/
impl Algebra for Mod256 {
    // BEGIN SPEC
    type V = u8;

    spec fn lit(n: u8) -> u8 {
        n
    }

    spec fn add(a: u8, b: u8) -> u8 {
        ((a + b) % 256) as u8
    }

    spec fn mul(a: u8, b: u8) -> u8 {
        ((a * b) % 256) as u8
    }

    proof fn add_zero(a: u8) {
    }

    proof fn mul_one(a: u8) {
    }

    proof fn mul_zero(a: u8) {
    }
    // END SPEC

    fn lit_e(&self, n: u8) -> (r: u8) {
        n
    }

    fn add_e(&self, a: u8, b: u8) -> (r: u8) {
        // WHY: `a + b` may overflow a u8; wrapping_add is (a + b) % 256, add's body
        a.wrapping_add(b)
    }

    fn mul_e(&self, a: u8, b: u8) -> (r: u8) {
        a.wrapping_mul(b)
    }
}

/* SKELETON · Prod's laws add_zero, mul_one and mul_zero
  Prod's spec fns and exec methods are frozen and work on each component: add(a, b) is
  (A::add(a.0, b.0), B::add(a.1, b.1)). A and B are unknown algebras, so, as in simp_preserves,
  nothing is known about their lit, add and mul except their laws.
  1. Each law is an equation between two pairs. It holds when it holds in each component, and
     each component's equation is one law of A or of B, at the right value. Two pairs with equal
     components are equal by themselves: no extensionality step.                                R9
  Checkpoints. In add_zero with only the call for the first component: "postcondition not
  satisfied", pointing at add_zero's ensures in the trait (`Self::add(a, Self::lit(0)) == a`),
  with no ✘ part. The same with only the second call, or with none. In mul_zero, A::mul_one(a.0)
  in place of A::mul_zero(a.0): the same error, at mul_zero's ensures.
*/
impl<A: Algebra, B: Algebra> Algebra for Prod<A, B> {
    // BEGIN SPEC
    type V = (A::V, B::V);

    spec fn lit(n: u8) -> (A::V, B::V) {
        (A::lit(n), B::lit(n))
    }

    spec fn add(a: (A::V, B::V), b: (A::V, B::V)) -> (A::V, B::V) {
        (A::add(a.0, b.0), B::add(a.1, b.1))
    }

    spec fn mul(a: (A::V, B::V), b: (A::V, B::V)) -> (A::V, B::V) {
        (A::mul(a.0, b.0), B::mul(a.1, b.1))
    }

    fn lit_e(&self, n: u8) -> (r: (A::V, B::V)) {
        (self.fst.lit_e(n), self.snd.lit_e(n))
    }

    fn add_e(&self, a: (A::V, B::V), b: (A::V, B::V)) -> (r: (A::V, B::V)) {
        (self.fst.add_e(a.0, b.0), self.snd.add_e(a.1, b.1))
    }

    fn mul_e(&self, a: (A::V, B::V), b: (A::V, B::V)) -> (r: (A::V, B::V)) {
        (self.fst.mul_e(a.0, b.0), self.snd.mul_e(a.1, b.1))
    }
    // END SPEC

    proof fn add_zero(a: (A::V, B::V)) {
        // WHY: A and B are unknown: each component needs its own law
        A::add_zero(a.0);
        B::add_zero(a.1);
    }

    proof fn mul_one(a: (A::V, B::V)) {
        A::mul_one(a.0);
        B::mul_one(a.1);
    }

    proof fn mul_zero(a: (A::V, B::V)) {
        A::mul_zero(a.0);
        B::mul_zero(a.1);
    }
}

/* SKELETON · eval_both
  e is a ghost: exec code never sees it, only s, and the requires says s == simp(e).
  1. Evaluate s with eval_e in the product algebra: the algebra value is a Prod whose fst is
     Mod256 and whose snd is Bools. That gives the value of simp(e), not yet of e.              R6
  2. In a proof block, apply the theorem at the concrete algebra Prod<Mod256, Bools>. It applies
     because Prod's laws hold for any lawful A and B: the one generic proof serves the product
     too.                                                                                R8, R9, W1
  Checkpoints. Without the simp_preserves call: "postcondition not satisfied" on
  `r == eval::<Prod<Mod256, Bools>>(e)`, and the tree splits the pair: ✘ `r.0 =~= eval(old(e)).0`
  and ✘ `r.1 =~= eval(old(e)).1`.
*/
// BEGIN SPEC
fn eval_both(s: &Expr, Ghost(e): Ghost<Expr>) -> (r: (u8, bool))
    requires
        *s == simp(e),
    ensures
        r == eval::<Prod<Mod256, Bools>>(e),
// END SPEC
{
    let r = eval_e(&Prod { fst: Mod256, snd: Bools }, s);
    proof {
        // WHY: eval_e gives the value of simp(e); the theorem at the product makes it e's
        simp_preserves::<Prod<Mod256, Bools>>(e);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything about lit, add and mul comes from the laws (R1). smart_add_ok and smart_mul_ok
    split on the rewrite's condition and call one law per rewritten case (R2); simp_preserves
    is an induction on e that calls them (R3). The exec fns recurse the same way (R4, R5, R6).
    Prod's laws call the components' laws (R9), and eval_both applies the one theorem at the
    product algebra (R8, W1).
H2. smart_add_ok: if y == Expr::Lit(0), the left side is eval(x) and the right is
    A::add(eval(x), A::lit(0)): that is add_zero at eval(x). simp_preserves's Add arm: after the
    two recursive calls, eval(simp(*a)) == eval(*a) and the same for *b, and
    smart_add_ok(simp(*a), simp(*b)) says what eval of the rebuilt node is. Mod256's add_e and
    mul_e use wrapping ops (R7). Prod's add_zero: the first component is A::add(a.0, A::lit(0)),
    which A's add_zero at a.0 gives; the second is B's, at a.1.
H3. smart_add_ok:   if y == Expr::Lit(0) { A::add_zero(eval::<A>(x)); }
    smart_mul_ok:   if y == Expr::Lit(1) { A::mul_one(eval::<A>(x)); }
                    else if y == Expr::Lit(0) { A::mul_zero(eval::<A>(x)); }
    simp_preserves: decreases e; Expr::Add(a, b) => { simp_preserves::<A>(*a);
                    simp_preserves::<A>(*b); smart_add_ok::<A>(simp(*a), simp(*b)); }
    smart_add_e:    match y { Expr::Lit(0) => x, _ => Expr::Add(Box::new(x), Box::new(y)) }
    Prod's laws:    proof fn add_zero(a: (A::V, B::V)) { A::add_zero(a.0); B::add_zero(a.1); }
    eval_both:      let r = eval_e(&Prod { fst: Mod256, snd: Bools }, s);
                    proof { simp_preserves::<Prod<Mod256, Bools>>(e); } r
*/
