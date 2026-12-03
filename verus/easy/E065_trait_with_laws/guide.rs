/* Guide for E065 (Trait with laws).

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
  - From a terminal: `tools/check-file verus/easy/E065_trait_with_laws/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E065` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Monoid, no Mul).
Assumed: Verus basics (spec fn, proof fn with requires/ensures, calling a lemma, assert, and
assert .. by (nonlinear_arith) from E016).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Combine: an operation f(x, y) on int, an element zero(), and two laws, declared as
// proof fn members with ensures and no body: f is commutative, and zero is a right identity.
trait Combine {
    spec fn f(x: int, y: int) -> int;

    spec fn zero() -> int;

    proof fn law_comm(x: int, y: int)
        ensures
            Self::f(x, y) == Self::f(y, x),
    ;

    proof fn law_zero(x: int)
        ensures
            Self::f(x, Self::zero()) == x,
    ;
}

// Circ implements Combine below (entry R2) with f(x, y) = x * (y + 1) + y and zero() = 0.
struct Circ;

// ==== Part R ==================================================================================

// R1 · calling a law `T::law_comm(p, q);` changes the CONTEXT. In a proof fn generic over
// `T: Combine`, T::f and T::zero have no known body: no impl is visible. The laws are the only
// facts about them, and they are not automatic: the call adds `T::f(p, q) == T::f(q, p)` at that
// p and q only, like any lemma call. Here the law is needed at p = T::f(x, y), q = z.
proof fn r1_use_a_law<T: Combine>(x: int, y: int, z: int)
    ensures
        T::f(T::f(x, y), z) == T::f(z, T::f(x, y)),
{
    // ? assert(T::f(T::f(x, y), z) == T::f(z, T::f(x, y)));
    // ? assert(T::f(x, y) == x * (y + 1) + y);
    T::law_comm(T::f(x, y), z);  // ◀ R1
    // ? assert(T::f(x, y) == T::f(y, x));
}

// R2 · an impl's proof fn changes the GOAL LIST: `impl Combine for Circ` must give every proof fn
// of the trait a body, and each body's goal is that law's ensures with Self meaning Circ. The
// ensures are not written again in the impl. Inside the impl, Circ's spec fn bodies are known,
// so the goal becomes plain arithmetic about products. Verus does not prove these by itself
// (x * (y + 1), and x * (zero() + 1) with zero() unfolded inside the product): each law needs
// one nonlinear step.
impl Combine for Circ {
    spec fn f(x: int, y: int) -> int {
        x * (y + 1) + y
    }

    spec fn zero() -> int {
        0
    }

    proof fn law_comm(x: int, y: int) {
        // ? assert(Self::f(x, y) == x * (y + 1) + y);
        assert(x * (y + 1) + y == y * (x + 1) + x) by (nonlinear_arith);  // ◀ R2
    }

    proof fn law_zero(x: int) {
        assert(x * (0 + 1) + 0 == x) by (nonlinear_arith);  // ◀ R2
    }
}

// ==== Part W ==================================================================================

// W1 · R1 twice: a third law follows from the two declared ones, for every T at once.
// f(zero(), x) is first turned around by law_comm at (zero(), x); law_zero at x then finishes.
// Neither call alone is enough.
proof fn w1_left_zero<T: Combine>(x: int)
    ensures
        T::f(T::zero(), x) == x,
{
    T::law_comm(T::zero(), x);  // ◀ W1
    T::law_zero(x);  // ◀ W1
}

} // verus!
