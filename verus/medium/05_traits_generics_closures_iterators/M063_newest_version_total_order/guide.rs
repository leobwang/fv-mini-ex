/* Guide for M063 (Newest version via a total-order trait).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M063_newest_version_total_order/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M063` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no TotalOrder, no Version).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, Vec and v@, spec fn,
proof fn, proof { } blocks, assert forall … implies … by { }), and M061/M062: a trait with spec
fns and method contracts, impl Trait for S, a generic fn over T: Trait.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A trait Rank: below(a, b) ("a ranks at or below b") is a spec fn with no body. The trait's
// proof fns are its LAWS: every impl must prove them, and generic code calls them as lemmas.
// below_exec is the exec test of below. Clock (below, after Part R's generic entries)
// implements Rank by comparing hours, then minutes.
trait Rank: Sized {
    spec fn below(self, o: Self) -> bool;

    proof fn below_self(a: Self)
        ensures
            a.below(a),
    ;

    proof fn below_chain(a: Self, b: Self, c: Self)
        requires
            a.below(b),
            b.below(c),
        ensures
            a.below(c),
    ;

    proof fn below_either(a: Self, b: Self)
        ensures
            a.below(b) || b.below(a),
    ;

    fn below_exec(&self, o: &Self) -> (r: bool)
        ensures
            r == self.below(*o),
    ;
}

// ==== Part R ==================================================================================

// R1 · a law call `T::below_self(a);` inside `proof { }` changes the CONTEXT: afterwards the
// law's ensures at a is known. In a fn generic over T: Rank, below has no body, so without a
// law call nothing at all is known about it, not even a.below(a). Arguments of a law are spec
// values, and a spec index is an int: with k: usize, write v[k as int], not &v[k] or v[k].
fn r1_self<T: Rank>(a: T)
    ensures
        a.below(a),
{
    // ? assert(a.below(a));
    proof {
        T::below_self(a);  // ◀ R1
    }
}

// R2 · the exec test in an `if`, `if a.below_exec(&b)`, changes the CONTEXT: by below_exec's
// ensures, the then branch knows a.below(b) and the else branch knows !a.below(b). Here the
// requires supply the rest; R4 shows how a law does it.
fn r2_upper<T: Rank + Copy>(a: T, b: T) -> (r: T)
    requires
        a.below(a),
        b.below(b),
        a.below(b) || b.below(a),
    ensures
        a.below(r),
        b.below(r),
{
    let mut r = a;
    if a.below_exec(&b) {
        // ? assert(a.below(b));
        r = b;  // ◀ R2
    } else {
        // ? assert(!a.below(b));
    }
    r
}

// R3 · a law with `requires`, called inside `assert forall|j| P(j) implies Q(j) by { … }`,
// changes the CONTEXT: the block proves Q(j) for an arbitrary j that satisfies P(j), with one law
// call at that j, and afterwards Q holds for every such j. The law's requires at j (here
// v[j].below(m) and m.below(c)) are goals at the call, met by the function's requires.
fn r3_all_below<T: Rank + Copy>(v: &Vec<T>, m: T, c: T)
    requires
        forall|j: int| 0 <= j < v.len() ==> v[j].below(m),
        m.below(c),
    ensures
        forall|j: int| 0 <= j < v.len() ==> v[j].below(c),
{
    proof {
        // ? T::below_chain(v[0], m, c);
        assert forall|j: int| 0 <= j < v.len() implies v[j].below(c) by {
            T::below_chain(v[j], m, c);  // ◀ R3
        }
    }
}

// R4 · a law with a disjunction, `T::below_either(a, b);`, changes the CONTEXT: it gives
// a.below(b) || b.below(a). Where !a.below(b) is known (the else branch of R2's test), that is
// b.below(a): the exec test answers one way, the law supplies the other.
fn r4_flip<T: Rank>(a: T, b: T)
    requires
        !a.below(b),
    ensures
        b.below(a),
{
    // ? assert(b.below(a));
    proof {
        T::below_either(a, b);  // ◀ R4
    }
}

// R5 · an impl of the trait changes the GOAL LIST: each law becomes a goal for Clock, the
// trait's ensures with Clock's body of below put in, and the trait's requires are known inside
// it. The impl writes no contract. For a comparison of integer fields with no recursion, Verus
// proves the laws with empty bodies. Change the relation, and a law fails, pointing at its
// ensures in the trait.
// R6 · below_exec's body changes the GOAL: it must return exactly below. For a field-by-field
// (lexicographic) comparison, write one early `return` per field that decides: when the hours
// differ, they decide; only on equal hours do the minutes.
struct Clock {
    h: u8,
    m: u8,
}

impl Rank for Clock {
    spec fn below(self, o: Self) -> bool {
        self.h < o.h || (self.h == o.h && self.m <= o.m)
        // ? || self.m < o.m
    }

    proof fn below_self(a: Self) {
    }

    proof fn below_chain(a: Self, b: Self, c: Self) {
        // ? assert(a.h <= c.h);
    }

    proof fn below_either(a: Self, b: Self) {
    }

    fn below_exec(&self, o: &Self) -> (r: bool) {
        if self.h != o.h {
            return self.h < o.h;  // ◀ R6
        }
        self.m <= o.m
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: m is at or above every element of v; return a value r at or above
// every element, m and a new value x.
//   test m against x with below_exec (R2);
//   x is the new top: every v[j] is below x by below_chain through m, in an assert forall (R3),
//   and x is below itself (R1);
//   m stays: below_exec said only !m.below(x); below_either makes it x.below(m) (R4), and m is
//   below itself (R1).
fn w1_raise<T: Rank + Copy>(v: &Vec<T>, m: T, x: T) -> (r: T)
    requires
        forall|j: int| 0 <= j < v.len() ==> v[j].below(m),
    ensures
        forall|j: int| 0 <= j < v.len() ==> v[j].below(r),
        m.below(r),
        x.below(r),
{
    if m.below_exec(&x) {
        proof {
            assert forall|j: int| 0 <= j < v.len() implies v[j].below(x) by {
                T::below_chain(v[j], m, x);  // ◀ W1
            }
            T::below_self(x);  // ◀ W1
        }
        x
    } else {
        proof {
            T::below_either(m, x);  // ◀ W1
            T::below_self(m);  // ◀ W1
        }
        m
    }
}

} // verus!
