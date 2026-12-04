/* Guide for M065 (Lookup with a custom equality).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M065_custom_equality_lookup/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M065` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Key, no record ids).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, loop isolation, Vec and
v@, Option with `r matches Some(i)` / `r is None`), and E092: a generic fn whose `requires` says
the std trait's exec method obeys its vstd spec.
*/
use vstd::prelude::*;
use vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Letter is an ASCII letter code. Two letters are the same letter when they agree ignoring
// case: 'A' is 65 and 'a' is 97, and both have code % 32 == 1. PartialEqSpecImpl tells vstd what
// exec == on Letter means: eq_spec is "same letter ignoring case", and obeys_eq_spec() == true
// promises that the exec eq returns exactly that.
pub struct Letter {
    pub code: u8,
}

impl PartialEqSpecImpl for Letter {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Letter) -> bool {
        self.code % 32 == other.code % 32
    }
}

// ==== Part R ==================================================================================

// R1 · `impl PartialEq for S` on a type with a PartialEqSpecImpl changes the GOAL LIST: vstd gives
// PartialEq::eq the ensures `Self::obeys_eq_spec() ==> r == self.eq_spec(other)`, so with
// obeys_eq_spec() true the body must return exactly eq_spec, with S's bodies put in. The impl
// restates no contract, and a failure points into vstd (std_specs/cmp.rs) and at the end of
// eq's body. The probe compares codes exactly: too strict, since exec 'A' == 'a' must be true.
impl PartialEq for Letter {
    fn eq(&self, other: &Letter) -> bool {
        // ? return self.code == other.code;
        self.code % 32 == other.code % 32
    }
}

// R2 · exec `a == b` on a generic `T: PartialEq` changes the CONTEXT: the call's ensures gives
// `T::obeys_eq_spec() ==> r == a.eq_spec(&b)`. With obeys_eq_spec() in the `requires`, r is
// a.eq_spec(&b); without it, r is a bool with no known meaning. a.eq_spec(&b) is a fact about a
// in the first place: for a generic T vstd knows no law of eq_spec, not even symmetry, so
// `b == a` gives b.eq_spec(&a), a different fact.
fn r2_same<T: PartialEq>(a: &T, b: &T) -> (r: bool)
    requires
        T::obeys_eq_spec(),  // ◀ R2
    ensures
        r == a.eq_spec(b),
{
    // ? assert(a.eq_spec(b) == b.eq_spec(a));
    // ? assert(a.eq_spec(a));
    // ? return *b == *a;
    *a == *b
}

// R3 · `return Some(i);` inside a `for` loop changes the GOAL LIST: at that exit the ensures must
// hold, from the branch condition and the invariant. The None at the end is proved from the
// invariant at i = v.len(), so the invariant says "no position before i is a hit".
fn r3_first_odd(v: &Vec<u64>) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < v.len() && v[i as int] % 2 == 1,
        r is None ==> forall|i: int| 0 <= i < v.len() ==> v[i] % 2 == 0,
{
    for i in 0..v.len()
        invariant
            forall|j: int| 0 <= j < i ==> v[j] % 2 == 0,  // ◀ R3
    {
        if v[i] % 2 == 1 {
            return Some(i);  // ◀ R3
        }
    }
    None
}

// R4 · exec == on a CONCRETE type changes the CONTEXT: Letter's PartialEqSpecImpl bodies are
// known, so obeys_eq_spec() is true and eq_spec unfolds to a.code % 32 == b.code % 32 by
// itself. eq_spec-equal is not spec ==: 'A' and 'a' are eq_spec-equal, and they are different
// values. To name eq_spec on a concrete type in a proof, write PartialEqSpec::eq_spec(&a, &b):
// the method form a.eq_spec(&b) is ambiguous there (both imported traits have an eq_spec), and
// rustc stops with E0034 "multiple applicable items in scope".
fn r4_case_blind() -> (r: bool)
    ensures
        r,
{
    let a = Letter { code: 65 };
    let b = Letter { code: 97 };
    // ? assert(<Letter as PartialEqSpec>::obeys_eq_spec());
    // ? assert(PartialEqSpec::eq_spec(&a, &b));
    // ? assert(a.eq_spec(&b));
    // ? assert(a == b);
    a == b
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 for a generic T: are all elements of v eq_spec-equal to x? A loop returns false at
// the first element that is not.
//   invariant: T::obeys_eq_spec(), restated (loop isolation: inside the loop the `requires` is not
//   known, and without it each == result is unconstrained); every element before i is
//   eq_spec-equal to x. Keep v[i] on the left of ==.
fn w1_all_same<T: PartialEq>(v: &Vec<T>, x: &T) -> (b: bool)
    requires
        T::obeys_eq_spec(),
    ensures
        b <==> forall|j: int| 0 <= j < v.len() ==> v[j].eq_spec(x),
{
    for i in 0..v.len()
        invariant
            T::obeys_eq_spec(),  // ◀ W1
            forall|j: int| 0 <= j < i ==> v[j].eq_spec(x),  // ◀ W1
    {
        // ? if !(*x == v[i]) { return false; }
        if !(v[i] == *x) {
            return false;
        }
    }
    true
}

// W2 · R4 with W1: is every letter of v an 'a', in either case? One call with a probe letter.
// w1_all_same's ensures talks about v[j].eq_spec(&a); for Letter that unfolds to
// v[j].code % 32 == 1, the ensures here. The probe's case does not matter: 'a' works as well as
// 'A'. Another letter does not.
fn w2_all_a(v: &Vec<Letter>) -> (b: bool)
    ensures
        b <==> forall|j: int| 0 <= j < v.len() ==> v[j].code % 32 == 1,
{
    let a = Letter { code: 65 };
    // ? let a = Letter { code: 97 };
    // ? let a = Letter { code: 66 };
    let b = w1_all_same(v, &a);
    // ? assert(b ==> forall|j: int| 0 <= j < v.len() ==> v[j] == a);
    b
}

} // verus!
