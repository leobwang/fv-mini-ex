/* Guide for M132 (Ripple-carry adder at any width).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part the
    verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M132_ripple_carry_any_width/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M132` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no adders, no binary value).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, Seq and s[i], s.len(),
if/else in proofs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// ones(s) = how many bits of s are true. Like the exercise's spec fns it peels off the FIRST
// element: ones(s) is defined from ones(s.drop_first()).
pub open spec fn ones(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] { 1nat } else { 0nat }) + ones(s.drop_first()) }
}

// pow3(n) = 3^n.
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// flip(s) = (s with every bit negated, how many bits of s are false). It returns a pair and is
// built front to back: the negated first bit goes in front of the result for the tail.
pub open spec fn flip(s: Seq<bool>) -> (Seq<bool>, nat)
    decreases s.len(),
{
    if s.len() == 0 {
        (Seq::empty(), 0)
    } else {
        let (rest, z) = flip(s.drop_first());
        (seq![!s[0]] + rest, z + if s[0] { 0nat } else { 1nat })
    }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on a smaller argument is a proof by INDUCTION. The call
// `r1_ones_le(s.drop_first());` changes the CONTEXT: the fn's own `ensures` for the tail (the
// induction hypothesis) is known after it. `decreases s.len()` adds the goal that the tail is
// shorter, which `if s.len() > 0` gives. The branch with no call is the base case.
proof fn r1_ones_le(s: Seq<bool>)
    ensures
        ones(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        // ? assert(ones(s.drop_first()) <= s.drop_first().len());
        r1_ones_le(s.drop_first());  // ◀ R1
    }
}

// R2 · `let (x, y) = e;` on a pair (a tuple) changes the CONTEXT: x is e.0 and y is e.1. In proof
// code it names the parts of a spec fn's result, here the tail's result inside flip, so later
// lines can talk about them. A recursive spec fn that returns a pair unfolds one level like any
// other: flip(s) is known to be the pair built from flip(s.drop_first()).
proof fn r2_pair(s: Seq<bool>)
    requires
        s.len() > 0,
{
    let (rest, z) = flip(s.drop_first());
    // ? assert(rest == flip(s.drop_first()).0);
    // ? assert(flip(s).0 == seq![!s[0]] + rest);
    // ? assert(flip(s).1 >= z);
}

// R3 · `assert((seq![x] + s).drop_first() =~= s);` changes the CONTEXT. To unfold ones on a
// sequence built as `seq![x] + s` (x put in front of s), the verifier needs "drop the first element
// and you get s back". It does not see that by itself: `=~=` makes it compare the two sequences
// element by element (extensionality), and afterwards the unfolding reaches ones(s).
proof fn r3_front(x: bool, s: Seq<bool>)
    ensures
        ones(seq![x] + s) == (if x { 1nat } else { 0nat }) + ones(s),
{
    // ? assert((seq![x] + s)[0] == x);
    assert((seq![x] + s).drop_first() =~= s);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the GOAL. The verifier does not
// regroup and reorder a product of two unknowns: k * pow3(n) == 3 * (k * pow3(n - 1)) needs
// k * (3 * q) == 3 * (k * q) (associativity and commutativity), which it does not do by itself.
// nonlinear_arith does, but it sees ONLY its own `requires`, so the unfolding of pow3 goes there. (The unfolding itself is known: pow3(n) is mentioned and n > 0.)
proof fn r4_regroup(k: nat, n: nat)
    requires
        n > 0,
    ensures
        k * pow3(n) + 1 == 3 * (k * pow3((n - 1) as nat)) + 1,
{
    let m = (n - 1) as nat;
    // ? assert(pow3(n) == 3 * pow3(m));
    // ? assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith);
    assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith) requires pow3(n) == 3 * pow3(m);  // ◀ R4
}

// R5 · `assert(pow3(n) == 1);` changes the CONTEXT. Even when a factor's value is provable (n == 0,
// so pow3(n) unfolds to 1), the verifier does not use it inside the product k * pow3(n) by
// itself. Asserting the factor's value puts it where the arithmetic uses it. Write the factor
// exactly as it appears in the product (pow3(n), not pow3(0)): that form works every time.
// The literal form sometimes works too (here, pow3(0) in place of the step verifies), but in
// W2's base case `assert(pow3(0) == 1);` is not enough.
proof fn r5_factor(k: nat, n: nat)
    requires
        n == 0,
    ensures
        k <= k * pow3(n),
{
    // ? assert(pow3(0) == 1);
    assert(pow3(n) == 1);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: two facts about flip, by induction on s, base case first as in flip itself.
//   step: name the tail's result (R2); the induction hypothesis for the tail (R1); then drop the
//   front of the result to unfold ones on it (R3).
proof fn w1_flip(s: Seq<bool>)
    ensures
        flip(s).0.len() == s.len(),
        ones(flip(s).0) == flip(s).1,
    decreases s.len(),
{
    if s.len() == 0 {
        // base: flip(s) is (empty, 0), and both facts hold
    } else {
        let (rest, z) = flip(s.drop_first());
        w1_flip(s.drop_first());  // ◀ W1
        assert((seq![!s[0]] + rest).drop_first() =~= rest);  // ◀ W1
    }
}

// W2 · R1 + R4 + R5: k <= k * 3^n, by induction on n.
//   step: the hypothesis for n - 1 (R1), then regroup k * pow3(n) (R4);
//   base: the value of the factor pow3(n) inside the product (R5).
proof fn w2_grow(k: nat, n: nat)
    ensures
        k <= k * pow3(n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        w2_grow(k, m);  // ◀ W2
        assert(k * pow3(n) == 3 * (k * pow3(m))) by (nonlinear_arith) requires pow3(n) == 3 * pow3(m);  // ◀ W2
    } else {
        assert(pow3(n) == 1);  // ◀ W2
    }
}

} // verus!
