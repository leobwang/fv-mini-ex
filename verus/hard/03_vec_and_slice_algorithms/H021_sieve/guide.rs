/* Guide for H021 (Sieve of Eratosthenes).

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
  - From a terminal: `tools/check-file verus/hard/03_vec_and_slice_algorithms/H021_sieve/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H021` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (perfect squares, not divisors).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, usize, Vec and v@,
Vec::push, spec fn, proof fn, lemma calls in proof blocks, assert forall ... implies ... by).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// is_square(m): m is a perfect square, k * k == m for some integer k. Like a divisibility spec it
// is an `exists` whose body is a product, and `#[trigger] (k * k)` says which terms make the
// verifier think of it.
pub open spec fn is_square(m: int) -> bool {
    exists|k: int| #[trigger] (k * k) == m
}

// A square is never negative. The verifier does no nonlinear arithmetic by itself (R2), so even
// this needs one nonlinear_arith step.
proof fn lemma_sq_nonneg(k: int)
    ensures
        k * k >= 0,
{
    assert(k * k >= 0) by (nonlinear_arith);
}

// ==== Part R ==================================================================================

// R1 · `let k = choose|k: int| P(k);` changes the CONTEXT: when `exists|k| P(k)` is known, k is a
// value with P(k). An exists in the context is a fact about SOME value the proof cannot name; choose
// gives it a name, so a lemma (or a nonlinear_arith requires) can be applied to it. P may be any
// predicate whose exists is known, also the negation of a forall: from
// `!(forall|d| A(d) ==> !B(d))` you can choose `A(d) && B(d)`.
proof fn r1_choose(m: int)
    requires
        is_square(m),
    ensures
        m >= 0,
{
    // ? assert(m >= 0);
    let k = choose|k: int| #[trigger] (k * k) == m;
    // ? assert(k * k == m);
    lemma_sq_nonneg(k);  // ◀ R1
}

// R2 · `assert(F) by (nonlinear_arith) requires A, B;` changes the GOAL: F is proved with
// nonlinear reasoning (products of variables), from A and B ONLY. The ordinary solver treats
// a * b like an unknown function, so plain `assert(F);` fails; and nonlinear_arith without the
// requires does not see the function's own requires.
proof fn r2_nonlinear(a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        a * a <= b * b,
{
    // ? assert(a * a <= b * b);
    // ? assert(a * a <= b * b) by (nonlinear_arith);
    assert(a * a <= b * b) by (nonlinear_arith) requires 0 <= a <= b;  // ◀ R2
}

// R3 · an `exists` GOAL is proved by a term that matches its trigger. To prove is_square(m), a
// term `w * w` with w * w == m must be in the context: an assert that mentions it is enough. The
// verifier never invents the witness w by itself.
proof fn r3_witness()
    ensures
        is_square(9),
{
    // ? assert(is_square(9));
    assert(3 * 3 == 9);  // ◀ R3
}

// R4 · `!exists` is a forall: `!is_square(m)` means every k has k * k != m. Prove it with
// `assert forall|k: int| #[trigger] (k * k) != m by { … }`, which changes the CONTEXT. Its trigger
// is the exists's trigger term, so a supposed witness k with k * k == m would match it.
proof fn r4_not_exists()
    ensures
        !is_square(-1),
{
    // ? assert forall|k: int| #[trigger] (k * k) != -1 by { }
    assert forall|k: int| #[trigger] (k * k) != -1 by { lemma_sq_nonneg(k); }  // ◀ R4
}

// R5 · a ghost loop counter, `let ghost mut t: int = 0;` updated by `proof { t = t + 1; }`,
// changes the GOAL LIST: an invariant may then mention t (here s == t * t), although no exec
// variable holds it. Ghost code is erased when the program runs; it costs nothing. t is also the
// witness that s is a square (R3).
fn r5_ghost_counter(n: u64) -> (s: u64)
    requires
        n <= 1_000_000,
    ensures
        s <= n,
        is_square(s as int),
{
    let mut s: u64 = 0;
    let mut d: u64 = 1;
    let ghost mut t: int = 0;
    while d <= n - s
        invariant
            n <= 1_000_000,
            s <= n,
            s == t * t,  // ◀ R5
            d == 2 * t + 1,
            t >= 0,
        decreases n - s,
    {
        assert((t + 1) * (t + 1) == t * t + 2 * t + 1) by (nonlinear_arith);  // ◀ R5
        s = s + d;
        d = d + 2;
        proof { t = t + 1; }  // ◀ R5
    }
    // ? assert(is_square(s as int));
    s
}

// R6 · `v.set(j, x);` on a `&mut Vec` changes the CONTEXT: afterwards v@ == (v@ before).update(j, x),
// so v[j] == x and every other entry is unchanged; it requires j < v.len(). In a function with a
// `&mut v` parameter, `old(v)` is v at the start and `final(v)` in the ensures is v at the end.
fn r6_set(v: &mut Vec<bool>, j: usize)
    requires
        j < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        !final(v)[j as int],
        forall|m: int| 0 <= m < old(v).len() && m != j ==> final(v)[m] == old(v)[m],
{
    // ? assert(!v[j as int]);
    v.set(j, false);  // ◀ R6
    // ? assert(v@ == old(v)@.update(j as int, false));
}

// R7 · `#[trigger]` picks the term that makes the verifier use a forall. With `#[trigger] v[m]` it
// instantiates `forall|m| … ==> v[m] == F(m)` at every m for which some v[m] occurs (reading v[i]
// in code, a requires about v[i]). Without it Verus picks a trigger itself, here F(m), and a fact
// about v[i] alone never brings in F(i). On its own line, `#[trigger]` is a toggleable step.
proof fn r7_trigger(v: Seq<bool>, i: int)
    requires
        0 <= i < v.len(),
        v[i],
        forall|m: int| 0 <= m < v.len() ==>
            #[trigger]  // ◀ R7
            v[m] == is_square(m),
    ensures
        exists|k: int| #[trigger] (k * k) == i,
{
    // ? assert(is_square(i));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: a product of two squares is a square. Choose both roots (R1); one
//   nonlinear_arith step with the two choose facts as requires (R2) proves the product equation,
//   and its term (x * y) * (x * y) is the witness the exists goal needs (R3).
proof fn w1_square_mul(a: int, b: int)
    requires
        is_square(a),
        is_square(b),
    ensures
        is_square(a * b),
{
    let x = choose|k: int| #[trigger] (k * k) == a;
    let y = choose|k: int| #[trigger] (k * k) == b;
    // ? assert((x * y) * (x * y) == a * b);
    assert((x * y) * (x * y) == a * b) by (nonlinear_arith) requires x * x == a, y * y == b;  // ◀ W1
}

// W2 · R2 + R4: no square lies strictly between t * t and (t + 1) * (t + 1). Prove the forall
//   for one k at a time (R4), splitting on where k lies, with one nonlinear_arith step per case (R2).
proof fn w2_between(t: int, m: int)
    requires
        0 <= t,
        t * t < m < (t + 1) * (t + 1),
    ensures
        !is_square(m),
{
    assert forall|k: int| #[trigger] (k * k) != m by {
        if -t <= k <= t {
            assert(k * k <= t * t) by (nonlinear_arith) requires -t <= k <= t;  // ◀ W2
        } else {
            assert(k * k >= (t + 1) * (t + 1)) by (nonlinear_arith) requires k > t || k < -t, t >= 0;  // ◀ W2
        }
    }
}

// W3 · R5 + R6 + R7 + W2: clear every square entry of v. s runs through 0, 1, 4, 9, … by adding
//   d = 1, 3, 5, …; the ghost t is the root of s (R5). invariant: what is cleared so far,
//   `v[m] == (old(v)[m] && !(m < s && is_square(m)))`, triggered on v[m] (R7). In the body: set
//   v[s] (R6); s itself is a square (R3, the witness t * t is in the invariant) and nothing between
//   s and the next square is one (W2, for every m at once with assert forall).
fn w3_clear_squares(v: &mut Vec<bool>)
    requires
        old(v).len() <= 1_000_000,
    ensures
        final(v).len() == old(v).len(),
        forall|m: int| 0 <= m < old(v).len() ==> #[trigger] final(v)[m] == (old(v)[m] && !is_square(m)),
{
    let mut s: usize = 0;
    let mut d: usize = 1;
    let ghost mut t: int = 0;
    while s < v.len()
        invariant
            v.len() == old(v).len(),
            old(v).len() <= 1_000_000,
            s == t * t,  // ◀ W3
            d == 2 * t + 1,
            0 <= t <= s,
            d <= 2 * s + 1,
            forall|m: int| 0 <= m < v.len() ==> #[trigger] v[m] == (old(v)[m] && !(m < s && is_square(m))),  // ◀ W3
        decreases v.len() - t,
    {
        v.set(s, false);  // ◀ W3
        assert((t + 1) * (t + 1) == t * t + 2 * t + 1) by (nonlinear_arith);  // ◀ W3
        assert forall|m: int| s < m < s + d implies !is_square(m) by { w2_between(t, m); }  // ◀ W3
        s = s + d;
        d = d + 2;
        proof { t = t + 1; }  // ◀ W3
    }
}

} // verus!
