/* Guide for H150 (Exact segment intersection, collinear cases included).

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
  - From a terminal: `tools/check-file verus/hard/22_robot_control_software/H150_segment_intersection_exact/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H150` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no points, no segments).
Assumed: Verus basics (fn, proof fn, spec fn, requires/ensures, proof blocks, tuples, enums), and
from E147: i32 -> i64 widening, the sign of a cross product, `by (nonlinear_arith) requires`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pays: i coins of value a and j coins of value b make exactly `total`. can_pay: some i, j do.
pub open spec fn pays(a: int, b: int, total: int, i: int, j: int) -> bool {
    i >= 0 && j >= 0 && i * a + j * b == total
}

pub open spec fn can_pay(a: int, b: int, total: int) -> bool {
    exists|i: int, j: int| #[trigger] pays(a, b, total, i, j)
}

// Two conveyor belts move u and v mm per tick (negative: backwards). They meet when the first,
// after m ticks, and the second, after n ticks, have moved the same distance (m and n positive).
pub open spec fn meets(u: int, v: int, m: int, n: int) -> bool {
    m > 0 && n > 0 && m * u == n * v
}

pub open spec fn can_meet(u: int, v: int) -> bool {
    exists|m: int, n: int| #[trigger] meets(u, v, m, n)
}

// Which way one belt moves.
pub enum Way {
    Fwd,
    Back,
    Still,
}

fn way(v: i32) -> (w: Way)
    ensures
        w is Fwd <==> v > 0,
        w is Back <==> v < 0,
{
    if v > 0 {
        Way::Fwd
    } else if v < 0 {
        Way::Back
    } else {
        Way::Still
    }
}

// ==== Part R ==================================================================================

// R1 · `assert(P(w));` changes the GOAL `exists|x| #[trigger] P(x)`: the verifier does not search
// for a witness. It uses one only when P(w) itself is in the context, so say it. The body of P at
// w is what must be true, and the assert proves it.
proof fn r1_witness(a: int, b: int)
    ensures
        can_pay(a, b, 2 * a + b),
{
    // ? assert(2 * a + 1 * b == 2 * a + b);
    // ? assert(can_pay(a, b, 2 * a + b));
    // ? assert(pays(a, b, 2 * a + b, 1, 1));
    assert(pays(a, b, 2 * a + b, 2, 1));  // ◀ R1
}

// R2 · an identity between products changes the CONTEXT only when it is asserted
// `by (nonlinear_arith)`: the default solver neither multiplies out nor regroups. Stage it: give
// each sum a name (q), let `requires` hold only the equations that the step uses, one small step
// per assert, and let the default solver chain the results (that part is linear).
// Here q items are packed as t boxes of c items and r boxes of d items, each item costs a.
proof fn r2_stages(a: int, t: int, c: int, r: int, d: int, q: int)
    requires
        q == t * c + r * d,
    ensures
        a * q == t * (a * c) + r * (a * d),
{
    // ? assert(a * q == a * (t * c) + a * (r * d));
    assert(a * q == a * (t * c) + a * (r * d)) by (nonlinear_arith) requires q == t * c + r * d;  // ◀ R2
    // ? assert(a * (t * c) == t * (a * c));
    assert(a * (t * c) == t * (a * c)) by (nonlinear_arith);  // ◀ R2
    assert(a * (r * d) == r * (a * d)) by (nonlinear_arith);  // ◀ R2
}

// R3 · `-k * x` changes the GOAL: to the default solver, the product of -k and x has nothing to do
// with the product of k and x. When an equation must be negated on both sides (to make a factor
// positive), state the negated equation as its own nonlinear_arith step.
proof fn r3_negate(k: int, x: int, t: int, u: int, y: int)
    requires
        k * x + t * u == k * y,
    ensures
        -k * x + -t * u == -k * y,
{
    // ? assert(-k * x == -(k * x));
    // ? assert(-(k * x + t * u) == -(k * y));
    assert(-k * x + -t * u == -k * y) by (nonlinear_arith) requires k * x + t * u == k * y;  // ◀ R3
}

// R4 · `assert(a <= b) by (nonlinear_arith) requires k > 0, k * a <= k * b;` changes the CONTEXT:
// it cancels a positive factor. The default solver sees k * a and k * b as two unrelated numbers,
// so it knows how THEY compare and nothing about a and b. The sign of k belongs in the list.
proof fn r4_cancel(k: int, a: int, b: int, m: int)
    requires
        k > 0,
        k * a <= m <= k * b,
    ensures
        a <= b,
{
    // ? assert(k * a <= k * b);
    // ? assert(a <= b) by (nonlinear_arith) requires k * a <= k * b;
    assert(a <= b) by (nonlinear_arith) requires k > 0, k * a <= k * b;  // ◀ R4
}

// The same idea builds a bound: multiply two inequalities whose sides are not negative. Here k litres
// of paint cost m: n of them are of the kind that costs b per litre, the others cost a.
proof fn r4_part_way(k: int, n: int, a: int, b: int, m: int)
    requires
        0 <= n <= k,
        a <= b,
        m == k * a + n * (b - a),
    ensures
        k * a <= m <= k * b,
{
    // ? assert(k * a <= m);
    assert(0 <= n * (b - a) <= k * (b - a)) by (nonlinear_arith) requires 0 <= n <= k, a <= b;  // ◀ R4
    // ? assert(m <= k * b);
    assert(k * (b - a) == k * b - k * a) by (nonlinear_arith);  // ◀ R4
}

// R5 · the sign of a factor changes the CONTEXT the same way: from an equation between products
// with positive weights, nonlinear_arith reads off how the signs of the other factors go together.
proof fn r5_signs(m: int, n: int, u: int, v: int)
    requires
        m > 0,
        n > 0,
        m * u == n * v,
        u > 0,
    ensures
        v > 0,
{
    // ? assert(v > 0);
    assert(v > 0) by (nonlinear_arith) requires m > 0, n > 0, m * u == n * v, u > 0;  // ◀ R5
}

// R6 · `let (i, j) = choose|i: int, j: int| #[trigger] P(i, j);` changes the CONTEXT: when the
// `exists` is known, P holds for the chosen pair, and its body with it. To prove another `exists`,
// rebuild a witness from the pair (R1). Here: the order of the two coin values does not matter.
proof fn r6_swap(a: int, b: int, total: int)
    requires
        can_pay(a, b, total),
    ensures
        can_pay(b, a, total),
{
    let (i, j) = choose|i: int, j: int| #[trigger] pays(a, b, total, i, j);
    // ? assert(i * a + j * b == total);
    // ? assert(can_pay(b, a, total));
    assert(pays(b, a, total, j, i));  // ◀ R6
}

// R7 · calling a lemma with its arguments EXCHANGED changes the CONTEXT: a case that mirrors one
// already proved needs no second proof. Call the first case's lemma on the exchanged arguments,
// then turn its conclusion back with the symmetry lemma (R6).
proof fn r7_first(a: int, b: int, n: int)
    requires
        n >= 0,
    ensures
        can_pay(a, b, n * a),
{
    assert(pays(a, b, n * a, n, 0));
}

proof fn r7_second(a: int, b: int, n: int)
    requires
        n >= 0,
    ensures
        can_pay(a, b, n * b),
{
    // ? r7_first(a, b, n);
    r7_first(b, a, n);  // ◀ R7
    // ? assert(can_pay(a, b, n * b));
    r6_swap(b, a, n * b);  // ◀ R7
}

// R8 · `if P { … }` in a proof changes the GOAL of a negative claim: to show !P, open a branch
// where P is known and derive something impossible there. After the `if`, only the case !P is left.
proof fn r8_refute(u: int, v: int)
    requires
        u > 0,
        v <= 0,
    ensures
        !can_meet(u, v),
{
    // ? assert(!can_meet(u, v));
    if can_meet(u, v) {
        let (m, n) = choose|m: int, n: int| #[trigger] meets(u, v, m, n);
        r5_signs(m, n, u, v);  // ◀ R8
        // ? assert(false);
    }
}

// R9 · `match (f(x), g(y)) { (A, B) | (B, A) => …, _ => … }` changes the CONTEXT per arm: each arm
// knows which variants the two calls returned, so also what their ensures say about them.
fn r9_against(u: i32, v: i32) -> (r: bool)
    ensures
        r <==> (u > 0 && v < 0) || (u < 0 && v > 0),
{
    match (way(u), way(v)) {
        (Way::Fwd, Way::Back)
        | (Way::Back, Way::Fwd)  // ◀ R9
        => true,
        _ => false,
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R5 + R6 + R8 + R9: an exact test for an `exists`. The exec part only looks at
// signs. The proof has two halves. r true: a witness for each way of being true, with the sign
// turned so that both weights are positive. r false: assume can_meet and contradict it.
proof fn w1_same_way(u: int, v: int)
    requires
        can_meet(u, v),
    ensures
        u > 0 <==> v > 0,
        u < 0 <==> v < 0,
{
    let (m, n) = choose|m: int, n: int| #[trigger] meets(u, v, m, n);
    assert((u > 0 <==> v > 0) && (u < 0 <==> v < 0)) by (nonlinear_arith) requires m > 0, n > 0, m * u == n * v;  // ◀ W1
}

fn w1_can_meet(u: i32, v: i32) -> (r: bool)
    ensures
        r <==> can_meet(u as int, v as int),
{
    let r = match (way(u), way(v)) {
        (Way::Fwd, Way::Fwd) | (Way::Back, Way::Back) | (Way::Still, Way::Still) => true,
        _ => false,
    };
    proof {
        if can_meet(u as int, v as int) {
            w1_same_way(u as int, v as int);  // ◀ W1
        } else if u > 0 && v > 0 {
            assert(meets(u as int, v as int, v as int, u as int));  // ◀ W1
        } else if u < 0 && v < 0 {
            // ? assert(meets(u as int, v as int, v as int, u as int));
            assert(-v * u == -u * v) by (nonlinear_arith);  // ◀ W1
            assert(meets(u as int, v as int, -v, -u));  // ◀ W1
        } else if u == 0 && v == 0 {
            assert(meets(u as int, v as int, 1, 1));  // ◀ W1
        }
    }
    r
}

// W2 · R2 + R4: eliminate an unknown. Two linear equations in x and y; multiply the first by b2,
// the second by b1 and subtract: y is gone. If the right sides cancel too and the remaining factor
// of x is positive, then x is 0.
proof fn w2_eliminate(a1: int, b1: int, c1: int, a2: int, b2: int, c2: int, x: int, y: int)
    requires
        a1 * x + b1 * y == c1,
        a2 * x + b2 * y == c2,
        c1 * b2 == c2 * b1,
        a1 * b2 - a2 * b1 > 0,
    ensures
        x == 0,
{
    let k = a1 * b2 - a2 * b1;
    // ? assert(k * x == c1 * b2 - c2 * b1);
    assert(k * x == c1 * b2 - c2 * b1) by (nonlinear_arith) requires k == a1 * b2 - a2 * b1, a1 * x + b1 * y == c1, a2 * x + b2 * y == c2;  // ◀ W2
    assert(k * x == 0);
    // ? assert(x == 0);
    assert(x == 0) by (nonlinear_arith) requires k > 0, k * x == 0;  // ◀ W2
}

} // verus!
