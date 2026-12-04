/* Guide for M197 (Symmetric int8 quantization).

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
  - From a terminal: `tools/check-file verus/medium/16_ml_llm_systems/M197_int8_quantize_round/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M197` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it. (A copy saved outside
    the problem folders also works: `./check --scratch <file>` verifies it with the learner's
    settings and no spec check, and tools/check-file does that for any other .rs file.)
  - `./check -v verus M197` checks problem.rs and prints its whole output. Plain `./check` keeps
    only the last lines, and hides the trigger notes that Verus prints for the foralls.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (tiles of width w covering a
wall of length len, and stock changes capped at 100 per shelf; nothing is rounded to nearest).
Assumed: Verus basics (fn, requires/ensures, for loops with invariants, i32/i8, Vec and v@, push,
spec fn, proof fn, proof blocks, if/else), and that for a divisor d >= 1 the verifier knows
0 <= x % d < d by itself.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Lengths in millimetres: a wall of length len, covered by tiles of width w. A signed offset d
// is a position left (d < 0) or right (d > 0) of a mark. A shelf holds at most 100 items.

// ==== Part R ==================================================================================

// R1 · unary `-d` on i32 adds an OVERFLOW goal that fails only at i32::MIN (-2^31, whose negation
// is 2^31, one above i32::MAX). A lower bound on d in `requires` closes it, and then the sign split
// `if d < 0 { -d } else { d }` is |d| with no overflow.
fn r1_distance(d: i32) -> (a: i32)
    requires
        -1_000_000 <= d,  // ◀ R1
    ensures
        a >= 0,
        a == d || a == -d,
{
    if d < 0 { -d } else { d }
}

// R2 · exec `/` on i32 truncates toward zero (exec -7 / 2 is -3), while `/` in spec code is floor
// division (spec -7 / 2 is -4). On n >= 0 and w >= 1 the two agree, so `ensures k == n / w`
// holds for the exec `n / w`. Without n >= 0 it does not.
fn r2_div(n: i32, w: i32) -> (k: i32)
    requires
        0 <= n,  // ◀ R2
        1 <= w,
    ensures
        k == n / w,
{
    // ? assert(-7 / 2 == -4);
    n / w
}

// R3 · `lemma_fundamental_div_mod(n, w)` changes the CONTEXT: afterwards n == w * (n / w) + n % w
// is known. Together with 0 <= n % w < w (known by itself) that is the floor sandwich
// w * k <= n < w * k + w for k = n / w, and from there linear arithmetic does the rest. With a
// literal divisor (w / 2) the link is known without the lemma. In exec code, call it inside
// `proof { … }` with `as int` arguments.
fn r3_sandwich(n: i32, w: i32) -> (k: i32)
    requires
        0 <= n,
        1 <= w,
    ensures
        w * k <= n,
        n < w * k + w,
{
    let k = n / w;
    // ? assert(n == w * (n / w) + n % w);
    // ? assert(0 <= n % w && n % w < w);
    // ? assert(w == 2 * (w / 2) + w % 2);
    proof {
        lemma_fundamental_div_mod(n as int, w as int);  // ◀ R3
    }
    k
}

// R4 · `assert(A0 ==> B) by (nonlinear_arith) requires A;` proves an implication: inside, A0 is
// assumed together with A, so a case condition goes on the left of `==>` and the fact holds
// afterwards wherever A0 does. Dividing an inequality by a variable (from w * k <= n < 10 * w to
// k < 10) is nonlinear. The function's `requires` are NOT visible inside: restate them in A.
// A0, B and A may use exec variables (i32) beside int terms: each counts as a number in its range.
proof fn r4_divide_out(k: int, w: int, n: int)
    requires
        w >= 1,
        w * k <= n,
    ensures
        n < 10 * w ==> k < 10,
{
    // ? assert(n < 10 * w ==> k < 10);
    // ? assert(n < 10 * w ==> k < 10) by (nonlinear_arith);
    assert(n < 10 * w ==> k < 10) by (nonlinear_arith) requires w >= 1, w * k <= n;  // ◀ R4
}

// R5 · the narrowing cast `m as i8` equals m only where m is known to fit in -128..=127; elsewhere
// its value is unknown (Verus notes "value may be out of range of the target type"). Clamp first,
// then cast: after the clamp the cast is exact.
fn r5_cap(m: i32) -> (r: i8)
    requires
        m >= 0,
    ensures
        r <= 100,
        m <= 100 ==> r == m,
{
    if m > 100 { return 100; }  // ◀ R5
    // ? assert(m as i8 == m);
    m as i8
}

// R6 · the solver does not move a minus sign out of a product: (-c) * w == -(c * w) is unknown
// until a nonlinear assert (no `requires` needed) states it. Then facts about c * w carry over to
// (-c) * w by linear arithmetic.
proof fn r6_mirror(c: int, w: int, n: int)
    requires
        n == c * w + 3,
    ensures
        -n == (-c) * w - 3,
{
    // ? assert((-c) * w == -(c * w));
    assert((-c) * w == -(c * w)) by (nonlinear_arith);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: the number of tiles of width w that cover a wall of length len, a ceiling
// division by an offset: n = (len + w - 1) / w. The lemma on the dividend gives the sandwich, the
// two linear postconditions follow, and the implication needs one nonlinear assert.
fn w1_tiles(len: i32, w: i32) -> (n: i32)
    requires
        0 <= len,
        len <= 1_000_000,
        1 <= w,
        w <= 1000,
    ensures
        len <= w * n,
        w * n < len + w,
        len <= 50 * w ==> n <= 50,
{
    let n = (len + w - 1) / w;
    proof {
        // without it: "requires not satisfied" on the assert below (R3; cheatsheet W1)
        lemma_fundamental_div_mod((len + w - 1) as int, w as int);
    }
    // ? assert(len <= 50 * w ==> n <= 50);
    assert(len <= 50 * w ==> n <= 50) by (nonlinear_arith) requires w * n <= len + w - 1, w >= 1;  // ◀ W1
    n
}

// W2 · R1 + R5 + a push loop: cap the size of every stock change at 100, one shelf per entry.
// w2_cap_one is the helper; w2_cap_all calls it on every entry. The helper's `requires` are goals
// at the call, and inside the loop the function's `requires` are not known, so the loop restates
// them. The helper's `ensures` at v[i] keep the "every entry pushed so far" invariant.
fn w2_cap_one(d: i32) -> (r: i8)
    requires
        -1_000_000 <= d,
    ensures
        0 <= r && r <= 100,
{
    let a = if d < 0 { -d } else { d };
    if a > 100 { 100 } else { a as i8 }
}

fn w2_cap_all(v: &Vec<i32>) -> (out: Vec<i8>)
    requires
        forall|i: int| 0 <= i < v.len() ==> -1_000_000 <= v[i],
    ensures
        out.len() == v.len(),
        forall|i: int| 0 <= i < v.len() ==> 0 <= out[i] && out[i] <= 100,
{
    let mut out: Vec<i8> = Vec::new();
    for i in 0..v.len()
        invariant
            forall|i: int| 0 <= i < v.len() ==> -1_000_000 <= v[i],  // ◀ W2
            out.len() == i,
            forall|k: int| 0 <= k < i ==> 0 <= out[k] && out[k] <= 100,  // ◀ W2
    {
        let r = w2_cap_one(v[i]);
        out.push(r);
    }
    out
}

} // verus!
