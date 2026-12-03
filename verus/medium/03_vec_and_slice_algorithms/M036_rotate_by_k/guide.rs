/* Guide for M036 (Rotate by k).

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
  - From a terminal: `tools/check-file verus/medium/03_vec_and_slice_algorithms/M036_rotate_by_k/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M036` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no rotation, no index i + k).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, u8/u64/usize, Vec and v@,
spec fn, proof fn, `proof { }` blocks).
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A ring of m slots, numbered 0 .. m - 1. back(p, d, m) is the slot d steps behind slot p: going
// below 0 wraps around to m - 1. In spec code `%` on int is the mathematical remainder, always in
// 0 .. m - 1 for m > 0, even when p - d is negative.
pub open spec fn back(p: int, d: int, m: int) -> int {
    (p - d) % m
}

// ==== Part R ==================================================================================

// R1 · `lemma_small_mod(x, m)` changes the CONTEXT: from x < m it gives x % m == x. The verifier
// does not know this by itself when m is a variable: `%` by a variable is outside its arithmetic.
// The lemma comes from `use vstd::arithmetic::div_mod::*;` and takes `nat` arguments, so cast with
// `as nat`. In an exec fn, call it inside `proof { … }`.
fn r1_small(x: u64, m: u64) -> (r: u64)
    requires
        x + 1 < m,
    ensures
        r == (x + 1) % (m as int),
{
    // ? assert((x + 1) % (m as int) == x + 1);
    proof { lemma_small_mod((x + 1) as nat, m as nat); }  // ◀ R1
    x + 1
}

// R2 · `lemma_add_mod_noop_right(x, y, m)` changes the CONTEXT: for m > 0 it gives
// (x + y % m) % m == (x + y) % m, so a huge y can be replaced by y % m inside a remainder.
// Here d is any u64, so `p + d` may overflow; p + d % m stays below 2 * m and cannot.
fn r2_reduce_first(p: u64, d: u64, m: u64) -> (r: u64)
    requires
        0 < m <= 1_000_000,
        p < m,
    ensures
        r == (p + d) % (m as int),
{
    // ? let bad: u64 = p + d;
    let e = d % m;
    // ? assert(e < m);
    proof { lemma_add_mod_noop_right(p as int, d as int, m as int); }  // ◀ R2
    (p + e) % m
}

// R3 · `lemma_mod_sub_multiples_vanish(b, m)` changes the CONTEXT: for m > 0 it gives
// (-m + b) % m == b % m: taking one lap (m) off b does not change its remainder. Called twice, it
// takes two laps off. The verifier reorders `-m + b` into `b - m` by itself.
proof fn r3_two_laps(b: int, m: int)
    requires
        m > 0,
    ensures
        (b - 2 * m) % m == b % m,
{
    lemma_mod_sub_multiples_vanish(b, m);  // ◀ R3
    lemma_mod_sub_multiples_vanish(b - m, m);  // ◀ R3
}

// R4 · branching before exec arithmetic changes the GOAL LIST: an exec `-` or `+` adds an overflow
// goal, but only on the path where it runs. Compare first, then compute only what fits: p - d when
// p >= d; otherwise p + (m - d), where m - d > 0 and p + (m - d) < m. Written `p + m - d`, the
// intermediate p + m can pass 255.
fn r4_back(p: u8, d: u8, m: u8) -> (r: u8)
    requires
        p < m,
        d < m,
    ensures
        r < m,
        r == if p >= d { p - d } else { p - d + m },
{
    if p >= d {
        return p - d;  // ◀ R4
    }
    // ? let bad: u8 = p + m - d;
    p + (m - d)
}

// R5 · loop isolation changes the CONTEXT inside a loop: facts about a value computed BEFORE the
// loop (h = x % 4, so h < 4) are not known in the body, even though h never changes. Restate the
// fact in the invariant.
fn r5_before(n: u32, x: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c <= 3 * n,
{
    let h = x % 4;
    // ? assert(h < 4);
    let mut c: u32 = 0;
    for i in 0..n
        invariant
            n <= 1000,
            h < 4,  // ◀ R5
            c <= 3 * i,
    {
        c = c + h;
    }
    c
}

// R6 · a loop that builds a Vec with push keeps the invariant "every entry pushed so far is right",
// `forall|j: int| 0 <= j < i ==> w[j] == F(j)`, with the length `w.len() == i`: the length says
// where the next push lands, and push leaves earlier entries unchanged. F may read another Vec at
// a computed index.
fn r6_build(v: &Vec<u64>) -> (w: Vec<u64>)
    requires
        v.len() >= 1,
    ensures
        w.len() == v.len(),
        forall|j: int| 0 <= j < v.len() ==> w[j] == v[v.len() - 1 - j],
{
    let n = v.len();
    let mut w: Vec<u64> = Vec::new();
    for i in 0..n
        invariant
            n == v.len(),
            w.len() == i,  // ◀ R6
            forall|j: int| 0 <= j < i ==> w[j] == v[n - 1 - j],  // ◀ R6
    {
        w.push(v[n - 1 - i]);
        // ? assert(w[i as int] == v[n - 1 - i]);
    }
    w
}

// ==== Part W ==================================================================================

// W1 · R4 + R1 + R3: back(p, d, m) computed without leaving u8. The exec branch is R4's; each path
//   gets one proof block saying why its value is the remainder: p - d is already below m (R1);
//   p + (m - d) is p - d plus one lap, which R3 takes off before R1 applies.
fn w1_back(p: u8, d: u8, m: u8) -> (r: u8)
    requires
        p < m,
        d < m,
    ensures
        r == back(p as int, d as int, m as int),
{
    if p >= d {
        proof { lemma_small_mod((p - d) as nat, m as nat); }  // ◀ W1
        return p - d;
    }
    proof {
        lemma_mod_sub_multiples_vanish(p - d + m, m as int);  // ◀ W1
        // ? assert((p - d) % (m as int) == p - d + m);
        lemma_small_mod((p - d + m) as nat, m as nat);  // ◀ W1
    }
    p + (m - d)
}

// W2 · R2 + R5 + R6: a new Vec w whose entries are the slots of v moved forward by d on a ring of
//   m slots, w[j] == (v[j] + d) % m, with d any u64. Reduce d before the loop (R2 in the body),
//   restate e == d % m in the invariant (R5), and keep "every entry pushed so far is right" (R6).
fn w2_shift_all(v: &Vec<u64>, d: u64, m: u64) -> (w: Vec<u64>)
    requires
        0 < m <= 1_000_000,
        forall|j: int| 0 <= j < v.len() ==> v[j] < m,
    ensures
        w.len() == v.len(),
        forall|j: int| 0 <= j < v.len() ==> w[j] == (v[j] + d) % (m as int),
{
    let e = d % m;
    let mut w: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant
            0 < m <= 1_000_000,
            forall|j: int| 0 <= j < v.len() ==> v[j] < m,
            e == d % m,  // ◀ W2
            w.len() == i,
            forall|j: int| 0 <= j < i ==> w[j] == (v[j] + d) % (m as int),  // ◀ W2
    {
        proof { lemma_add_mod_noop_right(v[i as int] as int, d as int, m as int); }  // ◀ W2
        w.push((v[i] + e) % m);
    }
    w
}

} // verus!
