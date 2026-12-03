/* Guide for M015 (Powers-of-two table).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M015_pow2_table/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M015` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no pow2, no table of powers).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u8/u32/u64,
Vec and v@, spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, defined by recursion: pow3(n) is 3 * pow3(n - 1).
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// lemma_pow3_le: pow3 never decreases. Proved by induction on b (a call to itself on b - 1).
proof fn lemma_pow3_le(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow3(a) <= pow3(b),
    decreases b,
{
    if a < b {
        lemma_pow3_le(a, (b - 1) as nat);
    }
}

// ==== Part R ==================================================================================

// R1 · `w.push(x)` with the invariants `w.len() == i` and "every entry pushed so far is right",
// `forall|k: int| 0 <= k < i ==> w[k] == F(k)`, change the GOAL LIST: the loop must keep both. After
// `push`, w@ is the old w@ with x appended, so the length says where the next push lands and the
// earlier entries stay as they were.
fn r1_build(n: u32) -> (w: Vec<u64>)
    ensures
        w.len() == n,
        forall|k: int| 0 <= k < n ==> w[k] == 7 * k,
{
    let mut w: Vec<u64> = Vec::new();
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            w.len() == i,  // ◀ R1
            forall|k: int| 0 <= k < i ==> w[k] == 7 * k,  // ◀ R1
        decreases n - i,
    {
        w.push(7 * (i as u64));
        // ? assert(w[i as int] == 7 * i);
        i += 1;
    }
    w
}

// R2 · inside a `while` loop the function's `requires` are NOT known (loop isolation): the body
// sees only the invariant and the guard. A bound the body needs is restated in the invariant; it
// holds trivially at the start and nothing in the loop changes it.
fn r2_restate(n: u32) -> (c: u32)
    requires
        n <= 1000,
    ensures
        c == n * 1000,
{
    let mut c: u32 = 0;
    let mut i: u32 = 0;
    while i < n
        invariant
            i <= n,
            n <= 1000,  // ◀ R2
            c == i * 1000,
        decreases n - i,
    {
        c = c + 1000;
        i += 1;
    }
    c
}

// R3 · a conditional invariant `i < n ==> x == F(i)` changes the GOAL LIST: the loop keeps
// "x is the next value" only while a next value is still needed. On the last pass the body skips
// the update (it would overflow), so after that pass x == F(i) is false, but `i < n` is false too.
// Here: emit 0, 50, 100, ... in a u8; with n <= 6 the last one is 250, and 300 would not fit.
fn r3_conditional(n: u8) -> (last: u8)
    requires
        1 <= n <= 6,
    ensures
        last == 50 * (n - 1),
{
    let mut x: u8 = 0;
    let mut last: u8 = 0;
    let mut i: u8 = 0;
    while i < n
        invariant
            i <= n,
            n <= 6,
            i < n ==> x == 50 * i,  // ◀ R3
            // ? x == 50 * i,
            0 < i ==> last == 50 * (i - 1),
        decreases n - i,
    {
        last = x;
        if i + 1 < n {
            x = x + 50;
        }
        i += 1;
    }
    last
}

// R4 · a lemma call `proof { l(x); }` inside exec code changes the CONTEXT: a `proof fn` cannot be
// called from exec code directly, but inside a `proof { ... }` block it can. Its `requires` at x
// become a goal there, and its `ensures` at x are known for the rest of the function.
fn r4_call(k: u64)
    requires
        k <= 20,
    ensures
        pow3(k as nat) <= pow3(20),
{
    // ? assert(pow3(k as nat) <= pow3(20));
    proof {
        lemma_pow3_le(k as nat, 20);  // ◀ R4
    }
    // ? proof { lemma_pow3_le(20, k as nat); }
}

// R5 · `assert(e == v) by (compute);` changes the GOAL: Verus evaluates the closed term e (no
// variables) step by step, unfolding the recursive spec fn as often as needed, and checks it equals
// v. Without it the verifier unfolds pow3(20) only one level and cannot see its value.
proof fn r5_compute()
    ensures
        pow3(20) == 3486784401,
{
    // ? assert(pow3(20) == 3486784401);
    assert(pow3(20) == 3486784401) by (compute);  // ◀ R5
    // ? assert(pow3(5) == 244) by (compute);
}

// ==== Part W ==================================================================================

// W1 · R4 + R5: an exec addition whose overflow goal needs a concrete bound. Each lemma call bounds
// one power by pow3(30) (R4), and `by (compute)` says what pow3(30) is (R5); then x + y is at most
// 2 * 205891132094649, far below 2^64.
fn w1_sum(a: u64, b: u64, x: u64, y: u64) -> (r: u64)
    requires
        a <= 30,
        b <= 30,
        x == pow3(a as nat),
        y == pow3(b as nat),
    ensures
        r == pow3(a as nat) + pow3(b as nat),
{
    // ? let bad: u64 = x + y;
    proof {
        lemma_pow3_le(a as nat, 30);  // ◀ W1
        lemma_pow3_le(b as nat, 30);  // ◀ W1
        assert(pow3(30) == 205891132094649) by (compute);  // ◀ W1
    }
    x + y
}

} // verus!
