/* Guide for M016 (Digit sum).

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
  - From a terminal: `tools/check-file verus/medium/02_machine_arithmetic_and_overflow/M016_digit_sum/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M016` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no decimal digits, no digit sum).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u64,
spec fn, proof fn, recursive spec fns with decreases).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// bits(n) = how many binary digits n has (bits(0) == 0). It peels off the last binary digit with
// n / 2, the way a decimal recursion peels off the last decimal digit with n / 10.
pub open spec fn bits(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { 1 + bits(n / 2) }
}

// all_ones(n) = every binary digit of n is a 1 (true for 0, 1, 3, 7, 15, …).
pub open spec fn all_ones(n: nat) -> bool
    decreases n,
{
    n == 0 || (n % 2 == 1 && all_ones(n / 2))
}

// ==== Part R ==================================================================================

// R1 · induction on n / 2: a proof fn that calls itself on n / 2 changes the CONTEXT. The call puts
// its ensures at n / 2 (the induction hypothesis bits(n / 2) <= n / 2) into the context; with the
// unfolding bits(n) == 1 + bits(n / 2) and the linear fact 1 + n / 2 <= n, that gives bits(n) <= n.
// `decreases n` adds the goal that the call is on a smaller argument (n / 2 < n when n > 0).
proof fn r1_bits_le(n: nat)
    ensures
        bits(n) <= n,
    decreases n,
{
    if n > 0 {
        // ? assert(bits(n / 2) <= n / 2);
        r1_bits_le(n / 2);  // ◀ R1
        // ? assert(1 + n / 2 <= n);
    }
}

// R2 · `proof { lemma(x); }` inside an exec fn changes the CONTEXT: the lemma's ensures at x become
// known for the rest of the function. Exec code cannot call a proof fn directly; the `proof` block
// is ghost code and costs nothing at run time. Here the fact bits(n) <= n makes `n - k` safe.
fn r2_call(n: u64, k: u64) -> (r: u64)
    requires
        k <= bits(n as nat),
    ensures
        r + k == n,
{
    // ? assert(bits(n as nat) <= n);
    proof { r1_bits_le(n as nat); }  // ◀ R2
    n - k
}

// R3 · the invariant shape "done combined with todo == total" changes the GOAL LIST. A loop that
// peels digits off m keeps the answer for the digits already peeled (done) and the spec fn of what
// is left (todo, here all_ones(m)); together they give the spec fn of the input. When the loop ends
// m == 0, the todo part is the base case, and the done part is the answer.
fn r3_all_ones(n: u64) -> (b: bool)
    ensures
        b == all_ones(n as nat),
{
    let mut m: u64 = n;
    let mut b: bool = true;
    while m > 0
        invariant
            (b && all_ones(m as nat)) == all_ones(n as nat),  // ◀ R3
        decreases m,
    {
        b = b && m % 2 == 1;
        m = m / 2;
    }
    // ? assert(all_ones(m as nat));
    b
}

// R4 · a fact proved before a loop is NOT known inside it (loop isolation): restate it in the
// invariant. A counter c next to the todo part bits(m) has c + 1 <= bits(n), but only a bound
// on bits(n) itself rules out that `c + 1` overflows. The lemma (R1, called as in R2) proves
// bits(n) <= n before the loop; the invariant carries it into the loop.
fn r4_count_bits(n: u64) -> (c: u64)
    ensures
        c == bits(n as nat),
{
    proof { r1_bits_le(n as nat); }
    let mut m: u64 = n;
    let mut c: u64 = 0;
    while m > 0
        invariant
            c + bits(m as nat) == bits(n as nat),
            bits(n as nat) <= n,  // ◀ R4
        decreases m,
    {
        c = c + 1;
        m = m / 2;
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: n - bits(n), computed by counting down: r starts at n and loses 1 per binary
//   digit of n. Call the lemma before the loop (R2). Invariant: what was subtracted so far plus
//   bits(m) of what is left is bits(n) (R3), written as r + bits(n) == n + bits(m); and the lemma's
//   fact, restated (R4), so that `r - 1` cannot go below 0.
fn w1_minus_bits(n: u64) -> (r: u64)
    ensures
        r + bits(n as nat) == n,
{
    proof { r1_bits_le(n as nat); }  // ◀ W1
    let mut m: u64 = n;
    let mut r: u64 = n;
    while m > 0
        invariant
            r + bits(n as nat) == n + bits(m as nat),  // ◀ W1
            bits(n as nat) <= n,  // ◀ W1
        decreases m,
    {
        r = r - 1;
        m = m / 2;
    }
    r
}

} // verus!
