// H064 | Popcount (Kernighan) | 45-90 min | by (bit_vector), sub, induction on x / 2, decreases
// GOAL
//   popcount(x) counts the 1 bits of x (spec below). Prove Kernighan's fact: clearing the lowest
//   set bit, x & (x - 1), lowers the popcount by exactly one. Then use it for a loop that counts
//   bits by repeatedly clearing the lowest one, and for an O(1) power-of-two test.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the two functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_kernighan
  1. First the two bit facts, the milestones lemma_odd and lemma_even below. Each body is ONE
     `assert(…) by (bit_vector) requires …;` that repeats the lemma's requires: bit_vector sees
     nothing else (R2). They are stated with % 2 and / 2, which bit_vector handles (R3), and with
     sub(y, 1), the u64 value y - 1 (R1).
  2. Split on the lowest bit of y: `if y % 2 == 1 { … } else { … }`.
  3. Odd y: call lemma_odd(y). Then y & sub(y, 1) is sub(y, 1), whose lowest bit is 0 and whose
     upper bits are y / 2, and popcount's own one-step unfolding gives the ensures.
  4. Even y (and y != 0): call lemma_even(y), then the induction hypothesis on the halved value,
     a call of lemma_kernighan itself at y / 2 (R4). The spec's `decreases y` accepts it, since
     y / 2 < y. lemma_even says the lowest bit of y & sub(y, 1) is 0 and its upper bits are
     (y / 2) & sub(y / 2, 1): exactly the argument of the hypothesis.
  Checkpoints. Without the lemma_odd call, the lemma_even call, or the recursive call:
  "postcondition not satisfied" on `ensures popcount(y & sub(y, 1)) + 1 == popcount(y)`.
  Without the bit_vector assert in lemma_odd: "postcondition not satisfied" there, with
  ✘ `old(y) & clip(u64, old(y) - 1) == clip(u64, old(y) - 1)` (clip(u64, …) is sub).
*/
// BEGIN SPEC
spec fn popcount(x: u64) -> nat
    decreases x,
{
    if x == 0 { 0 } else { (x % 2) as nat + popcount(x / 2) }
}

proof fn lemma_kernighan(y: u64)
    requires y != 0,
    ensures popcount(y & sub(y, 1)) + 1 == popcount(y),
    decreases y,
// END SPEC
{
    if y % 2 == 1 {
        lemma_odd(y);
    } else {
        lemma_even(y);
        lemma_kernighan(y / 2);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_odd(y: u64)
    requires y % 2 == 1,
    ensures y & sub(y, 1) == sub(y, 1), sub(y, 1) / 2 == y / 2, sub(y, 1) % 2 == 0,
{
    assert(y & sub(y, 1) == sub(y, 1)) by (bit_vector) requires y % 2 == 1;
}

// MILESTONE (optional: change or delete)
proof fn lemma_even(y: u64)
    requires y % 2 == 0, y != 0,
    ensures (y & sub(y, 1)) % 2 == 0, (y & sub(y, 1)) / 2 == (y / 2) & sub(y / 2, 1),
{
    assert((y & sub(y, 1)) % 2 == 0 && (y & sub(y, 1)) / 2 == (y / 2) & sub(y / 2, 1)) by (bit_vector)
        requires y % 2 == 0, y != 0;
}

// MILESTONE (optional: change or delete)
proof fn lemma_popcount_le(x: u64)
    ensures popcount(x) <= x,
    decreases x,
{
    if x != 0 {
        lemma_popcount_le(x / 2);
    }
}

// MILESTONE (optional: change or delete)
proof fn lemma_popcount_zero(x: u64)
    ensures popcount(x) == 0 <==> x == 0,
    decreases x,
{
    if x != 0 && x % 2 == 0 {
        lemma_popcount_zero(x / 2);
    }
}

/* SKELETON · popcount_loop
  1. A bound first. Prove the milestone lemma_popcount_le (popcount(x) <= x) by induction on
     x / 2 (R4) and call it before the loop in a proof block (R5).
  2. y: u64 starts at x, a counter c: u64 at 0, and one loop `while y != 0` whose body clears the
     lowest 1 bit and counts it: `y = y & (y - 1); c = c + 1;`. The guard makes the exec `y - 1`
     safe (R1). `decreases y` (R6).
  3. Invariants. Inside the loop, facts from before it are forgotten, so restate what you need:
       counted + left == total   c plus the popcount of what is left of y is popcount(x)   W2
                                 (shape `c + f(y) == f(x)`)
       the bound from step 1     restated, so that `c + 1` cannot overflow                 R5
  4. In the body, before the update: call lemma_kernighan(y) in a proof block (one 1 bit fewer,
     R5), and assert `y & sub(y, 1) < y` by bit_vector (requires y != 0) for `decreases` (R6).
  5. After the loop y == 0, popcount(0) == 0, and the first invariant is the postcondition.
  Checkpoints. Without the lemma_popcount_le call: "invariant not satisfied before loop". Without
  the lemma_kernighan(y) call: "invariant not satisfied at end of loop body", and "possible
  arithmetic underflow/overflow" on `c = c + 1` (✘ `c + 1 < 18446744073709551616`). Without the
  bit_vector assert: "decreases not satisfied at end of loop". Without the bound invariant: the
  overflow on `c = c + 1` alone. Without the counting invariant: that overflow and
  "postcondition not satisfied" on `ensures r == popcount(x)`.
*/
// BEGIN SPEC
fn popcount_loop(x: u64) -> (r: u64)
    ensures r == popcount(x),
// END SPEC
{
    let mut y = x;
    let mut c: u64 = 0;
    proof { lemma_popcount_le(x); }
    while y != 0
        invariant c + popcount(y) == popcount(x), popcount(x) <= x,
        decreases y,
    {
        proof { lemma_kernighan(y); }
        assert(y & sub(y, 1) < y) by (bit_vector) requires y != 0;
        y = y & (y - 1);
        c = c + 1;
    }
    c
}

/* SKELETON · is_pow2
  1. x == 0: answer false (popcount(0) == 0).
  2. Otherwise answer with the O(1) test `x & (x - 1) == 0`. The exec `x - 1` is safe in this
     branch, and its value is sub(x, 1) (R1).
  3. Before that test, in a proof block (R5): lemma_kernighan(x), which relates popcount(x) to the
     popcount of x & sub(x, 1), and the milestone lemma_popcount_zero (popcount(x) == 0 <==> x == 0)
     at x & sub(x, 1). Prove that milestone by induction on x / 2 (R4); it needs the hypothesis
     only when x is even and nonzero.
  Checkpoints. Without either call: "postcondition not satisfied" on `ensures b == (popcount(x) == 1)`,
  with ✘ `popcount(old(x)) == 1` and ✘ `b`. Without the x == 0 branch: "precondition not satisfied"
  on the lemma_kernighan(x) call.
*/
// BEGIN SPEC
fn is_pow2(x: u64) -> (b: bool)
    ensures b == (popcount(x) == 1),
// END SPEC
{
    if x == 0 {
        false
    } else {
        proof {
            lemma_kernighan(x);
            lemma_popcount_zero(x & sub(x, 1));
        }
        x & (x - 1) == 0
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split lemma_kernighan on the lowest bit. Odd y: y & sub(y, 1) is just sub(y, 1), which has the
    same upper bits as y. Even y: the lowest bit of y & sub(y, 1) is 0 and its upper bits are
    (y / 2) & sub(y / 2, 1), so the induction hypothesis on y / 2 applies (R4; W1 is the same
    pattern on bitlen). popcount_loop is R6's loop with W2's counting invariant.
H2. The bit facts are the milestones lemma_odd / lemma_even, each a single bit_vector assert with the
    lemma's requires repeated (R2, R3). Odd case: lemma_odd(y) alone. Even case: lemma_even(y), then
    lemma_kernighan(y / 2). popcount_loop: y = y & (y - 1) until 0, with invariant
    c + popcount(y) == popcount(x); lemma_popcount_le, called before the loop and restated as an
    invariant, bounds c so c + 1 cannot overflow; lemma_kernighan(y) in the body (R5).
    is_pow2: W3's shape, with two lemma calls.
H3. even case:        lemma_even(y); lemma_kernighan(y / 2);
    popcount_loop:    invariant c + popcount(y) == popcount(x), popcount(x) <= x,
    is_pow2:          if x == 0 { false } else { proof { lemma_kernighan(x);
                      lemma_popcount_zero(x & sub(x, 1)); } x & (x - 1) == 0 }
*/
