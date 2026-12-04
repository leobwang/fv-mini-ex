/* Guide for M243 (Round a limit price to ticks, by side).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M243_tick_rounding_by_side/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M243` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (an arena that hands out
blocks of `size` bytes).
Assumed: Verus basics (fn, requires/ensures, let, if/else, u64, proof blocks, proof fn), and an
enum with an exec match.
*/
use vstd::prelude::*;

verus! {

// ==== Part R ==================================================================================

// R1 · `lemma_fundamental_div_mod(x, d)` (in vstd::arithmetic::div_mod) changes the CONTEXT. For
// exec `x / d` and `x % d` with a variable d > 0 the verifier knows bounds only: x % d < d and
// x / d <= x. The lemma adds the equation x == d * (x / d) + x % d, so linear facts about the
// product d * q follow, such as d * q <= x. It is a proof fn: call it inside `proof { }`, on int.
fn r1_lemma(x: u64, d: u64) -> (q: u64)
    requires
        d > 0,
    ensures
        d * q <= x,
{
    let q = x / d;
    // ? assert(q <= x);
    // ? assert(x % d < d);
    // ? assert(d * q <= x);
    proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, d as int); }  // ◀ R1
    q
}

// R2 · `lemma_mod_multiples_basic(k, m)` (in vstd::arithmetic::div_mod) changes the CONTEXT: it
// adds (k * m) % m == 0, for m > 0. The verifier does not know what % does to a product, and
// nonlinear_arith runs out of resources on it: a % fact about a product comes from a lemma.
fn r2_multiple(k: u64, m: u64) -> (o: u64)
    requires
        m > 0,
        k * m <= 0xFFFF_FFFF_FFFF_FFFF,
    ensures
        o % m == 0,
{
    let o = k * m;
    // ? assert(o % m == 0);
    // ? assert(o % m == 0) by (nonlinear_arith) requires o == k * m, m > 0;
    proof { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k as int, m as int); }  // ◀ R2
    o
}

// R3 · `lemma_mul_is_commutative(a, b)` (in vstd::arithmetic::mul) changes the CONTEXT: it adds
// a * b == b * a. Lemmas name products in a fixed order: R1 gives d * q, R2 gives k * m. The
// solver connects q * d with d * q only sometimes, and not here: after R1 the exec product
// q * d has an overflow goal that d * q <= x does not reach. Afterwards the two are one value.
fn r3_order(x: u64, d: u64) -> (p: u64)
    requires
        d > 0,
    ensures
        p <= x,
{
    let q = x / d;
    proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, d as int); }
    // ? assert(x == d * q + x % d);
    // ? assert(q * d <= x);
    proof { vstd::arithmetic::mul::lemma_mul_is_commutative(q as int, d as int); }  // ◀ R3
    q * d
}

// R4 · `lemma_mul_is_distributive_add_other_way(x, y, z)` (in vstd::arithmetic::mul) changes the
// CONTEXT: it adds (y + z) * x == y * x + z * x. A product of a sum, (a + 1) * b, is one more term
// to the verifier: it does not expand it. With x = b, y = a, z = 1 the lemma expands it (1 * b
// is linear, so it is b). `assert(F) by (nonlinear_arith);` proves the same expansion.
proof fn r4_expand(a: int, b: int)
    ensures
        (a + 1) * b == a * b + b,
{
    // ? assert((a + 1) * b == a * b + b);
    // ? assert((a + 1) * b == a * b + b) by (nonlinear_arith);
    vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b, a, 1);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R2: an arena of `cap` bytes hands out blocks of `size` bytes. The n = cap / size
// whole blocks that fit take size * n bytes: at most cap, and a whole number of blocks. The code
// writes size * n, the order R1 names, so R1 alone bounds it. R2 speaks of n * size: R3 makes the
// two one value, for the % fact.
fn w1_arena_bytes(cap: u64, size: u64) -> (b: u64)
    requires
        size > 0,
    ensures
        b <= cap,
        b % size == 0,
{
    let n = cap / size;
    proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cap as int, size as int); }  // ◀ W1
    proof { vstd::arithmetic::mul::lemma_mul_is_commutative(size as int, n as int); }  // ◀ W1
    proof { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n as int, size as int); }  // ◀ W1
    size * n
}

} // verus!
