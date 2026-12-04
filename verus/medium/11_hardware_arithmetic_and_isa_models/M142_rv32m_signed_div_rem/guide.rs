/* Guide for M142 (RV32M DIV and REM corner cases).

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
  - From a terminal: `tools/check-file verus/medium/11_hardware_arithmetic_and_isa_models/M142_rv32m_signed_div_rem/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M142` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (8-bit bytes instead of 32-bit
words; printing a signed byte in decimal, and laps run on a track; no division table).
Assumed: Verus basics (fn, proof fn, requires/ensures, spec fn, u8/u32, int, tuple results
`-> (r: (A, B))` read as r.0 and r.1), and E111's `assert(F) by (bit_vector) requires A;`, whose
`requires` work the same way in R4 here.
*/
use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// s8(x): the two's-complement value of the byte x (x - 256 when bit 7 is 1).
pub open spec fn s8(x: u8) -> int {
    if x < 0x80 { x as int } else { x as int - 0x100 }
}

// wrap8(x): x modulo 2^8, as a byte.
pub open spec fn wrap8(x: int) -> u8 {
    (x % 0x100) as u8
}

// ==== Part R ==================================================================================

// R1 · `0u8.wrapping_sub(x)` changes the CONTEXT: there is no underflow goal, and the result is
// known as a number, (0 - x) mod 2^8, which is wrap8(-s8(x)): the byte of the negated value. For
// a negative byte that is its magnitude -s8(x), as an unsigned byte. The most negative byte 0x80
// (-128) has magnitude 128, which fits a u8 but not an i8.
fn r1_negate(x: u8) -> (m: u8)
    ensures
        m == wrap8(-s8(x)),
        x >= 0x80 ==> m == -s8(x),
{
    // ? let bad: u8 = 0 - x;
    let mut m = x;
    m = 0u8.wrapping_sub(x);  // ◀ R1
    // ? assert(m == 0x100 - x);
    // ? assert(x == 0x80 ==> m == 0x80);
    m
}

// R2 · exec `p / d` and `p % d` on unsigned integers add the goal d != 0 to the GOAL LIST
// ("possible division by zero"), and then change the CONTEXT: the results are the int quotient
// and remainder, p / d and p % d in spec code, with no proof text. Spec / on int is Euclidean
// (the remainder is never negative; that is floor division only for a positive divisor). Both
// are non-negative here, so all the roundings agree. A zero divisor needs its own branch first.
fn r2_udiv(p: u8, d: u8) -> (r: (u8, u8))
    ensures
        d == 0 ==> r.0 == 0 && r.1 == p,
        d != 0 ==> r.0 == p / d && r.1 == p % d,
{
    // ? let bad = (p / d, p % d);
    if d == 0 {
        return (0, p);
    }
    // ? assert(-7int / 2 == -4);
    // ? assert(-7int / -2 == 4);
    // ? assert(d * (p / d) <= p);
    (p / d, p % d)
}

// R3 · `lemma_fundamental_div_mod(p, d);` (d != 0) changes the CONTEXT: afterwards
// p == d * (p / d) + p % d is known. For a divisor that is a variable the verifier knows only
// bounds on p / d and p % d, not this link between them. Exec values go in as ints.
proof fn r3_identity(p: u8, d: u8)
    requires
        d != 0,
    ensures
        p % d == p - d * (p / d),
{
    // ? assert(p % d == p - d * (p / d));
    lemma_fundamental_div_mod(p as int, d as int);  // ◀ R3
}

// R4 · `assert(F) by (nonlinear_arith) requires A;` changes the CONTEXT with a fact about
// products that the ordinary solver does not prove: it does not move a minus sign through a
// product of two unknowns, so (-d) * (-q) == d * q is unknown to it. nonlinear_arith proves F
// from its own `requires` A only (each A is first a goal where the assert stands); the
// function's `requires` are not visible to it.
proof fn r4_sign(s: int, d: int, t: int, q: int)
    requires
        s == -d,
        t == -q,
    ensures
        s * t == d * q,
{
    // ? assert((-d) * (-q) == d * q);
    // ? assert(s * t == d * q) by (nonlinear_arith);
    assert(s * t == d * q) by (nonlinear_arith) requires s == -d, t == -q;  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: print a signed byte in decimal: a sign, then the tens and units digits of its
// magnitude. The magnitude comes from a wrapping negation (R1); the digits are an unsigned
// quotient and remainder (R2; the divisor is a literal, so there is no zero branch).
fn w1_digits(x: u8) -> (r: (bool, u8, u8))
    ensures
        r.0 == (s8(x) < 0),
        r.1 * 10 + r.2 == if s8(x) < 0 { -s8(x) } else { s8(x) },
        r.2 < 10,
{
    let neg = x >= 0x80;
    let mut m = x;
    if neg {
        m = 0u8.wrapping_sub(x);  // ◀ W1
    }
    (neg, m / 10, m % 10)
}

// W2 · R3 + R4: a runner covers p >= 0 metres of a track whose lap is d > 0 metres long, forward
// or backward. The signed distance s, the laps l = p / d and the leftover r = p % d all take the
// direction's sign, and s is l laps of d metres plus r. The identity (R3) gives the forward case;
// going backward, one nonlinear_arith fact (R4), with the backward value of l as its `requires`,
// moves the sign out of the product.
proof fn w2_laps(p: int, d: int, back: bool, s: int, l: int, r: int)
    requires
        p >= 0,
        d > 0,
        s == if back { -p } else { p },
        l == if back { -(p / d) } else { p / d },
        r == if back { -(p % d) } else { p % d },
    ensures
        s == l * d + r,
{
    lemma_fundamental_div_mod(p, d);  // ◀ W2
    if back {
        // ? assert(l * d == -(d * (p / d)));
        assert(l * d == -(d * (p / d))) by (nonlinear_arith) requires l == -(p / d);  // ◀ W2
    }
}

} // verus!
