// E110 | Full adder from gates | 1-2 min | bool gates ^ && || !, b2n bit value, tuple result, full adder
// GOAL
//   A wire carries one bit, a bool; b2n(x) is its number (1 for true, 0 for false). A full adder
//   adds three bits a, b and cin (the carry in) and returns r = (sum, carry): r.0 is the sum bit
//   and r.1 the carry out, so that b2n(a) + b2n(b) + b2n(cin) == b2n(r.0) + 2 * b2n(r.1).
//   Build both outputs from the gates ^ (XOR), && (AND), || (OR) and ! (NOT). This topic's later
//   problems reuse b2n and the (sum, carry) order; a word of bits there is a Seq<bool>, least
//   significant bit first.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · full_adder
  1. Read the ensures: b2n turns each bool into 0 or 1, and the verifier checks the equation for
     all 8 combinations of a, b, cin by itself (R1). The total is 0..3: r.0 is its low bit and
     r.1 its high bit.                                                                         R1
  2. The sum bit is 1 when an odd number of the three inputs are 1: a chain of XORs.           R2
  3. The carry is 1 when at least two inputs are 1: either a and b both are, or exactly one of
     them is and cin is. Build it from AND and OR, reusing the a XOR b wire from step 2.       R2
  4. Return the pair in the spec's order: (sum, carry).                                   R3 W1
  Checkpoints. With the stub's (false, false), with a carry that misses one of its two cases
  (only a && b), or with the pair swapped to (carry, sum): "postcondition not satisfied" on the
  ensures, with no ✘ mark in its tree. Any body that verifies is a full adder: the ensures fixes
  both outputs for every input.
*/
// BEGIN SPEC
spec fn b2n(b: bool) -> nat {
    if b { 1 } else { 0 }
}

fn full_adder(a: bool, b: bool, cin: bool) -> (r: (bool, bool))
    ensures
        b2n(a) + b2n(b) + b2n(cin) == b2n(r.0) + 2 * b2n(r.1),
// END SPEC
{
    let p = a ^ b;
    let sum = p ^ cin;
    let carry = (a && b) || (p && cin);
    (sum, carry)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count the 1s among a, b, cin: the sum bit is that count's parity and the carry says "two or
    more". W1 builds a two-bit circuit the same way: one XOR wire, then AND/OR for the other output.
H2. Name the wire p = a ^ b (R2). The sum is p XORed with cin. The carry is a && b (both are 1)
    or p && cin (one of them is, and so is cin). Return the pair in (sum, carry) order (R3).
H3. let p = a ^ b;
    (p ^ cin, (a && b) || (p && cin))
*/
