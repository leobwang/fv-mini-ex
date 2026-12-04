// E112 | Serial-number comparison is not an order | 2-3 min | exists witness, hex literals, subset type, RFC 1982 serial arithmetic, wrap-around
// GOAL
//   RFC 1982 serial numbers with SERIAL_BITS = 32: a Serial is an int in [0, N), N = 2^32, and a
//   true (unwrapped) number x : nat travels on the wire as x % N. HALF = 2^31 = N / 2. SLt(a, b)
//   is RFC 1982's "a is before b": b is less than HALF ahead of a, going forward around the
//   circle of N numbers. Agree (given) says SLt matches true order for numbers less than HALF
//   apart. Prove that SLt is still not an order: it has a cycle a < b < c < a (NotTransitive),
//   and two different serials that it orders in neither direction (Incomparable).
//
// GUIDE
//   Entries R1–R2 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have a SKELETON each: the order in which those entries are used.

/* SKELETON · NotTransitive
  1. Choose three serials a, b, c spaced around the circle so that each is less than HALF ahead
     of the one before, and a is less than HALF ahead of c (that last step wraps past N - 1
     back to 0). Hex literals with `_` keep the numbers readable.                            R2
  2. The verifier never invents a witness. Assert the whole body of the exists at a, b, c, all
     three SLt conjuncts: each of a, b, c must appear in an SLt term the verifier sees. It
     evaluates SLt on literals by itself, so nothing else is needed.                       R1, R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path". Only the
  first conjunct asserted (SLt(a, b)): the same error, although that assert verifies. Points
  exactly HALF apart, such as 0, 0x4000_0000, 0x8000_0000: "assertion might not hold".
*/

// BEGIN SPEC
// RFC 1982 serial number arithmetic, SERIAL_BITS = 32.
const N: int := 0x1_0000_0000      // 2^32: how many serial numbers there are
const HALF: int := 0x8000_0000     // 2^31 = N / 2

type Serial = x: int | 0 <= x < N

// RFC 1982 §3.2: a is before b in serial arithmetic.
predicate SLt(a: Serial, b: Serial)
{
  (a < b && b - a < HALF) || (a > b && a - b > HALF)
}

// Given: true numbers x < y less than HALF apart compare correctly on the wire.
lemma Agree(x: nat, y: nat)
  requires x < y < x + HALF
  ensures SLt(x % N, y % N)
{
}

lemma NotTransitive()
  ensures exists a: Serial, b: Serial, c: Serial :: SLt(a, b) && SLt(b, c) && SLt(c, a)
// END SPEC
{
  // WHY: name all three witnesses; `assert SLt(0, 0x5000_0000);` alone never makes the verifier try c.
  assert SLt(0, 0x5000_0000) && SLt(0x5000_0000, 0xA000_0000) && SLt(0xA000_0000, 0);
}

/* SKELETON · Incomparable
  1. Choose two different serials that SLt orders in neither direction: the forward distance
     from each to the other must be neither below HALF nor above it.                          R2
  2. Assert the body of the exists at them, as in W1.                                     R1, W1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path". A pair
  less than HALF apart, such as 0 and 1: "assertion might not hold".
*/

// BEGIN SPEC
lemma Incomparable()
  ensures exists a: Serial, b: Serial :: a != b && !SLt(a, b) && !SLt(b, a)
// END SPEC
{
  // WHY: exactly HALF apart: neither forward distance is below HALF, and neither is above it.
  assert 0 != HALF && !SLt(0, HALF) && !SLt(HALF, 0);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three forward steps, each shorter than HALF, can go once around the circle and come back to
    the start: a cycle, like R1's rock-paper-scissors. For Incomparable, look for the one forward
    distance that is neither below HALF nor above it (W1's tie, on the circle).
H2. Pick literals and assert the whole exists body at them in one assert (R1, W1). SLt on
    literals is evaluated by itself (R2). Any three forward steps that add up to N, each below
    HALF, give a cycle; any pair exactly HALF apart is a tie.
H3. assert SLt(0, 0x5000_0000) && SLt(0x5000_0000, 0xA000_0000) && SLt(0xA000_0000, 0);
    assert 0 != HALF && !SLt(0, HALF) && !SLt(HALF, 0);
*/
