// E071 | Two bytes into a halfword | 2-3 min | bit-vector, bv8, bv16, as, <<, |, >>
// GOAL
//   A bvN value is an N-bit unsigned bit-vector (0 to 2^N - 1; arithmetic and shifts wrap
//   modulo 2^N), and `b as int` is its value as a number. Implement Widen(hi, lo): the 16-bit
//   halfword whose high byte is hi and low byte is lo, so its value is 256 * hi + lo. Write it with
//   bit operations: widen each byte with `as bv16`, shift with <<, combine with |. High(w) reads the
//   high byte back with >>, and RoundTrip checks that it gives hi again.
//
// GUIDE
//   Entries R1–R2 (the construct: bit-vector types and their operators) and W1, each an experiment
//   (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Widen
  1. Make hi 16 bits wide with `as bv16` FIRST, then shift it left by 8: hi lands in the high
     byte. Shifted while still a bv8, every bit of hi falls off the top.                     R1
  2. Make lo 16 bits wide the same way: it is the low byte. Combine the two with |. Their set
     bits do not overlap, so | adds them.                                                    R2
  3. Parenthesize each operand of |: | binds tighter than << (and tighter than + and *).     R2
  Checkpoints. The stub 0: one error, "a postcondition could not be proved on this return
  path", on the ensures. Shifting before widening, ((hi << 8) as bv16) | (lo as bv16): the same
  error. The shift without parentheses, (hi as bv16) << 8 | lo as bv16: three errors on the body
  line, "shift amount must not exceed the width of the result (16)", "when converting shift
  amount to a bit vector, the value to be converted might not fit in bv5", and the postcondition
  error. No `as` at all, hi << 8 | lo: the resolution error "Function body type mismatch
  (expected bv16, got bv8)", and nothing is verified.
*/

// BEGIN SPEC
function High(w: bv16): bv8 { (w >> 8) as bv8 }

function Widen(hi: bv8, lo: bv8): bv16
  ensures Widen(hi, lo) as int == 256 * (hi as int) + lo as int
// END SPEC
{
  ((hi as bv16) << 8) | (lo as bv16)
}

// BEGIN SPEC
lemma RoundTrip(hi: bv8, lo: bv8)
  ensures High(Widen(hi, lo)) == hi
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. hi must end up in the top 8 of 16 bits. Make it 16 bits wide before you move it (R1).
H2. (hi as bv16) << 8 has zeros in its low byte, and lo as bv16 has zeros in its high byte, so |
    puts them together (R2). Wrap the shift in parentheses: | binds tighter than <<.
H3. ((hi as bv16) << 8) | …
*/
