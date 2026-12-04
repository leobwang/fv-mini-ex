// E107 | Little-endian byte lanes | 2-3 min | bitvectors, as bvN widening and narrowing, & mask, >> shift, operator precedence, byte lanes, computer architecture
// GOAL
//   A bvN value is an N-bit unsigned bit-vector: its arithmetic wraps modulo 2^N. A 32-bit word
//   w: bv32 sits in memory as four bytes (bv8 values), its byte lanes. Little-endian order
//   (RISC-V, x86) puts the least significant byte first: lane 0 is bits 7..0 of w, lane 1 bits
//   15..8, lane 2 bits 23..16 and lane 3 bits 31..24. Assemble(b0, b1, b2, b3) packs four lanes
//   back into a word. Write Lane(w, i), lane i of w for an index i: bv2 (0..3), using bitvector
//   operations. The two lemmas are your tests: their empty bodies verify exactly when Lane and
//   Assemble are inverse, both ways.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function Assemble(b0: bv8, b1: bv8, b2: bv8, b3: bv8): bv32
{
  (b0 as bv32) | ((b1 as bv32) << 8) | ((b2 as bv32) << 16) | ((b3 as bv32) << 24)
}
// END SPEC

/* SKELETON · Lane
  1. The body is one expression of type bv8, with no case split on i. Lane i starts at bit
     8 * i of w, and lane 0 is the LOW byte (little-endian).                                R1, W1
  2. Compute the shift amount 8 * i in a bitvector type wide enough to hold 24: widen i first
     (`i as bvK`). In bv2 itself the literal 8 does not even fit.                          R3
  3. Shift w right by that amount, so lane i lands in bits 7..0.                           R3
  4. Keep only those 8 bits with a mask, then narrow the result to bv8.                   R2
  5. Parenthesise every shift: & and | bind more tightly than >> and <<.                  R4
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub 0: "a postcondition
  could not be proved on this return path", once on RoundTrip and once for each lane of
  LaneOfAssemble. Narrowing without the mask: one error, "value to be converted might not fit
  in bv8". 8 * i computed in bv2: "literal (8) is too large for the bitvector type bv2", before
  verification. Widening i only to bv4 (3 * 8 wraps to 8): the postcondition error on
  RoundTrip and on the lane 2 and lane 3 ensures. The mask written without parentheses round
  the shift: "literal (255) is too large for the bitvector type bv5" (the & took the 8). Lane 0
  taken from the top byte (big-endian): the postcondition error on RoundTrip and on the lane 0
  and lane 1 ensures.
*/

// BEGIN SPEC
function Lane(w: bv32, i: bv2): bv8
// END SPEC
{
  ((w >> ((i as bv5) * 8)) & 0xFF) as bv8   // WHY: bv5 holds 24; the mask makes the value fit in bv8
}

// BEGIN SPEC
lemma RoundTrip(w: bv32)
  ensures Assemble(Lane(w, 0), Lane(w, 1), Lane(w, 2), Lane(w, 3)) == w
{}

lemma LaneOfAssemble(b0: bv8, b1: bv8, b2: bv8, b3: bv8)
  ensures Lane(Assemble(b0, b1, b2, b3), 0) == b0
  ensures Lane(Assemble(b0, b1, b2, b3), 1) == b1
  ensures Lane(Assemble(b0, b1, b2, b3), 2) == b2
  ensures Lane(Assemble(b0, b1, b2, b3), 3) == b3
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Lane i is the 8 bits of w starting at bit 8 * i (R1, W1). Bring them down to bits 7..0
    with a right shift, then cut away everything above (R2).
H2. Shift amount: widen i to bv5 (enough for 24) before multiplying by 8 (R3). Then
    ((w >> amount) & 0xFF) narrows to bv8 with `as bv8` (R2). W1 is the same shape for
    16-bit halves; mind the parentheses (R4).
H3. ((w >> ((i as bv5) * 8)) & 0xFF) as bv8
*/
