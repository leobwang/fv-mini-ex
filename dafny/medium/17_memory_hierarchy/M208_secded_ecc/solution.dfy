// M208 | SECDED memory ECC | 12-18 min | bv8, bit extraction, xor parity, syndrome decoding, result datatype, quantified error patterns, memory hierarchy [R38]
// GOAL
//   DRAM is protected by an ECC (error-correcting code): every stored word carries extra check
//   bits, and the memory controller decodes each word it reads. SECDED (single-error correcting,
//   double-error detecting) repairs any one flipped bit and reports any two flipped bits instead
//   of returning wrong data. JEDEC subset: a DDR4/DDR5 ECC DIMM (a DIMM is a plug-in memory
//   module) has a 72-bit bus, 64 data bits plus 8 check bits of a (72,64) SECDED code, decoded by
//   the controller ("side-band" ECC). Modeled here only as the same kind of code scaled down: the
//   (8,4) extended Hamming code, 4 data bits in an 8-bit word, a bv8 (bit-vectors, E071), with bits
//   numbered 0..7 from the lowest; no bus, bursts or chip layout:
//       position   0   1   2   3   4   5   6   7
//       holds      P0  P1  P2  d0  P4  d1  d2  d3
//   d0..d3 are bits 0..3 of the data nibble d (d < 16). A PARITY is the ^ of some bits: 1 when an
//   odd number of them are set. Check bit Pj (j = 1, 2, 4) is the parity of the data positions i
//   with i & j != 0 (i's binary form contains the value j): P1 covers 3, 5, 7; P2 covers 3, 6, 7;
//   P4 covers 5, 6, 7. P0 makes the parity of all 8 bits even. The frozen ghost function
//   Encode(d) builds this word, and Bit(w, i) is bit i of w as a bv8 that is 0 or 1. An ERROR
//   PATTERN is a mask e: w ^ e flips the bits set in e. OneHot(e) says e has exactly one bit set
//   (one flipped bit).
//   Write the body of the compiled function Decode(w), which returns Ok(d) with the data nibble d
//   or Uncorrectable, so that the three frozen lemmas verify with their EMPTY bodies: NoError
//   (Decode(Encode(d)) == Ok(d)), Single (one flipped bit anywhere in the word: still Ok(d)) and
//   Double (two different flipped bits: Uncorrectable, never wrong data). Each lemma covers every
//   d < 16 and every allowed e at once; for a Decode made of bit operations (no recursion, no
//   search) the verifier checks them all bit by bit, so the lemmas are tests of your Decode.
//   Encode is ghost: Decode may not call it.
//
// GUIDE
//   Entries R1–R4 and W1: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Result = Ok(d: bv8) | Uncorrectable

// Bit i of w (bit 0 is the lowest), as a bv8 that is 0 or 1.
function Bit(w: bv8, i: bv8): bv8
  requires i < 8
{
  (w >> i) & 1
}

// The codeword of the nibble d. Positions: 0 P0, 1 P1, 2 P2, 3 d0, 4 P4, 5 d1, 6 d2, 7 d3.
ghost function Encode(d: bv8): bv8
  requires d < 16
{
  var d0, d1, d2, d3 := Bit(d, 0), Bit(d, 1), Bit(d, 2), Bit(d, 3);
  var p1 := d0 ^ d1 ^ d3;                      // covers positions 3, 5, 7
  var p2 := d0 ^ d2 ^ d3;                      // covers positions 3, 6, 7
  var p4 := d1 ^ d2 ^ d3;                      // covers positions 5, 6, 7
  var p0 := p1 ^ p2 ^ d0 ^ p4 ^ d1 ^ d2 ^ d3;  // the parity of all 8 bits is even
  p0 | (p1 << 1) | (p2 << 2) | (d0 << 3) | (p4 << 4) | (d1 << 5) | (d2 << 6) | (d3 << 7)
}

// e has exactly one bit set: a one-bit error pattern.
ghost predicate OneHot(e: bv8) { e in {1, 2, 4, 8, 16, 32, 64, 128} }
// END SPEC

/* SKELETON · Decode
  Decode is one function body: a few `var x := e;` lines, then if-expressions, all in bv8.
  1. The overall parity p: the ^ of all 8 bits, Bit(w, 0) ^ … ^ Bit(w, 7). It is 0 on a
     codeword. Ask what one flipped bit does to it, and what two do.                        R1, R2
  2. Three checks, one per Pj, each the ^ of Pj's own position and the positions it covers:
     s1 over 1, 3, 5, 7; s2 over 2, 3, 6, 7; s4 over 4, 5, 6, 7. Each is 0 on a codeword.
     Put them side by side as the SYNDROME s = s1 | (s2 << 1) | (s4 << 2), with the
     parentheses (| binds tighter than <<). Work out which checks a flip at position 5
     fails, and at position 6: what is s then? And for a flip of P0 (position 0)?           R1, W1
  3. The cases, as guard lines in an if-expression (R4). No error: p and s are both 0. One
     error: p == 1, and s says where; flip that bit back with w ^ (1 << s) (R3: the verifier
     knows s < 8). One more case is left: what do two different flips do to p and to s?
     Double fails until you handle it.                                                      R3, R4
  4. Read the data back from positions 3, 5, 6, 7 of the corrected word into bits 0..3 of
     the result, shifting and parenthesizing as Encode's last line does.                        R1
  Checkpoints (each on a copy of the solution). The stub Ok(0): three errors "a
  postcondition could not be proved on this return path", related locations the ensures of
  NoError, Single and Double. Step 3 without the two-flip case: one such error, at Double's
  ensures. s1 and s4 swapped in s: one, at Single's ensures. p without Bit(w, 0): two, at
  Single's and Double's ensures. Step 2 without the parentheses, s1 | s2 << 1 | s4 << 2: the
  same two (it parses, it just means something else). Step 4 replaced by Ok(c >> 4) (the
  high nibble, not positions 3, 5, 6, 7): two, at NoError's and Single's ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Decode(w: bv8): Result
// END SPEC
{
  var p := Bit(w, 0) ^ Bit(w, 1) ^ Bit(w, 2) ^ Bit(w, 3) ^ Bit(w, 4) ^ Bit(w, 5) ^ Bit(w, 6) ^ Bit(w, 7);
  var s1 := Bit(w, 1) ^ Bit(w, 3) ^ Bit(w, 5) ^ Bit(w, 7);
  var s2 := Bit(w, 2) ^ Bit(w, 3) ^ Bit(w, 6) ^ Bit(w, 7);
  var s4 := Bit(w, 4) ^ Bit(w, 5) ^ Bit(w, 6) ^ Bit(w, 7);
  var s := s1 | (s2 << 1) | (s4 << 2);
  // WHY: two flips cancel in p but not in s (s is the ^ of their positions, never 0).
  if p == 0 && s != 0 then Uncorrectable
  else
    var c := if p == 1 then w ^ (1 << s) else w;
    Ok(Bit(c, 3) | (Bit(c, 5) << 1) | (Bit(c, 6) << 2) | (Bit(c, 7) << 3))
}

// BEGIN SPEC
lemma NoError(d: bv8)
  requires d < 16
  ensures Decode(Encode(d)) == Ok(d)
{
}

lemma Single(d: bv8, e: bv8)
  requires d < 16 && OneHot(e)
  ensures Decode(Encode(d) ^ e) == Ok(d)
{
}

lemma Double(d: bv8, e1: bv8, e2: bv8)
  requires d < 16 && OneHot(e1) && OneHot(e2) && e1 != e2
  ensures Decode(Encode(d) ^ e1 ^ e2) == Uncorrectable
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Decode only computes bits: parity checks (R1), a syndrome built with << and | (R3, W1) and
    guard lines (R4). The lemmas need no steps for a syndrome decoder: when one fails, your Decode
    is wrong for some d and e in that lemma's requires (R2), or (a search over all 16 codewords)
    too costly for the verifier to unfold. Find the case by hand.
H2. A flip at position i (1..7) fails exactly the checks sj with i & j != 0, so s == i;
    a flip of P0 leaves s == 0, and flipping bit 0 back is harmless. One flip makes p == 1. Two
    different flips at i and k keep p == 0 but make s == i ^ k, which is not 0: that case is
    Uncorrectable.
H3. var p := Bit(w, 0) ^ Bit(w, 1) ^ … ^ Bit(w, 7);
    var s1 := Bit(w, 1) ^ Bit(w, 3) ^ Bit(w, 5) ^ Bit(w, 7);   (s2 and s4 the same way)
    var s := s1 | (s2 << 1) | (s4 << 2);
    if p == 0 && s != 0 then Uncorrectable
    else var c := if p == 1 then w ^ (1 << s) else w;
         Ok(Bit(c, 3) | (Bit(c, 5) << 1) | (Bit(c, 6) << 2) | (Bit(c, 7) << 3))
*/
