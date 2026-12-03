/* Guide for M059 (Bit tricks).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M059_bit_tricks/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M059` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the lowest CLEAR bit, not the
lowest set bit).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, `assert`, booleans).
*/
module M059Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Everything below is a bv8: an 8-bit vector, written in binary as b7 b6 … b0. Literals are
  // ordinary numbers (5, 0x0F, 0xFF); Dafny has NO binary literals, so a binary form such as
  // 0110 1000 in these comments is notation only: in code write hex (0x68). On a bv8, `!x` is the
  // bitwise complement (every bit flipped), not boolean "not"; `<`, `<=`, `>` compare bytes as
  // unsigned numbers 0..255. Every operation is checked by "bit-blasting": the verifier reasons
  // about the 8 bits one by one, so most bv8 facts need no help at all.

  // ==== Part R ===============================================================================

  // R1 · `x in {1, 2, 4, 8}` (a set literal) is the disjunction x == 1 || x == 2 || x == 4 || x == 8:
  // "x has exactly one set bit, among b0..b3". For such a single bit x, x - 1 is the mask of all
  // the bits BELOW it (8 - 1 == 7, binary 0111). The `requires` changes the CONTEXT.
  lemma R1_set_literal(x: bv8)
    requires x in {1, 2, 4, 8}  // ◀ R1
    ensures x != 0
    ensures x & 0xF0 == 0
  {
    // ? assert x == 1 || x == 2 || x == 4 || x == 8;
    // ? assert x < 8;
    // ? assert x - 1 == 0 || x - 1 == 1 || x - 1 == 3 || x - 1 == 7;
  }

  // R2 · bv8 arithmetic wraps modulo 256: (0 as bv8) - 1 == 0xFF and 0xFF + 1 == 0. Negation is
  // two's complement: -x == !x + 1 (!x flips every bit). A `requires` that rules out the wrapping
  // value changes the CONTEXT: here x - 1 < x (unsigned) is true for every x except 0.
  lemma R2_wrap(x: bv8)
    requires x != 0             // ◀ R2
    ensures x - 1 < x
  {
    // ? assert (0 as bv8) - 1 == 0xFF;
    // ? assert -x == !x + 1;
    // ? assert x + 1 > x;
  }

  // R3 · `x & m` keeps the bits that are set in both x and m: with a mask m it is "x restricted to
  // m's bits". The assignment changes the CONTEXT: afterwards the verifier knows y's high half is 0.
  // (`|` is the dual: the bits set in either.) In Dafny, & | ^ bind TIGHTER than + and -, so
  // `x & x - 1` means (x & x) - 1: write the parentheses, x & (x - 1).
  // Comparisons bind looser than both: `y & 0xF0 == 0` means (y & 0xF0) == 0.
  method R3_mask(x: bv8) returns (y: bv8)
    ensures y & 0xF0 == 0
    ensures y | (x & 0xF0) == x
  {
    y := x;
    y := y & 0x0F;              // ◀ R3
    // ? assert y <= 15;
    // ? assert y == x;
    // ? assert x & x - 1 == x - 1;
  }

  // R4 · `x ^ m` flips exactly the bits set in m. When every bit of m is set in x (x & m == m),
  // flipping them clears them: x ^ m == x & !m. The `requires` changes the CONTEXT; without it,
  // ^ would also SET the bits of m that x lacks.
  lemma R4_xor(x: bv8, m: bv8)
    requires x & m == m         // ◀ R4
    ensures x ^ m == x & !m
  {
    // ? assert x ^ m ^ m == x;
    // ? assert x | m == x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: is x a run of ones at the bottom (binary 0…01…1), with between 1 and 7 ones?
  //   x + 1 turns the trailing ones of x into zeros and the 0 above them into a 1 (R2), so
  //   x & (x + 1) == 0 exactly when x has nothing above its trailing ones (R3).
  //   Two values pass that test but are not in the set (R1): 0, and 0xFF, where x + 1 wraps (R2).
  method W1_low_ones(x: bv8) returns (ok: bool)
    ensures ok <==> x in {1, 3, 7, 15, 31, 63, 127}
  {
    ok := x & (x + 1) == 0;
    // ? assert ok <==> x in {0, 1, 3, 7, 15, 31, 63, 127, 255};
    ok := ok && x != 0;         // ◀ W1
    ok := ok && x != 0xFF;      // ◀ W1
  }

  // W2 · R1 + R2 + R3: isolate the lowest CLEAR bit of x (0 when x == 0xFF).
  //   x + 1 sets the lowest 0 of x and clears the ones below it; the bits above it are x's (R2).
  //   Masking with !x keeps only bits that were 0 in x: the new bit alone (R3).
  //   The result is a single bit (R1), clear in x, and every bit below it is set in x.
  method W2_lowest_clear(x: bv8) returns (b: bv8)
    ensures x != 0xFF ==> b in {1, 2, 4, 8, 16, 32, 64, 128}
    ensures x & b == 0
    ensures !x & (b - 1) == 0
  {
    b := x + 1;
    // ? assert x & b == 0;
    b := b & !x;                // ◀ W2
  }
}
