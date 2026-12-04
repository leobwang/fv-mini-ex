/* Guide for E106 (Sign-extend a 12-bit immediate).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E106_sign_extend_imm12/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E106` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a byte and a 16-bit word).
Assumed: Dafny basics (functions with `ensures`, if-then-else expressions, `assert`).
Like the exercise, this file never writes the names int or nat: every fact is stated over bit
patterns.
*/
module E106Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // b: bv8 is a byte, w: bv16 a 16-bit word. Bits are numbered from 0 (the lowest); a byte's
  // top bit is bit 7, the 0x80 bit. Comparisons such as w < 0x100 compare unsigned values.

  // ==== Part R ===============================================================================

  // R1 · `b as bv16` (widening a bit pattern) changes the CONTEXT: the new word has the same
  // unsigned value as b, so its new high bits (8..15) are 0. This is ZERO extension. Dafny never
  // widens by itself: a bv8 is not a bv16, and assigning one to the other is a type error.
  method R1_widen(b: bv8) {
    // ? assert (b as bv16) < 0x100;
    // ? assert (b as bv16) >> 8 == 0;
    // ? var bad: bv16 := b;
  }

  // R2 · `w & M` (a mask) changes the GOAL: the result keeps exactly the bits that are 1 in M and
  // clears the rest. With a one-bit mask it reads that bit: b & 0x80 == 0 says bit 7 is 0.
  // & binds tighter than == and <, so `b & 0x80 == 0` needs no parentheses.
  function R2_Low(w: bv16): bv16
    ensures R2_Low(w) < 0x100
  {
    w
    & 0xFF      // ◀ R2
  }

  method R2_bit(b: bv8) {
    // ? assert (b & 0x80 == 0) == (b < 0x80);
  }

  // R3 · `w | M` changes the GOAL: the result is w with every bit that is 1 in M set. A hex
  // literal takes the type of the other operand, so it must fit in it; `_` only groups digits.
  function R3_Fill(b: bv8): bv16
    ensures R3_Fill(b) & 0xFF == b as bv16
    ensures R3_Fill(b) >> 8 == 0xFF
  {
    (b as bv16)
    | 0xFF00    // ◀ R3
  }

  method R3_literals(b: bv8) {
    // ? assert (b as bv16) | 0xFF00 == (b as bv16) + 0xFF00;
    // ? var bad: bv8 := 0x1FF;
  }

  // R4 · `w >> k` on a bit pattern changes the GOAL: it is a LOGICAL shift, so the k new top bits
  // are 0, never copies of the old top bit. Shifting left and back right clears the top bits.
  method R4_shift(b: bv8) {
    // ? assert (0xF0 as bv8) >> 4 == 0x0F;
    // ? assert ((b as bv16) << 8) >> 8 == b as bv16;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: move a byte into a word, and copy its top bit (bit 7) into bit 15 only.
  // Widen (R1), read bit 7 with a mask (R2), and when it is 1 set bit 15 with | (R3).
  function W1_Flag(b: bv8): bv16
    ensures W1_Flag(b) & 0xFF == b as bv16
    ensures W1_Flag(b) & 0x7F00 == 0
    ensures (W1_Flag(b) & 0x8000 == 0) == (b & 0x80 == 0)
  {
    if b & 0x80 == 0 then b as bv16
    else (b as bv16)
         | 0x8000   // ◀ W1
  }
}
