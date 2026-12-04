/* Guide for E107 (Little-endian byte lanes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    broken line on purpose (`var bad := …`): uncommented, they show the error that line gives.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E107_byte_lanes_little_endian/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E107` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (16-bit halves of a word).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `assert`).
*/
module E107Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A 32-bit word split into two 16-bit halves instead of four bytes. Join(lo, hi) is the word
  // whose low half (bits 15..0) is lo and whose high half (bits 31..16) is hi: little-endian
  // order again, the low half first. Half(w, j) is half j of w, for j: bv1 (0 or 1).
  function Join(lo: bv16, hi: bv16): bv32 { (lo as bv32) | ((hi as bv32) << 16) }

  function Half(w: bv32, j: bv1): bv16 { ((w >> ((j as bv5) * 16)) & 0xFFFF) as bv16 }

  // ==== Part R ===============================================================================

  // R1 · a bitvector type `bvN` and widening `e as bvM` (M > N) change the CONTEXT. A bvN value is
  // an N-bit unsigned number; +, *, << wrap modulo 2^N, and a true fact about bitvectors is
  // decided bit by bit with no proof steps. Widening adds no goal: the new high bits are zero. So
  // to move a byte to a high position, widen it FIRST, then shift: shifting inside bv8 pushes the
  // bits out of the top.
  lemma R1_widen(b: bv8) {
    // ? assert b + 1 > b;
    // ? assert (b as bv16) + 1 > b as bv16;
    // ? assert (b as bv16) >> 8 == 0;
    // ? assert ((b as bv16) << 8) >> 8 == b as bv16;
    // ? assert (b << 4) >> 4 == b;
  }

  // R2 · narrowing `e as bv8` changes the GOAL: it adds the goal that the value fits, e < 0x100.
  // Dafny never truncates silently. `e & 0xFF` keeps bits 7..0 and clears the rest, so it gives
  // that goal; a value with nothing above bit 7 (a 16-bit value shifted right by 8) fits already.
  method R2_mask(x: bv16) returns (m: bv16)
    ensures m < 0x100
  {
    // ? var bad := x as bv8;
    m := x;
    m := m & 0xFF;              // ◀ R2
    // ? var low := m as bv8;
    // ? var top := (x >> 8) as bv8;
  }

  // R3 · the shift amount in `e >> k` changes the GOAL: k must be at most the width of e. A
  // bitvector k of at most 5 bits is always below 32, so that goal is free. The amount is
  // computed in k's own type, so its literals must fit there and its products wrap there:
  // widen a small index before multiplying it (`j as bv5`). bv4 holds 3 * 8 = 24 only modulo 16.
  lemma R3_amount(j: bv2, x: bv32)
    requires j == 3
  {
    // ? assert (j as bv5) * 8 == 24;
    // ? assert (j as bv4) * 8 == 8;
    // ? var bad := j * 8;
    // ? assert x >> ((j as bv5) * 8) == x >> 24;
  }

  // R4 · operator precedence changes the GOAL you actually wrote. From tightest to loosest:
  // `as`, then `&` `|` `^`, then `*`, then `+` `-`, then `<<` `>>`, then comparisons. So
  // `x | y << 8` means (x | y) << 8, and `x >> 8 & 0xFF` means x >> (8 & 0xFF). Parenthesise
  // every shift.
  lemma R4_precedence(x: bv16, y: bv16) {
    // ? assert x | y << 8 == (x | y) << 8;
    // ? assert x | y << 8 == x | (y << 8);
    // ? assert x >> 2 * 4 == x >> 8;
    // ? assert x >> 8 & 0xFF == (x >> 8) & 0xFF;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: splitting into halves and joining them back are inverse. Half widens
  // the index (R3), shifts right so half j lands in bits 15..0, masks and narrows (R2), with every
  // shift in parentheses (R4); Join widens each half before shifting it up (R1). Both lemmas
  // verify with empty bodies: a true bitvector fact needs no steps. Half 0 is the LOW half.
  lemma W1_split_join(w: bv32)
    ensures Join(Half(w, 0), Half(w, 1)) == w
  {
    // ? assert Half(0x1234_5678, 0) == 0x5678;
    // ? assert Half(0x1234_5678, 0) == 0x1234;
  }

  lemma W1_join_split(lo: bv16, hi: bv16)
    ensures Half(Join(lo, hi), 0) == lo && Half(Join(lo, hi), 1) == hi
  {
    // ? assert Join(0x5678, 0x1234) == 0x1234_5678;
  }
}
