/* Guide for E071 (Two bytes into a halfword).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E071_bitvector_widening/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E071` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no packing two bytes into one).
Assumed: Dafny basics (methods with `requires`/`ensures`, out-parameters, `assert`).
*/
module E071Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on bit-vectors. A bvN value is N bits, unsigned: 0 to 2^N - 1.
  // Hex literals such as 0x80 (= 128) and 0xFF (= 255) take the bit-vector type of their context.

  // ==== Part R ===============================================================================

  // R1 · bit-vector types `bv8`, `bv16`, conversions `as`, and the left shift `<<`. Arithmetic and
  // shifts on a bvN WRAP: they keep only the low N bits. `x as bv16` (x: bv8) widens: the value is
  // kept and the 8 new high bits are zero. `x as int` is the value as an ordinary number, which is
  // how a spec talks about a bit-vector. `r << k` moves every bit k places up and changes the
  // CONTEXT: afterwards the verifier knows r's new bits exactly (it reasons about bit-vectors bit by
  // bit). So widen first, then shift: in bv8, x << 4 loses x's top four bits.
  method R1_times16(x: bv8) returns (r: bv16)
    ensures r as int == 16 * (x as int)
  {
    // ? assert (x << 4) as int == 16 * (x as int);
    r := x as bv16;
    // ? assert r as int == x as int;
    r := r << 4;                       // ◀ R1
    // ? assert r < 0x1000;
  }

  // R2 · the bitwise operators `|` (or), `&` (and), `^` (xor), `!` (not) and the right shift `>>`.
  // `a | b` sets every bit set in a or in b. When a and b have no set bit in common, a | b == a + b:
  // that is how two fields are put side by side. `w >> k` moves every bit k places down (the low k
  // bits fall off), and `w & m` keeps only the bits set in the mask m. PRECEDENCE: these bitwise
  // operators bind tighter than `*`, `+` and the shifts, so parenthesize: `(a << 8) | b`.
  method R2_or(x: bv8) returns (r: bv8)
    requires x < 16                    // only the low 4 bits of x may be set
    ensures r as int == x as int + 128
  {
    r := x;
    r := r | 0x80;                     // ◀ R2
    // ? assert r >> 7 == 1;
    // ? assert r & 0x0F == x;
    // ? assert (x | 1) as int == x as int + 1;
    // ? assert !x == x ^ 0xFF;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 the other way round: split a halfword w into its high and low bytes. `>>` brings
  // the high byte down, `&` with 0xFF keeps the low byte. Converting to the NARROWER bv8 with `as`
  // is allowed only when the verifier can show the value fits (below 256); here it can.
  method W1_split(w: bv16) returns (hi: bv8, lo: bv8)
    ensures 256 * (hi as int) + lo as int == w as int
  {
    hi, lo := 0, 0;
    // ? assert w >> 8 < 256;
    hi := (w >> 8) as bv8;             // ◀ W1
    lo := (w & 0xFF) as bv8;           // ◀ W1
  }
}
