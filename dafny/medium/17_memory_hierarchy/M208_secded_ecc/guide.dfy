/* Guide for M208 (SECDED memory ECC).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M208_secded_ecc/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M208` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a code that is not the exercise's (a triple-repetition code).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `if` expressions,
`var x := e; body` inside a function body) and bit-vectors (E070: bv8, `as`, `<<`, `>>`, `&`,
`|`, `^`).
*/
module M208Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Get(x, k): bit k of x (bit 0 is the lowest), as a bv8 that is 0 or 1.
  function Get(x: bv8, k: bv8): bv8
    requires k < 8
  {
    (x >> k) & 1
  }

  // ==== Part R ===============================================================================

  // R1 · a parity check `Get(x, i) ^ Get(x, j) ^ …` changes the CONTEXT: Chk1(x) is 1 exactly when
  // an odd number of the listed bits are set (^ on 0/1 values is addition mod 2). Flipping a bit
  // that the chain lists flips the check; flipping any other bit leaves it alone. So the check
  // "sees" exactly the bits in its chain. `x ^ m` flips the bits set in the mask m: 4 is bit 2.
  function Chk1(x: bv8): bv8
  {
    Get(x, 0)
    ^ Get(x, 2)                  // ◀ R1
    ^ Get(x, 4)
  }

  lemma R1_sees(x: bv8)
    ensures Chk1(x ^ 4) != Chk1(x)
  {
    // ? assert Chk1(x ^ 2) == Chk1(x);
    // ? assert Chk1(x) <= 1;
  }

  // R2 · `requires` on a bv8 parameter changes the CONTEXT: it names the error patterns the lemma
  // is about. A lemma with parameters claims its ensures for EVERY value allowed by its requires.
  // For a claim built from bit operations like these (no recursion, no long search), the verifier
  // checks all bv8 values by itself (it reasons bit by bit), so a true claim needs no proof steps.
  // Without the requires the claim covers e = 0 (no error), e = 4 (bit 2, not in the chain) or
  // e = 10 (bits 1 and 3: two flips that cancel), where it is false, and the verifier reports the
  // ensures.
  function Chk2(x: bv8): bv8 { Get(x, 1) ^ Get(x, 3) ^ Get(x, 5) }

  lemma R2_one(x: bv8, e: bv8)
    requires e in {2, 8, 32}                 // ◀ R2
    ensures Chk2(x ^ e) != Chk2(x)
  {
    // ? assert e != 0;
  }

  // Two DIFFERENT one-bit errors change the word, but a single parity check cannot see them: the
  // two flips cancel. With f1 == f2 the two flips undo each other, so the word does not change.
  lemma R2_two(x: bv8, f1: bv8, f2: bv8)
    requires f1 in {2, 8, 32} && f2 in {2, 8, 32}
    requires f1 != f2                        // ◀ R2
    ensures x ^ f1 ^ f2 != x && Chk2(x ^ f1 ^ f2) == Chk2(x)
  {
  }

  // R3 · `x ^ (1 << k)` flips bit k, for a bit position k computed at run time. A shift amount may
  // not exceed the width (8), and `1 << 8` is 0 (it flips nothing), so Toggle `requires k < 8`, the
  // bit positions that exist (Get needs the same). That requires changes the GOAL LIST: every call
  // Toggle(x, k) adds the goal k < 8 at that call.
  // A value built from three 0/1 bits with << and | is below 8, and the verifier knows it.
  function Toggle(x: bv8, k: bv8): bv8
    requires k < 8
  {
    x ^ (1 << k)
  }

  lemma R3_flip(x: bv8, k: bv8)
    requires k < 8                           // ◀ R3
    ensures Get(Toggle(x, k), k) != Get(x, k)
  {
    // ? assert Toggle(Toggle(x, k), k) == x;
    // ? assert Toggle(x, k) == x + (1 << k);
    // ? assert Get(x, 0) | (Get(x, 1) << 1) | (Get(x, 2) << 2) < 8;
  }

  // R4 · a result datatype and a guard line `if c then Bad else` changes the CONTEXT: the function's
  // value is Bad when c holds, and the rest of the body is reached only when c is false. Here: an
  // even-parity code on 4 data bits (bit 4 is the parity of bits 0..3). Open rejects a word whose
  // 5 bits have odd parity. Comparisons bind looser than ^, so `a ^ b == 1` is `(a ^ b) == 1`.
  datatype Verdict = Good(v: bv8) | Bad

  ghost function Seal(d: bv8): bv8
    requires d < 16
  {
    d | ((Get(d, 0) ^ Get(d, 1) ^ Get(d, 2) ^ Get(d, 3)) << 4)
  }

  function Open(w: bv8): Verdict
  {
    if Get(w, 0) ^ Get(w, 1) ^ Get(w, 2) ^ Get(w, 3) ^ Get(w, 4) == 1 then Bad else   // ◀ R4
    Good(w & 0x0F)
  }

  lemma R4_flags(d: bv8, e: bv8)
    requires d < 16 && e in {1, 2, 4, 8, 16}
    ensures Open(Seal(d) ^ e) == Bad
  {
    // ? assert Open(Seal(d)) == Good(d);
    // ? assert Open(Seal(d) ^ 1 ^ 2) == Bad;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: syndrome decoding of the triple-repetition code (one data bit b, copied
  // into bits 0, 1 and 2). Two pair checks, a = bit 0 ^ bit 1 and c = bit 1 ^ bit 2, form the
  // SYNDROME s = a | (c << 1). A one-bit error in bit 0, 1 or 2 makes s 1, 3 or 2: each error has
  // its own syndrome, so a table of three lines says which bit to flip back. Every table line is
  // needed. Two errors give the syndrome of the third bit, so this code MIScorrects them.
  ghost function Rep(b: bv8): bv8
    requires b < 2
  {
    b | (b << 1) | (b << 2)
  }

  function Vote(w: bv8): Verdict
  {
    var s := (Get(w, 0) ^ Get(w, 1)) | ((Get(w, 1) ^ Get(w, 2)) << 1);
    var c :=
      if s == 1 then Toggle(w, 0)
      else if s == 3 then Toggle(w, 1)       // ◀ W1
      else if s == 2 then Toggle(w, 2)
      else w;
    Good(c)
  }

  lemma W1_repairs(b: bv8, e: bv8)
    requires b < 2 && e in {1, 2, 4}
    ensures Vote(Rep(b) ^ e) == Good(Rep(b))
  {
    // ? assert Vote(Rep(b)) == Good(Rep(b));
    // ? assert Vote(Rep(b) ^ 1 ^ 2) == Good(Rep(b));
  }
}
