/* Guide for M119 (Instruction decode round trip).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M119_instruction_decode_round_trip/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M119` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (an 8-bit format
with one constructor, a 32-bit format with two).
Part W: entries combined, on the 8-bit format: both directions of its round trip.
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `match`), and bitvectors
with `<<`, `>>`, `&`, `|` (M117).
`as` is banned in the exercise and so in this file too.
*/
module M119Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Maybe is the guide's Option: Just(v) is a result, Nothing is "no result".
  datatype Maybe<T> = Nothing | Just(v: T)

  // An 8-bit format with one constructor: bits [7:6] hold the tag, which must be 1; [5:3] hold x
  // and [2:0] hold y, 3 bits each. Pack8 is ghost, like the exercise's Encode; Unpack8 is code.
  datatype Pair = Pair(x: bv8, y: bv8)

  ghost function Pack8(p: Pair): bv8 { (1 << 6) | (p.x << 3) | p.y }

  function Unpack8(b: bv8): Maybe<Pair> {
    if b >> 6 == 1 then Just(Pair((b >> 3) & 7, b & 7)) else Nothing
  }

  // A 32-bit memory command with two constructors: bits [31:30] hold the tag (1 Ld, 2 St),
  // [29:16] a 14-bit register field r and [15:0] a 16-bit address a. Tags 0 and 3 are not
  // commands, so Unpack32 gives Nothing for them.
  datatype Mem = Ld(r: bv32, a: bv32) | St(r: bv32, a: bv32)

  ghost function Pack32(m: Mem): bv32 {
    match m
    case Ld(r, a) => (1 << 30) | (r << 16) | a
    case St(r, a) => (2 << 30) | (r << 16) | a
  }

  function Unpack32(w: bv32): Maybe<Mem> {
    var t, r, a := w >> 30, (w >> 16) & 0x3FFF, w & 0xFFFF;
    if t == 1 then Just(Ld(r, a)) else if t == 2 then Just(St(r, a)) else Nothing
  }

  // ==== Part R ===============================================================================

  // R1 · `(b >> k) & m` extracts a field, and as a requires it changes the CONTEXT. `>> k` moves
  // bit k down to bit 0 and fills with zeros from the top; `& m` with m = 2^width - 1 (here 7,
  // three ones) keeps the low `width` bits and clears the rest. So f is bits [5:3] of b. Without
  // the mask, the bits above the field (here [7:6]) come down with it.
  lemma R1_field(b: bv8, f: bv8)
    requires f == (b >> 3) & 7                   // ◀ R1
    ensures f < 8
    ensures (f << 3) == (b & 0x38)
  {
    // ? assert (b >> 3) < 8;
  }

  // R2 · `(x << k) | y` places fields side by side, and `requires y < 8` changes the CONTEXT:
  // y fits in the k = 3 bits below x, so `| y` does not touch x's bits and `& 7` gets y back. A
  // field that does not fit spills into its neighbour. The top field has the same problem at the
  // other end: bits shifted past bit 7 are lost.
  lemma R2_place(x: bv8, y: bv8)
    requires y < 8                               // ◀ R2
    ensures ((x << 3) | y) & 7 == y
  {
    // ? assert ((x << 3) | y) >> 3 == x;
  }

  // R3 · a separate lemma per constructor changes the GOAL LIST. Dafny sends a lemma body to the
  // solver as ONE query. With both constructors and their bitvector fields in that query, the
  // solver gives up: "Verification out of resource". `match m` alone does not help; a call to a
  // lemma stated over the fields of one constructor does: that lemma is its own, small query,
  // and the call adds its ensures to the context of the arm.
  lemma R3_LdBack(r: bv32, a: bv32)
    requires r < 0x4000 && a < 0x10000
    ensures Unpack32(Pack32(Ld(r, a))) == Just(Ld(r, a))
  {
  }

  lemma R3_StBack(r: bv32, a: bv32)
    requires r < 0x4000 && a < 0x10000
    ensures Unpack32(Pack32(St(r, a))) == Just(St(r, a))
  {
  }

  lemma R3_back(m: Mem)
    requires m.r < 0x4000 && m.a < 0x10000
    ensures Unpack32(Pack32(m)) == Just(m)
  {
    match m
    case Ld(r, a) =>
      R3_LdBack(r, a);                           // ◀ R3
    case St(r, a) =>
      R3_StBack(r, a);                           // ◀ R3
  }

  // R4 · `requires Unpack8(b) == Just(Pair(x, y))` changes the CONTEXT. Just and Pair are
  // constructors: two values built by the same constructor are equal exactly when their fields
  // are. So the requires names b's fields, x == (b >> 3) & 7 and y == b & 7, and says the tag
  // was 1, because Unpack8 returns Just only then.
  lemma R4_named(b: bv8, x: bv8, y: bv8)
    requires Unpack8(b) == Just(Pair(x, y))      // ◀ R4
    ensures b == (1 << 6) | (x << 3) | y
  {
    // ? assert b >> 6 == 1;
    // ? assert x < 8 && y < 8;
  }

  // ==== Part W ===============================================================================

  // W1 · R1, R2, R4: both directions of the 8-bit round trip. There: a Pair whose fields fit (R2)
  // comes back from Unpack8 (R1). Back: a byte that unpacks to p is Pack8(p), and p's fields
  // fit (R4). Here the lemmas are stated over a datatype value p, and their bodies are empty: one
  // constructor and 8 bits make a small query. The exercise has four constructors and 16 bits.
  lemma W1_there(p: Pair)
    requires p.x < 8 && p.y < 8                  // ◀ W1
    ensures Unpack8(Pack8(p)) == Just(p)
  {
  }

  lemma W1_back(b: bv8, p: Pair)
    requires Unpack8(b) == Just(p)               // ◀ W1
    ensures p.x < 8
    ensures p.y < 8
    ensures Pack8(p) == b
  {
  }
}
