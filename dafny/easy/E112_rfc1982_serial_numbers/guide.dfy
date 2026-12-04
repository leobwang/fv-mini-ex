/* Guide for E112 (Serial-number comparison is not an order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows an alternative proof on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E112_rfc1982_serial_numbers/guide.dfy` verifies
    the file as it stands; `tools/guide_sync.py -v dafny E112` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a "close by" relation on bytes (no serial numbers, no wrap-around).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, `assert`, `predicate`, `const`,
datatypes with plain constructors), and subset types `type T = x: X | P(x)`.
*/
module E112Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Rock-paper-scissors: Beats(x, y) says hand x beats hand y. Each hand beats exactly one other.
  datatype Hand = Rock | Paper | Scissors
  predicate Beats(x: Hand, y: Hand)
  {
    (x == Paper && y == Rock) || (x == Scissors && y == Paper) || (x == Rock && y == Scissors)
  }

  // Byte = an int in [0, 256). Near(a, b) says b is above a by less than 100.
  const K: int := 0x100           // 256
  type Byte = x: int | 0 <= x < K
  predicate Near(a: Byte, b: Byte) { a < b && b - a < 100 }

  // ==== Part R ===============================================================================

  // R1 · `assert P(t1, t2, t3);` before an `exists x, y, z :: P(x, y, z)` goal changes the
  // CONTEXT. The verifier never invents a witness: it tries only values that already occur in the
  // proof, inside the function applications it watches for that exists. With several variables,
  // EVERY variable must be pinned by such a term. Asserting the whole body at concrete hands puts
  // all three in. Asserting one conjunct pins only two of them, and the exists stays unproved. A
  // wrong witness makes the assert itself fail.
  lemma R1_cycle()
    ensures exists x: Hand, y: Hand, z: Hand :: Beats(x, y) && Beats(y, z) && Beats(z, x)
  {
    // ? assert Beats(Rock, Paper) && Beats(Paper, Scissors) && Beats(Scissors, Rock);
    assert Beats(Paper, Rock) && Beats(Rock, Scissors) && Beats(Scissors, Paper);   // ◀ R1
    // ? assert Beats(Paper, Scissors);
  }
  // ? lemma R1_one_conjunct() ensures exists x: Hand, y: Hand, z: Hand :: Beats(x, y) && Beats(y, z) && Beats(z, x) { assert Beats(Paper, Rock); }

  // R2 · integer literals, `const` and subset types change nothing by themselves: the CONTEXT
  // already knows them. `0x100` is 256 in hex, and `_` may separate digits (`0x1_0000`). A
  // `const` is known to equal its value everywhere. Arithmetic and comparisons on literals,
  // and predicates applied to literals, are worked out with no step. A literal given a subset
  // type is checked against its constraint at once. Watch the strict `<` at the edge:
  // Near(0, 100) is false. (This entry has no step: every probe is either known or false.)
  lemma R2_literals()
  {
    // ? assert K == 256;
    // ? assert 0x8000 * 2 == 0x1_0000;
    // ? var bad: Byte := 0x100;
    // ? assert Near(0, 99);
    // ? assert Near(0, 100);
    // ? assert !Near(99, 0);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Near is no total order: two different bytes can be near in neither direction.
  // A pair exactly 100 apart is the closest such tie; a pair 99 apart is no witness.
  lemma W1_tie()
    ensures exists a: Byte, b: Byte :: a != b && !Near(a, b) && !Near(b, a)
  {
    // ? assert 0 != 99 && !Near(0, 99) && !Near(99, 0);
    assert 0 != 100 && !Near(0, 100) && !Near(100, 0);   // ◀ W1
  }
}
