/* Guide for E090 (C-style truncated division).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E090_truncated_division/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E090` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects: other remainder
ranges (d .. 2d - 1, and the "balanced" range around 0), never the C one. Part W is left out:
the exercise itself is the combination of R1, R2 and R3.
Assumed: Dafny basics (methods, `requires`/`ensures`, `if`), several out-parameters and the
simultaneous assignment `q, r := e1, e2;` (E022).
*/
module E090Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry divides an int x by an int d > 0 (d for the divisor) and asks for a
  // quotient q and a remainder r with x == q * d + r, each entry with its own range for r.

  // ==== Part R ===============================================================================

  // R1 · `x / d` and `x % d` with `d > 0` change the CONTEXT. Dafny's division is Euclidean: the
  // verifier knows, with no step and for a symbolic d, that x == (x / d) * d + x % d and that
  // 0 <= x % d < d, also when x < 0. So x / d rounds DOWN (toward minus infinity), not toward zero.
  // `d != 0` is all that `/` and `%` need to be defined; the range 0 .. d - 1 needs `d > 0`.
  lemma R1_euclid(x: int, d: int)
    requires d != 0
    requires d > 0              // ◀ R1
    ensures 0 <= x % d < d
  {
    // ? assert -7 / 3 == -3;
    // ? assert -7 % 3 == 2;
    // ? assert -7 / 3 == -2;
    // ? assert -7 % 3 == -1;
    // ? assert x == (x / d) * d + x % d;
  }

  // R2 · `q, r := q - 1, r + d;` (shifting the pair by one d) changes the CONTEXT: q and r change
  // together, and x == q * d + r still holds afterwards. The verifier does the arithmetic,
  // (q - 1) * d + (r + d) == q * d + r, by itself. Shifting the other way, `q + 1, r - d`,
  // works the same. Here the shift moves r from 0 .. d - 1 to d .. 2d - 1.
  method R2_shift(x: int, d: int) returns (q: int, r: int)
    requires d > 0
    ensures x == q * d + r
    ensures d <= r < 2 * d
  {
    q, r := x / d, x % d;
    q, r := q - 1, r + d;       // ◀ R2
    // ? assert x == q * d + r;
    // ? assert r == x % d;
  }

  // R3 · `if c { … }` with no `else` changes the CONTEXT: c is known inside the block, !c on the
  // path that skips it, and every ensures is checked on both paths. After the `if`, only what
  // holds on both paths is known. Here a conditional shift moves r into the balanced range
  // -d < 2 * r <= d: only a remainder above d / 2 is shifted down by d.
  method R3_balanced(x: int, d: int) returns (q: int, r: int)
    requires d > 0
    ensures x == q * d + r
    ensures -d < 2 * r <= d
  {
    q, r := x / d, x % d;
    if 2 * r > d { q, r := q + 1, r - d; }   // ◀ R3
    // ? assert 2 * r > d;
    // ? assert r == x - q * d;
    // ? if 2 * r == d { q, r := q + 1, r - d; }
  }
}
