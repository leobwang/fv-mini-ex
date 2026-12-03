/* Guide for E020 (Positive integers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). Some probes are a
    broken alternative on purpose (a type with no witness, a value outside its type).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E020_positive_type/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E020` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no positive integers).
Assumed: Dafny basics (methods, functions, `requires`/`ensures`, `if`, `int`).
*/
module E020Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odd: the odd integers (negative ones too). Dafny's % is Euclidean: for a positive divisor the
  // result is in 0 .. divisor-1, so -7 % 2 == 1 (not -1 as in C, Java or Rust), and x % 2 == 1
  // holds for every odd x. Its values are ints, so they mix with ints freely.
  // 0 is not odd, so the declaration names another value of the type: the witness.
  type Odd = x: int | x % 2 == 1
    witness 1

  // Digit: the integers 0 .. 9. It contains 0, so it needs no witness clause.
  type Digit = x: int | 0 <= x < 10

  // ==== Part R ===============================================================================

  // R1 · `type T = x: int | P(x) witness w` declares a subset type: the ints that satisfy P. It
  // changes the CONTEXT: for every value p of type T, the verifier knows P(p) wherever p appears,
  // and since p is an int, `n == p` hands that fact to any int n. The declaration also has a goal
  // of its own: T must have a value. Dafny tries 0 by default ("cannot find witness … only tried
  // 0"); `witness w` names another candidate, and then w must satisfy P.
  // ? type NoWitness = x: int | x % 2 == 1
  // ? type BadWitness = x: int | x % 2 == 1 witness 2
  // ? type OtherWitness = x: int | x % 2 == 1 witness -7
  lemma R1_member(p: Odd, n: int)
    requires n == p          // ◀ R1
    ensures n % 2 == 1
  {
    // ? assert p % 2 == 1;
  }

  // R2 · a value stored into a subset type (assigned to a variable of the type, returned as the
  // result, passed as an argument) changes the GOAL LIST: the verifier must prove the value
  // satisfies the constraint, reported as "value does not satisfy the subset constraints of 'T'".
  // It proves it from what it knows, here the constraint of the parameter p (R1). The sum of two
  // values of a type need not be in the type: odd + odd is even.
  // ? function Sum2(p: Odd, q: Odd): Odd { p + q }
  // ? function Triple(p: Odd): Odd { 3 * p }
  method R2_next(p: Odd) returns (q: Odd)
    ensures q == p + 2
  {
    q := p;
    // ? q := p + 1;
    q := p + 2;              // ◀ R2
  }

  // R3 · `nat` is a built-in subset type: `x: int | 0 <= x`. Subtraction on ints never wraps, so
  // `n - 3` with n: nat is an int that may be negative: storing it into a nat is the R2 goal
  // `n - 3 >= 0`. The context must supply it, here the `if` guard.
  method R3_drop3(n: nat) returns (r: nat)
    ensures n >= 3 ==> r + 3 == n
  {
    r := 0;
    // ? r := n - 3;
    if n >= 3 {
      // ? assert n - 3 >= 0;
      r := n - 3;            // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the complement 9 - d of a digit is a digit. The goal 0 <= 9 - d < 10 comes from
  // the result type (R2) and is proved from the constraint of the parameter (R1); no `requires`.
  method W1_complement(d: Digit) returns (c: Digit)
    ensures c + d == 9
  {
    c := 0;
    // ? c := 10 - d;
    // ? assert 0 <= 9 - d < 10;
    c := 9 - d;              // ◀ W1
  }
}
