/* Guide for E054 (Split and rotate with a tuple).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E054_tuple_destructuring/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E054` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sequences, no rotation).
Assumed: Dafny basics (functions and methods, `requires`/`ensures`, sequences and slices, `nat`,
`/` and `%`).
*/
module E054Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // DivMod10(n) = (n / 10, n % 10): the number n without its last decimal digit, and that digit.
  // Its result type is a pair (R1), and its ensures names the two components with a `var` (R1).
  function DivMod10(n: nat): (nat, nat)
    ensures var (q, d) := DivMod10(n); n == 10 * q + d && d < 10
  {
    (n / 10, n % 10)
  }

  // ==== Part R ===============================================================================

  // R1 · tuples. `(A, B)` is the type of pairs, `(a, b)` builds one, `p.0` and `p.1` are its
  // components. `var (x, y) := e;` (a statement) and `var (x, y) := e; body` (an expression, as in
  // an ensures) name both components at once. Destructuring changes the CONTEXT: afterwards the
  // verifier knows x == e.0 and y == e.1. Names bind BY POSITION, not by meaning.
  method R1_tuple(n: nat) returns (p: (nat, nat))
    ensures var (q, d) := p; n == 10 * q + d && d < 10
  {
    p := (0, n);
    // ? assert p.0 == 0 && p.1 == n;
    // ? assert p.1 < 10;
    p := (n / 10, n % 10);              // ◀ R1
    var (q, d) := p;
    // ? assert q == p.0 && d == p.1;
    // ? assert d < 10;
    // ? assert var (a, b) := p; a == n / 10;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 with a call: destructure the pair a function returns, `var (q, d) := DivMod10(n);`.
  // Afterwards the verifier knows q == DivMod10(n).0, d == DivMod10(n).1, and DivMod10's ensures
  // at n, written about q and d. Then use the component you need.
  method W1_drop_digit(n: nat) returns (m: nat)
    ensures 10 * m <= n < 10 * m + 10
  {
    m := n;
    var (q, d) := DivMod10(n);
    // ? assert n == 10 * q + d && d < 10;
    // ? assert DivMod10(n) == (q, d);
    m := q;                             // ◀ W1
    // ? m := d;
  }
}
