/* Guide for E032 (Call a lemma).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E032_call_a_lemma/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E032` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sum 1 + 2 + ... + n).
Assumed: Dafny basics (methods, `requires`/`ensures`, recursive functions, lemmas, `nat`).
*/
module E032Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odds(n) = 1 + 3 + 5 + ... + (2n - 1), the sum of the first n odd numbers, defined by
  // recursion. OddsSquare is a lemma, already proved, that gives its closed form n * n.
  function Odds(n: nat): nat { if n == 0 then 0 else Odds(n - 1) + 2 * n - 1 }

  lemma OddsSquare(n: nat)
    ensures Odds(n) == n * n
  {
    if n > 0 { OddsSquare(n - 1); }
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma call `L(x);` inside a method changes the CONTEXT: L's `ensures` at x become known
  // facts from that line on (L's `requires` at x would become a goal). On its own the verifier
  // unfolds a recursive function a bounded number of levels on a symbolic n (here one or two,
  // never all the way; fully on a literal such as 3), so it never reaches the closed form by
  // itself. Lemmas are ghost: the call costs nothing at run time.
  method R1_call(n: nat) returns (r: nat)
    ensures r == Odds(n)
  {
    // ? assert n > 0 ==> Odds(n) == Odds(n - 1) + 2 * n - 1;
    // ? assert Odds(3) == 9;
    r := n * n;
    // ? assert r == Odds(n);
    OddsSquare(n);         // ◀ R1
    // ? assert Odds(n) == r;
  }

  // R2 · the argument of the call changes the CONTEXT: `L(e);` makes L's `ensures` known with e
  // in place of the parameter, and nothing about other arguments. Call the lemma at the argument the goal
  // mentions: here Odds(2 * n), so OddsSquare(2 * n).
  method R2_argument(n: nat) returns (r: nat)
    ensures r == Odds(2 * n)
  {
    r := 4 * n * n;
    OddsSquare(2 * n);     // ◀ R2
    // ? assert Odds(2 * n) == 2 * n * (2 * n);
    // ? assert Odds(n) == n * n;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: two calls at two arguments. A lemma's facts are about Odds, not about r, so the
  // call may come before or after the assignment to r: anywhere before the end of the method.
  method W1_two_calls(m: nat, n: nat) returns (r: nat)
    ensures r == Odds(m) + Odds(n)
  {
    OddsSquare(m);         // ◀ W1
    r := m * m + n * n;
    // ? assert r == Odds(m) + n * n;
    OddsSquare(n);         // ◀ W1
  }
}
