/* Guide for E072 (Even by rules).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E072_least_predicate/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E072` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no even numbers).
Assumed: Dafny basics (predicates, `requires`/`ensures`, lemmas that call themselves, `%`).
*/
module E072Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Hop(n): a frog starts on square 1 and may jump 3 squares forward. Two rules: 1 is a Hop square;
  // if n - 3 is a Hop square, so is n. `least predicate` makes Hop(n) true exactly when n is
  // reached by using the rules finitely often (a finite DERIVATION): 1, 4, 7, 10, … Over int,
  // n - 3 never stops going down, so only `least` makes the definition mean anything: Hop(-2)
  // is false, because no finite chain of rules ends at -2.
  least predicate Hop(n: int) { n == 1 || Hop(n - 3) }

  // ==== Part R ===============================================================================

  // R1 · `least lemma L(n) requires Hop(n) ensures Q(n)` changes the CONTEXT and the GOAL LIST: it
  // is an induction on the derivation of Hop(n). Dafny gives the lemma a hidden depth _k (of type
  // ORDINAL; read it as a nat). Inside the body, the `requires` is known as the PREFIX predicate
  // Hop#[_k](n), "Hop(n) has a derivation of depth at most _k". It unfolds one rule:
  // n == 1 || Hop#[_k - 1](n - 3). A recursive call L(m) is a call at depth _k - 1, so its
  // `requires` is Hop#[_k - 1](m): you may call the lemma exactly on what the last rule used, and
  // no `decreases` is needed.
  // `{:induction false}`: otherwise Dafny tries this induction by itself and the call is not needed.
  least lemma {:induction false} R1_hop(n: int)
    requires Hop(n)
    ensures n % 3 == 1
  {
    // ? assert Hop#[_k] (n);
    if n != 1 {
      // ? assert Hop#[_k - 1] (n - 3);
      R1_hop(n - 3);                    // ◀ R1
      // ? R1_hop(n);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 from an ordinary lemma. Outside a least lemma, Hop(n) means the whole predicate, and a
  // call R1_hop(n) needs just that. Recursion on n itself does not work here: n is an int, the
  // default measure of an ordinary lemma is its parameter n, and n - 3 is not bounded below. The
  // least lemma's hidden depth _k is what makes R1's call terminate.
  lemma W1_plain(n: int)
    requires Hop(n)
    ensures n % 3 == 1
  {
    R1_hop(n);                          // ◀ W1
    // ? if n != 1 { W1_plain(n - 3); }
  }

  // W2 · R1 to rule a value OUT. A least predicate is false wherever no derivation exists, but the
  // verifier cannot see that by unfolding (0, -3, -6, … never stops). Assume Hop(m) for a
  // multiple of 3 and call the least lemma: its ensures contradicts m % 3 == 0.
  lemma W2_never(k: int)
    ensures !Hop(3 * k)
  {
    // ? assert !Hop(3 * k);
    if Hop(3 * k) {
      R1_hop(3 * k);                    // ◀ W2
    }
  }
}
