/* Guide for M069 (Reachability).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M069_reachability/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M069` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Ev, no steps of 3 and 5).
Assumed: Dafny basics (functions, predicates, lemmas, `requires`/`ensures`, `if`, recursion on `nat`).
*/
module M069Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Hop(x, y): y can be reached from x on the graph of the integers with edges x -> x + 2 and
  // x -> x + 7. A `least predicate` is the SMALLEST predicate closed under its rules: Hop(x, y)
  // holds only when finitely many rule uses (a derivation) lead from x to y.
  least predicate Hop(x: int, y: int) { x == y || Hop(x + 2, y) || Hop(x + 7, y) }

  // Pow2(n): n is a power of two. One rule besides the base case: halve an even number.
  least predicate Pow2(n: int) { n == 1 || (n % 2 == 0 && Pow2(n / 2)) }

  // OddZ(n): the smallest set containing 1 and closed under n - 2 and n + 2 (the odd integers).
  least predicate OddZ(n: int) { n == 1 || OddZ(n - 2) || OddZ(n + 2) }

  // Pow(k) = 2^k.
  function Pow(k: nat): int { if k == 0 then 1 else 2 * Pow(k - 1) }

  // ==== Part R ===============================================================================

  // R1 · a `least predicate` changes the CONTEXT: P(args) is known to equal its body, and the
  // verifier unfolds that about two levels by itself. A derivation of two steps (edges) is found
  // automatically (Hop(x, x + 9): 2 then 7); a longer one needs intermediate points asserted
  // from the far end back. A NEGATIVE fact (no derivation exists) is never found by unfolding:
  // that needs a least lemma (R2).
  lemma R1_unfold(x: int)
  {
    // ? assert Hop(x, x + 9);
    // ? assert Hop(x, x + 6);
    // ? assert !Hop(x, x - 1);
  }

  // The three-edge derivation 2, 2, 2: assert the derivation from the point one edge after the
  // start; then Hop(x, x + 6) is one unfolding away.
  lemma R1_derive(x: int)
    ensures Hop(x, x + 6)
  {
    assert Hop(x + 2, x + 6);         // ◀ R1
  }

  // R2 · `least lemma {:induction false}` plus a recursive call changes the CONTEXT. A least lemma
  // whose `requires` is P(n) proves its `ensures` by induction on the DERIVATION of P(n): the body
  // may call the lemma on any premise of the rule that fired, even when the argument (an int, here
  // n / 2) has no lower bound. The call adds the `ensures` at the premise. `{:induction false}`
  // turns off Dafny's automatic induction, which proves this lemma with an empty body (R2_auto).
  least lemma {:induction false} R2_pow2_pos(n: int)
    requires Pow2(n)
    ensures n >= 1
  {
    if n != 1 {
      // ? assert Pow2(n / 2);
      // ? assert n / 2 >= 1;
      R2_pow2_pos(n / 2);             // ◀ R2
    }
  }

  // The same statement without the attribute: automatic induction proves it alone.
  least lemma R2_auto(n: int)
    requires Pow2(n)
    ensures n >= 1
  {
  }

  // R3 · building a derivation by recursion changes the CONTEXT. To prove P(f(k)) for every k,
  // write an ordinary `{:induction false}` lemma that calls itself on k - 1: the call adds
  // P(f(k - 1)), and one unfolding of P (R1) turns that into P(f(k)).
  lemma {:induction false} R3_pow_is_pow2(k: nat)
    ensures Pow2(Pow(k))
  {
    if k > 0 {
      // ? assert Pow2(Pow(k - 1));
      R3_pow_is_pow2(k - 1);          // ◀ R3
    }
  }

  // R4 · a case split on the rule that fired changes the CONTEXT. With two recursive rules, the
  // verifier knows only that ONE of the premises holds. `if P(premise1) { L(premise1); } else
  // { L(premise2); }`: in each branch the call's `requires` is known, so the call is allowed.
  least lemma {:induction false} R4_odd(n: int)
    requires OddZ(n)
    ensures n % 2 == 1
  {
    if n != 1 {
      // ? assert OddZ(n - 2) || OddZ(n + 2);
      if OddZ(n - 2) {
        R4_odd(n - 2);                // ◀ R4
      } else {
        // ? R4_odd(n - 2);
        R4_odd(n + 2);                // ◀ R4
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: every distance 6 + 2n is a Hop. Recursion on n with the START POINT moved one
  // edge along: the call from x + 2 gives Hop(x + 2, x + 6 + 2 * n), and one unfolding gives it
  // from x. The base case is a three-edge derivation, so it needs an intermediate point (R1).
  // The measure is n, not Dafny's default (the parameters in order, starting with x, which grows
  // and has no lower bound): `decreases n`.
  lemma {:induction false} W1_hop_far(x: int, n: nat)
    ensures Hop(x, x + 6 + 2 * n)
    decreases n                       // ◀ W1
  {
    if n == 0 {
      assert Hop(x + 4, x + 6);       // ◀ W1
    } else {
      // ? assert Hop(x + 2, x + 6 + 2 * n);
      W1_hop_far(x + 2, n - 1);       // ◀ W1
    }
  }
}
