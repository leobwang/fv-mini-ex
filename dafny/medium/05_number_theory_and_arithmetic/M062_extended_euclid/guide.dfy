/* Guide for M062 (Extended Euclid (Bezout coefficients)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M062_extended_euclid/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M062` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: coin sums
(3 * i + 5 * j), a counter that grows, and perfect squares. No gcd and no divisors. Part W: W1
chains R1 and R4 in the SKELETON's order (base-case witness, recursive call, forall statement after
the if), on powers of a perfect square.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `if`, `assert`, `var x :| P(x);`),
an `exists` goal proved by asserting its body with the witness written out, and what the verifier
knows about `/` and `%` (x == (x / m) * m + x % m for m > 0).
*/
module M062Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Square(n): n is a perfect square, k * k for some integer k. Like most predicates in this topic
  // it says "there is some k", and the verifier never invents that k by itself.
  ghost predicate Square(n: int) { exists k :: n == k * k }

  // The product of two squares is a square. Proved here; R3 and R4 call it.
  lemma SquareMul(p: int, q: int)
    requires Square(p) && Square(q)
    ensures Square(p * q)
  {
    var i :| p == i * i;
    var j :| q == j * j;
    assert p * q == (i * j) * (i * j);
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive call with several out-parameters, `u, v := M(e);`, changes the CONTEXT: M's
  // ensures at the argument e become known, about the names u, v you bound. That is the induction
  // hypothesis of a recursive method: here, 3 * i' + 5 * j' == n - 3. Its requires at e become a
  // goal first, and so does termination: the argument must be smaller in M's `decreases` measure.
  // Usually you declare and call at once, `var i', j' := R1_coins(n - 3);`. Here i', j' are
  // declared first (as 0) only so that the file still resolves when the step is commented out.
  method R1_coins(n: nat) returns (i: nat, j: nat)
    requires n >= 8
    ensures 3 * i + 5 * j == n
  {
    if n == 8 {
      i, j := 1, 1;
    } else if n == 9 {
      i, j := 3, 0;
    } else if n == 10 {
      i, j := 0, 2;
    } else {
      var i', j' := 0, 0;
      // ? i', j' := R1_coins(n);
      i', j' := R1_coins(n - 3);       // ◀ R1
      // ? assert 3 * i' + 5 * j' == n - 3;
      i, j := i' + 1, j';
    }
  }

  // R2 · `decreases e` changes the GOAL LIST: every recursive call must make e smaller (and keep it
  // >= 0), and nothing else is compared. Without it, Dafny compares all parameters in order,
  // (a, b), lexicographically: the call R2_measure(a + b, b - 1) makes a LARGER, so that default
  // measure does not drop even though b does.
  method R2_measure(a: nat, b: nat) returns (s: nat)
    ensures s >= a + b
    decreases b                        // ◀ R2
  {
    if b == 0 {
      s := a;
    } else {
      // ? s := R2_measure(a, b);
      s := R2_measure(a + b, b - 1);
    }
  }

  // R3 · a lemma call at a term that EQUALS your goal's term changes the CONTEXT. SquareMul(p, q)
  // speaks about p * q; called at (x / m, m) it says Square((x / m) * m). The verifier knows
  // x == (x / m) * m + x % m, here with x % m == 0, so it rewrites that to Square(x) by itself.
  // You choose the arguments so that the lemma's term becomes your term.
  lemma R3_call_at_an_equal_term(x: int, m: int)
    requires m > 0 && x % m == 0
    requires Square(m) && Square(x / m)
    ensures Square(x)
  {
    // ? assert Square(x);
    // ? SquareMul(x, m);
    SquareMul(x / m, m);               // ◀ R3
  }

  // R4 · `forall n | R(n) ensures Q(n) { L(n); }` (a forall statement) changes the CONTEXT: for an
  // arbitrary n with R(n), the body proves Q(n), here by one lemma call at n; afterwards
  // `forall n :: R(n) ==> Q(n)` is known. That is how an ensures of the form `forall n :: …` gets
  // proved: one call for EVERY n at once. The fact is then used at terms already in the proof.
  lemma R4_forall_statement(p: int)
    requires Square(p)
    ensures forall n :: Square(n) ==> Square(n * p)
  {
    forall n | Square(n) ensures Square(n * p) {
      // ? assert Square(n);
      SquareMul(n, p);                 // ◀ R4
    }
    // ? assert Square(p * p);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4, in the SKELETON's order: a recursive method whose result r is a product of
  // copies of the square p, with an ensures over EVERY square q. The base case supplies its
  // witness (Square(1) is an exists: the verifier does not invent k == 1). The recursive call
  // (R1) brings in both of its ensures about r'. Square(p * r') then needs no call of its own: it
  // is the call's forall ensures used at q := p, a term already in the proof (R4's last probe).
  // A forall statement after the if proves this call's forall ensures on both paths (R4).
  // r' is declared first (as 0) only so that the file still resolves when the call is commented
  // out.
  method W1_power(p: int, n: nat) returns (r: int)
    requires Square(p)
    ensures Square(r)
    ensures forall q :: Square(q) ==> Square(q * r)
  {
    if n == 0 {
      r := 1;
      assert 1 == 1 * 1;               // ◀ W1
    } else {
      var r' := 0;
      r' := W1_power(p, n - 1);        // ◀ W1
      r := p * r';
      // ? assert Square(p * r');
    }
    forall q | Square(q) ensures Square(q * r) {
      SquareMul(q, r);                 // ◀ W1
    }
  }
}
