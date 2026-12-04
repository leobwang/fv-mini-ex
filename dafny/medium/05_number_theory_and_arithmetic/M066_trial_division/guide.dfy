/* Guide for M066 (Trial division up to sqrt(n)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M066_trial_division/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M066` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: remainders of
c * x over two windows of m numbers, the quotient of p by m, the remainder of y * m + r + 5,
and a search for a number ending in the digit 7. No primes and no divisors. Part W is left out:
the exercise itself is the combination of R1–R4.
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `if`, `while` loops with invariants,
`assert`), and from division_is_unique: the mod toolkit, a lemma call at chosen arguments, and a
branch closed by a call that contradicts what is known there.
*/
module M066Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The mod toolkit, the same lemmas the exercise has as GIVEN (proved in division_is_unique).
  lemma MulLe(a: int, b: int, c: int)
    requires a <= b && c >= 0
    ensures a * c <= b * c
  {
  }

  lemma DivModUnique(x: int, m: int, q: int, r: int)
    requires m > 0 && 0 <= r < m && x == q * m + r
    ensures x / m == q && x % m == r
  {
    if q > x / m {
      MulLe(x / m + 1, q, m);
    } else if q < x / m {
      MulLe(q + 1, x / m, m);
    }
  }

  lemma ModAddMul(a: int, k: int, m: int)
    requires m > 0
    ensures (a + k * m) % m == a % m
  {
    DivModUnique(a + k * m, m, a / m + k, a % m);
  }

  // ==== Part R ===============================================================================

  // R1 · a forall statement whose body has a case split, `forall x | R(x) ensures Q(x) { if c { … } }`,
  // changes the GOAL: inside, Q(x) for one arbitrary x with R(x); afterwards the CONTEXT holds
  // forall x :: R(x) ==> Q(x). Only the case the context does not cover needs a step. Here the
  // requires covers x < m: it is a forall, and the verifier uses it at x because the goal
  // mentions the term c * x (the requires' trigger). For x >= m, the requires answers at x - m
  // as soon as c * (x - m) appears (third probe); what is missing is the link between the
  // remainders of c * x and c * (x - m), and a toolkit call supplies it.
  lemma R1_forall_cases(c: int, m: int)
    requires m > 0
    requires forall x :: 0 <= x < m ==> (c * x) % m != 1
    ensures forall x :: 0 <= x < 2 * m ==> (c * x) % m != 1
  {
    // ? assert (c * m) % m != 1;
    forall x | 0 <= x < 2 * m ensures (c * x) % m != 1 {
      // ? assert x < m ==> (c * x) % m != 1;
      if x >= m {
        // ? assert (c * (x - m)) % m != 1;
        ModAddMul(c * (x - m), c, m);            // ◀ R1
      }
    }
  }

  // R2 · a bound on an unknown factor, from one MulLe call in the branch where the bound FAILS,
  // changes the CONTEXT. The verifier knows p == (p / m) * m + p % m and 0 <= p % m < m, but
  // reading a lower bound on p / m off that product is nonlinear (the first probe runs out of
  // resource). In the branch where the bound fails, p / m + 1 <= k, and MulLe multiplies that
  // by m: (p / m + 1) * m <= k * m <= p, while p < (p / m) * m + m. The branch is impossible,
  // and after the `if` the bound is known. Outside the branch the call's requires is not known.
  lemma R2_bound_a_factor(p: int, k: int, m: int)
    requires m > 0 && k * m <= p
    ensures k <= p / m
  {
    // ? assert k <= p / m;
    // ? MulLe(p / m + 1, k, m);
    if p / m < k {
      MulLe(p / m + 1, k, m);                    // ◀ R2
      // ? assert false;
    }
  }

  // R3 · a toolkit call turns an equation p == y * m + r into a fact about remainders by m, and
  // changes the CONTEXT. The verifier knows the equation, but not what it says about % m (that is
  // the uniqueness of division_is_unique). Write the number whose remainder you want as
  // (what is left) + y * m: ModAddMul at (what is left, y, m) removes the multiple. The verifier
  // matches r + 5 + y * m with p + 5 by itself. DivModUnique would need 0 <= r < m, which is not
  // known here (the probe).
  lemma R3_remove_a_multiple(p: int, y: int, r: int, m: int)
    requires m > 0 && p == y * m + r
    ensures (p + 5) % m == (r + 5) % m
  {
    // ? DivModUnique(p, m, y, r);
    ModAddMul(r + 5, y, m);                      // ◀ R3
  }

  // R4 · `while d * d <= N` with `invariant forall e :: 0 <= e < d ==> !P(e)` and an early
  // `return` changes the GOAL LIST. Dafny guesses the termination measure N - d * d from the
  // guard and proves that it decreases by itself. You prove the invariant on entry (no e below
  // 0) and its maintenance: a pass that does not return has just checked d, so nothing below
  // d + 1 hits. After the loop the CONTEXT holds the invariant and the negated guard d * d > N;
  // on the early return, the hit at d and the guard.
  // EndsIn7(x): the last decimal digit of x is 7. A compiled predicate, so code may test it.
  predicate EndsIn7(x: int) { x % 10 == 7 }

  method R4_search(N: nat) returns (found: bool, d: nat)
    ensures found ==> EndsIn7(d) && d * d <= N
    ensures !found ==> d * d > N && forall e :: 0 <= e < d ==> !EndsIn7(e)
  {
    d := 0;
    while d * d <= N
      invariant forall e :: 0 <= e < d ==> !EndsIn7(e)     // ◀ R4
    {
      // ? assert d <= N;
      if EndsIn7(d) { return true, d; }
      d := d + 1;
    }
    // ? assert d * d > N;
    found := false;
  }
}
