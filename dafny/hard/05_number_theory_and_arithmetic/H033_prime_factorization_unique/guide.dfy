/* Guide for H033 (Uniqueness of prime factorization).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole `lemma` line asks the same about that lemma.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H033_prime_factorization_unique/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H033` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
Part R: one entry per construct the exercise needs, on the guide's own objects: factorials,
whole laps of a running track, halving, and sums of integer sequences. No primes, no divisors,
no products of sequences.
Part W: R1 combined with a bounded `forall`, on laps again.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, `assert`, lemma calls,
`var x :| P(x);`, an `exists` goal proved by asserting its body at a witness term), and M060's
toolkit: a nonlinear fact in a lemma of its own, called at chosen arguments.
*/
module H033Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Fact(n) = n! = 1 * 2 * ... * n. Like the exercise's Product it peels off the LAST factor:
  // Fact(n) is defined as Fact(n - 1) * n, with the factor n on the right.
  function Fact(n: nat): nat { if n == 0 then 1 else Fact(n - 1) * n }

  // Laps(d, L): a distance d is a whole number k of laps of a track of length L (k may be
  // negative: running backwards). Like most predicates in this topic it says "there is some k",
  // and the verifier never invents that k by itself.
  ghost predicate Laps(d: int, L: int) { exists k :: d == L * k }

  // Halves(n, h, b): n is h twice, plus a bit b that is 0 or 1.
  ghost predicate Halves(n: int, h: int, b: int) { n == 2 * h + b && 0 <= b <= 1 }

  // Sum(s) = s[0] + ... + s[|s| - 1], peeling off the LAST element.
  function Sum(s: seq<int>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

  // The toolkit lemmas R1 uses: the same text as the exercise's GIVEN copies.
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

  // Every integer can be halved. R2 calls this lemma: its ensures is an `exists` over TWO values.
  lemma Halve(n: int)
    ensures exists h, b :: Halves(n, h, b)
  {
    assert Halves(n, n / 2, n % 2);
  }

  // ==== Part R ===============================================================================

  // R1 · from a witness equation to a remainder: `DivModUnique(x, m, q, r);` changes the CONTEXT
  // to x % m == r. With k named, the verifier knows d + 1 == L * k + 1, but not
  // (d + 1) % L == 1 (the probe runs out of resource): that is uniqueness of the remainder, which
  // it never derives by itself, even with the witness in front of it. The call's requires are
  // goals at the arguments: L > 0, 0 <= 1 < L, and d + 1 == k * L + 1 (the order of the
  // factors does not matter here; the verifier multiplies out). Without the such-that line, k is
  // still 0 and that last requires fails.
  lemma R1_remainder(d: int, L: int)
    requires L >= 2 && Laps(d, L)
    ensures (d + 1) % L == 1
  {
    var k := 0;
    k :| d == L * k;                           // ◀ R1
    // ? assert (d + 1) % L == 1;
    DivModUnique(d + 1, L, k, 1);              // ◀ R1
  }

  // R2 · `L(e);` then `x, y :| P(x, y);` changes the CONTEXT. After the call, L's ensures
  // `exists h, b :: Halves(n, h, b)` is known (second probe), but the two values have no names.
  // The such-that line names both at once; afterwards only Halves(n, h, b) is known about them,
  // and later lines can split cases on them or pass them to other lemmas. Before the call the
  // such-that line is rejected (first probe: "cannot establish the existence of LHS values").
  // The predicate Halves names the body: an inline `exists` over two arithmetic values has no
  // trigger, which is a warning, and the checker fails on warnings.
  // Usually you declare and choose at once, `var h, b :| Halves(n, h, b);`. Here h, b are
  // declared first (as 0) only so that the file still resolves when the step is commented out.
  lemma R2_name(n: int)
    ensures Laps(n * (n + 1), 2)
  {
    var h, b := 0, 0;
    // ? h, b :| Halves(n, h, b);
    Halve(n);
    // ? assert exists h, b :: Halves(n, h, b);
    h, b :| Halves(n, h, b);                   // ◀ R2
    if b == 0 {
      assert n * (n + 1) == 2 * (h * (n + 1));
    } else {
      assert n * (n + 1) == 2 * (n * (h + 1));
    }
  }

  // R3 · a recursive call `j := L(t);` of a lemma with an out-parameter changes the CONTEXT:
  // L's ensures at t, about the j it returns, become known. That is the induction hypothesis,
  // and j is the witness it produced (the probe after the call). The lemma carries
  // {:induction false}, so nothing about smaller sequences is known without the call (the
  // probe before it). The call's requires at t is a goal, so it sits in the branch where
  // Sum(t) > 0 holds, and so is termination: t = s[..|s| - 1] is a slice of s, which counts as
  // smaller. Without the call, j stays |s| - 1, and the last element need not be positive.
  lemma {:induction false} R3_find_positive(s: seq<int>) returns (j: nat)
    requires Sum(s) > 0
    ensures j < |s| && s[j] > 0
  {
    var t := s[..|s| - 1];
    j := |s| - 1;
    if Sum(t) > 0 {
      // ? assert exists i :: 0 <= i < |t| && t[i] > 0;
      j := R3_find_positive(t);               // ◀ R3
      // ? assert t[j] > 0;
    }
  }

  // R4 · a witness written in the predicate's own order, `assert d == L * t;`, changes the
  // CONTEXT. Laps(d, L) is `exists k :: d == L * k`, and the verifier looks for k by matching
  // L * k against the terms in front of it. Fact(n) unfolds to Fact(n - 1) * n (the first
  // probe: known with no step), with n on the RIGHT, which does not match n * k. Restated as
  // n * Fact(n - 1), it matches with k = Fact(n - 1). The probe lemma asserts the unfolded order
  // instead: it is true, and the `exists` still fails.
  lemma R4_order(n: nat)
    requires n >= 1
    ensures Laps(Fact(n), n)
  {
    // ? assert Fact(n) == Fact(n - 1) * n;
    assert Fact(n) == n * Fact(n - 1);         // ◀ R4
  }
  // ? lemma R4_other_order(n: nat) requires n >= 1 ensures Laps(Fact(n), n) { assert Fact(n) == Fact(n - 1) * n; }

  // R5 · an out-parameter call `var j := L(s);` in a SORTED context changes the CONTEXT: s[j] > 0
  // is known at a named position j, and the all-pairs sortedness
  // `forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]` compares s[j] with the last element by
  // itself (the second probe), including the case where j is the last position. Before the call
  // no positive element is known (the first probe). The all-pairs form gives any pair directly;
  // no chain of neighbours is needed. {:induction false}: without it, Dafny proves this lemma
  // by automatic induction on s, and the step would teach nothing.
  lemma {:induction false} R5_sorted(s: seq<int>)
    requires forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j]
    requires Sum(s) > 0
    ensures s[|s| - 1] > 0
  {
    // ? assert s[|s| - 1] > 0;
    var j := R3_find_positive(s);              // ◀ R5
    // ? assert s[j] <= s[|s| - 1];
  }

  // A nonlinear fact on bare variables: multiplying by c > 0 keeps a strict order, so it can be
  // cancelled. Proved with an empty body. R6 calls it.
  lemma LtCancel(a: int, b: int, c: int)
    requires c > 0 && a * c < b * c
    ensures a < b
  {
  }

  // R6 · a helper call `LtCancel(e1, e2, c);` at function-application terms changes the
  // CONTEXT: e1 < e2 is known, and the nonlinear work was done once, in LtCancel's own context,
  // on bare variables. Written inline at Fact(x) and Fact(y), the same cancellation runs out of
  // resource (the first probe). On bare variables it verifies with an empty body (the probe
  // lemma). Which inline nonlinear claims about such terms the verifier finds is hard to
  // predict; the call works whatever the terms are.
  lemma R6_terms(x: nat, y: nat, c: nat)
    requires c >= 1 && Fact(x) * c < Fact(y) * c
    ensures Fact(x) < Fact(y)
  {
    // ? assert Fact(x) < Fact(y);
    LtCancel(Fact(x), Fact(y), c);             // ◀ R6
  }
  // ? lemma R6_bare(a: nat, b: nat, c: nat) requires c >= 1 && a * c < b * c ensures a < b { }

  // ==== Part W ===============================================================================

  // W1 · R1 + a bounded `forall` + `if`: a branch closed by a contradiction. If n leaves
  // remainder 0 for every length L in 2 .. b - 1, then n - 1 is not a whole number of laps of
  // any such c. To prove a negation, assume the opposite in an `if` and make that branch
  // impossible. Inside it, R1's call says n % c == 1 (R1 at n - 1: (n - 1 + 1) % c, which the
  // verifier reads as n % c). The term n % c is what the requires' forall is written about, so
  // it fires at L = c by itself (first probe) and says n % c == 0. After the call the branch is
  // contradictory, and even `false` verifies there (second probe).
  lemma W1_forall_meets_remainder(n: int, c: int, b: int)
    requires 2 <= c < b
    requires forall L :: 2 <= L < b ==> n % L == 0
    ensures !Laps(n - 1, c)
  {
    if Laps(n - 1, c) {
      // ? assert n % c == 0;
      R1_remainder(n - 1, c);                  // ◀ W1
      // ? assert false;
    }
  }
}
